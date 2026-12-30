import examples.OrderHints
import examples.SourceReuseCore

/-!
# Generate and check candidates without an input proposition

From a theorem with two final premises P → Q → C, propose C ↔ P ∧ Q
with the same outer parameters. Require the three local roles from
`OrderHints` before spending a proof attempt. Both discovery and proof
checking run on the snapshot before the next declaration.
-/

open Lean Elab ProofBenchmark BundleSearch

namespace MinedBounds

/-- Repackage the final two nondependent premises under the outer binders.
These are candidate types only. Every generated declaration has to pass
the ordinary Lean elaborator and kernel. -/
def proposal (ty : Expr) : Option Expr := do
  let mut binders := #[]
  let mut t := ty
  repeat
    let .forallE _ _ body _ := t | break
    binders := binders.push t
    t := body
  guard (binders.size ≥ 2)
  let q := binders.back!.bindingDomain!
  let p := binders.pop.back!.bindingDomain!
  guard (!q.hasLooseBVar 0 && !t.hasLooseBVar 0 && !t.hasLooseBVar 1)
  let mut result := mkApp2 (mkConst ``Iff) (t.lowerLooseBVars 2 2)
    (mkApp2 (mkConst ``And) p (q.lowerLooseBVars 1 1))
  for b in binders.pop.pop.reverse do
    result := mkForall b.bindingName! b.binderInfo b.bindingDomain! result
  return result

structure Candidate where
  rules : List Name
  source : Name
  statement : Expr
  deriving Inhabited

/-- Only the environment is available at proposal time. Every identified
bundle has a unique theorem in each role. -/
def discover (env : Kernel.Environment) : Array Candidate := Id.run do
  let seeds := env.constants.foldStage2 (fun acc name info => Id.run do
    let .thmInfo thm := info | return acc
    let some spec := proposal thm.type | return acc
    let some pattern := query spec | return acc
    unless role pattern thm.type == some 2 do return acc
    return acc.push (name, spec, pattern)) #[]
  let mut found := #[]
  for (name, spec, pattern) in seeds do
    let (_, roles) := nominate env pattern
    if roles.all (·.size == 1) then
      found := found.push (⟨roles.toList.map (·[0]!), name, spec⟩ : Candidate)
  return found.qsort fun x y => Name.quickLt x.source y.source

/-- The term parser supplies only the generated expression. Fresh universe
levels let Lean quantify it just as it would a hand-written type. -/
def register (next : IO.Ref Candidate) : IO Unit := do
  let k := `Lean.Parser.Term.ratiGeneratedType
  Parser.addBuiltinParser `term k true (Parser.node k (Parser.symbol "ratiGeneratedType")) 1024
  Term.termElabAttribute.addBuiltin k `MinedBounds.proposal fun _ _ => do
    let c ← next.get
    let info ← getConstInfo c.source
    return c.statement.instantiateLevelParams info.levelParams (← Meta.mkFreshLevelMVarsFor info)

def rulesText (names : List Name) : String :=
  " [" ++ String.intercalate ", " (names.map Name.toString) ++ "]"

def freshName (i : Nat) : Name := s!"ratiMined{i}".toName

structure Library where
  state : Command.State
  rules : List Name
  helpers : Array Name
  groups : Array (Name × List Name)

/-- Buy one generated rule. The caller decides whether to charge further
attempts on an ordinary failure. Unexpected errors always abort the panel. -/
def establish (next : IO.Ref Candidate) (base : Command.State) (c : Candidate)
    (i cap : Nat) : IO (Option Command.State) := do
  let key := freshName i
  if base.env.contains key then throw <| IO.userError "Name clash"
  next.set c
  let text := s!"theorem _root_.{key} : ratiGeneratedType := by grind" ++ rulesText c.rules
  let state ← runOne base text cap
  if state.messages.hasErrors then
    let errs ← errors state.messages
    unless classify errs false == "failure" do
      throw <| IO.userError s!"Candidate error: {errs}"
    return none
  let some (.thmInfo t) := state.env.toKernelEnv.find? key
    | throw <| IO.userError "Missing candidate"
  if t.type.hasSorry || t.value.hasSorry then
    throw <| IO.userError s!"Candidate error: {← errors state.messages}"
  return some state

/-- Both policies mine the complete set. The batch buyer attempts them all.
The deferred buyer uses only the first anonymous request to select a subset. -/
def prepare (next : IO.Ref Candidate) (s : Command.State) (cap rep pos : Nat)
    (buy : Bool) (request : Option String := none) : IO Library := do
  let ns ← IO.monoNanosNow
  let hb ← IO.getNumHeartbeats
  let candidates := discover s.env.toKernelEnv
  let groups ← candidates.mapM fun c => do
    let some p := query c.statement | throw <| IO.userError "Lost pattern"
    pure (p.op, c.rules)
  let hints := candidates.toList.flatMap (·.rules)
  let scan := (← IO.getNumHeartbeats) - hb
  let visible ← match request with
    | some header => do pure (← SourceReuse.statement s header cap).getUsedConstants
    | none => pure #[]
  let mut base := s
  let mut helpers := #[]
  let mut statuses := #[]
  if buy then
    for c in candidates, i in [:candidates.size] do
      if request.isSome && !visible.contains groups[i]!.1 then continue
      let result ← establish next base c i cap
      statuses := statuses.push result.isSome
      if let some state := result then
        helpers := helpers.push (freshName i)
        base := state
  let work := (← IO.getNumHeartbeats) - hb
  let time := (← IO.monoNanosNow) - ns
  SourceReuse.emit [("phase", toJson (if request.isSome then "requested" else "setup")),
    ("repeat", toJson rep), ("position", toJson pos),
    ("helpers", toJson (helpers.map Name.toString)),
    ("buy", toJson buy), ("heartbeats", toJson work), ("scan", toJson scan),
    ("wall_ns", toJson time), ("success", toJson statuses),
    ("proposals", toJson (candidates.map fun c => c.rules.map Name.toString))]
  return ⟨base, hints, helpers, groups⟩

/-- Confirm that the accepted theorems have exactly the proposed types,
up to the universe parameter names chosen by the elaborator. -/
def recordedTypes (base paid : Library) : IO (Array Expr) := do
  let mut found := #[]
  let cs := discover base.state.env.toKernelEnv
  for c in cs, i in [:cs.size] do
    let k := freshName i
    if !paid.helpers.contains k then continue
    let some (.thmInfo t) := paid.state.env.toKernelEnv.find? k
      | throw <| IO.userError "Missing generated proof"
    let some arg := base.state.env.toKernelEnv.find? c.source
      | throw <| IO.userError "Missing primitive"
    let ty := t.type.instantiateLevelParams t.levelParams (arg.levelParams.map Level.param)
    unless ty == c.statement do throw <| IO.userError s!"Generated statement changed at {k}"
    found := found.push ty
  return found

/-- Record dependencies even when a private simplification lemma intervenes. -/
def dependencies (kit : Library) (after : Kernel.Environment) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut pending := [SourceReuse.target]
  repeat
    let n :: rest := pending | break
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    if kit.state.env.contains n then continue
    let some info := after.find? n | continue
    let some value := info.value? (allowOpaque := true) | continue
    pending := value.getUsedConstants.toList ++ pending
  return kit.helpers.filter seen.contains

structure Runner where
  input : IO.Ref (Option (Library × Bool))
  choices : IO.Ref (Option (Array Nat))

open Lean.Elab.Tactic in
def applyRules (r : Runner) : Tactic := fun _ => withMainContext do
  let some (kit, filter) ← r.input.get | throwError "Missing library"
  let visible ← if filter then do
    pure (← instantiateMVars (← getMainTarget)).getUsedConstants
  else pure #[]
  let mut hints := []
  let mut extra := #[]
  let mut selected := #[]
  for (op, rules) in kit.groups, i in [:kit.groups.size] do
    if !filter || visible.contains op then
      selected := selected.push i
      hints := hints ++ rules
      if kit.helpers.contains (freshName i) then extra := extra.push (freshName i)
  r.choices.set (some selected)
  let keys := extra.toList ++ [`le_antisymm_iff]
  let env ← getEnv
  for n in hints ++ keys do
    unless env.contains n do throwError "Missing rule"
  let last := "grind" ++ (if hints.isEmpty then "" else rulesText hints)
  let trial := "(simp" ++ rulesText keys ++ " <;> " ++ last ++ ")"
  let script := "first | rfl | (solve | simp) | (solve | " ++ trial ++ ") | " ++ last
  let stx ← ofExcept (Parser.runParserCategory env `tactic script)
  evalTactic stx

def runner : IO Runner := do
  let r : Runner := ⟨← IO.mkRef none, ← IO.mkRef none⟩
  let k := `Lean.Parser.Tactic.ratiUseMined
  Parser.addBuiltinParser `tactic k true (Parser.node k (Parser.symbol "ratiUseMined")) 1024
  Tactic.tacticElabAttribute.addBuiltin k `MinedBounds.applyRules (applyRules r)
  return r

def later (r : Runner) (kit : Library) (g : Goal) (rep pos cap : Nat)
    (buy filter : Bool) : IO (Option Expr) := do
  let ns ← IO.monoNanosNow
  let hb ← IO.getNumHeartbeats
  r.input.set (some (kit, filter))
  r.choices.set none
  let s ← runOne kit.state ("theorem _root_.ratiSourceTarget" ++ g.header ++
    " := by ratiUseMined") cap
  let ty := match s.env.toKernelEnv.find? SourceReuse.target with
    | some (.thmInfo t) =>
      if s.messages.hasErrors || t.type.hasSorry || t.value.hasSorry then none else some t.type
    | _ => none
  let work := (← IO.getNumHeartbeats) - hb
  let time := (← IO.monoNanosNow) - ns
  let errs ← errors s.messages
  let status := classify errs ty.isSome
  unless status == "accepted" || status == "failure" do
    throw <| IO.userError s!"Unexpected trial at {g.line}: {errs}"
  let some selected ← r.choices.get | throw <| IO.userError "Lost selection"
  let used := if ty.isSome then dependencies kit s.env.toKernelEnv else #[]
  SourceReuse.emit [("phase", toJson "later"), ("line", toJson g.line),
    ("filter", toJson filter), ("selected", toJson selected),
    ("repeat", toJson rep), ("position", toJson pos), ("buy", toJson buy),
    ("used", toJson (used.map Name.toString)), ("status", toJson status),
    ("heartbeats", toJson work), ("wall_ns", toJson time)]
  return ty

def repeats := 10

/-- Phase one reads only a truncated source with a trivial end marker.
No later statement, original proof or candidate name enters this phase. -/
unsafe def build (next : IO.Ref Candidate) (path mod : String) (line : Nat) :
    IO (Array (Library × Library)) := do
  let g : Goal := ⟨line, line, " : True", "ratiMarker", 0⟩
  let stored ← IO.mkRef (#[] : Array (Library × Library))
  replay path mod.toName #[g] repeats fun s _ n _ => do
    if s.env.contains SourceReuse.target then throw <| IO.userError "Target name already taken"
    for rep in [:n] do
      let a ← prepare next s 200000 rep 0 (rep % 2 == 1)
      let b ← prepare next s 200000 rep 1 (rep % 2 == 0)
      let (base, paid) := if rep % 2 == 1 then (b, a) else (a, b)
      unless base.rules == paid.rules do throw <| IO.userError "Changed rules"
      let receipts ← recordedTypes base paid
      if rep == 0 then
        SourceReuse.emit [("phase", toJson "checked"),
          ("names", toJson (paid.helpers.map Name.toString)),
          ("types", toJson (receipts.map toString))]
      stored.modify (·.push (base, paid))
    return #[]
  return ← stored.get

end MinedBounds
