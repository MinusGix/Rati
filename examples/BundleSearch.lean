import examples.SourceReuseCore
import examples.OrderHints

/-!
Run the type-based hint selector before the theorem, at the first call
to grind, or only if plain grind has failed. Log the actual nominations.
-/

open Lean Elab ProofBenchmark

namespace BundleSearch

def arms := #["direct", "nominate", "live", "retry"]

def register (out : IO.Ref (Option Selection)) : IO Unit := do
  let k := `Lean.Parser.Tactic.ratiMeasureBounds
  Parser.addBuiltinParser `tactic k true (Parser.node k (Parser.symbol "ratiMeasureBounds")) 1024
  Tactic.tacticElabAttribute.addBuiltin k `BundleSearch.solve <| solve fun r => do
    if (← out.get).isSome then throwError "Repeated lookup"
    out.set (some r)

structure Trial where
  «repeat» : Nat
  position : Nat
  line : Nat
  arm : String
  scanned : Nat
  roles : Array (Array String)
  signature : Nat
  lookup : Nat
  bill : SourceReuse.Bill
  deriving ToJson

def attempt (out : IO.Ref (Option Selection)) (s : Command.State) (g : Goal)
    (pred : String) (rep pos cap : Nat) :
    IO (Option Expr) := do
  out.set none
  let ns ← IO.monoNanosNow
  let hb ← IO.getNumHeartbeats
  let arm := arms[(rep + pos + g.offset) % arms.size]!
  let mut script := " by first | rfl | (solve | simp) | " ++ (match arm with
    | "live" => "ratiMeasureBounds"
    | "retry" => "grind | ratiMeasureBounds"
    | _ => "grind")
  let mut scanned := 0
  let mut roles := #[]
  let mut signature := 0
  let mut lookup := 0
  if arm == "nominate" then
    let ty ← SourceReuse.statement s pred cap
    let read ← IO.getNumHeartbeats
    let some p := query ty | throw <| IO.userError s!"Unsupported goal type: {ty}"
    let (count, candidates) := nominate s.env.toKernelEnv p
    scanned := count
    roles := candidates.map (·.map Name.toString)
    if roles.all (·.size == 1) then
      script := script ++ " [" ++ String.intercalate ", " (roles.toList.map (·[0]!)) ++ "]"
    signature := read - hb
    lookup := (← IO.getNumHeartbeats) - read
  let after ← runOne s ("theorem _root_.ratiSourceHelper" ++ g.header ++ " :=" ++ script) cap
  let ty := match after.env.toKernelEnv.find? SourceReuse.helper with
    | some (.thmInfo t) =>
      if after.messages.hasErrors || t.type.hasSorry || t.value.hasSorry then none else some t.type
    | _ => none
  let work := (← IO.getNumHeartbeats) - hb
  let time := (← IO.monoNanosNow) - ns
  if let some hit ← out.get then
    scanned := hit.scanned
    roles := hit.roles.map (·.map Name.toString)
    lookup := hit.work
  let errs ← errors after.messages
  let status := classify errs ty.isSome
  unless status == "accepted" || status == "failure" do
    throw <| IO.userError s!"Unexpected result at {g.line}: {errs}"
  let bill := ⟨status, work, time, false, ((errs.headD "").take 100).toString⟩
  let t : Trial := ⟨rep, pos, g.line, arm,
    scanned, roles, signature, lookup, bill⟩
  IO.println ("C1 " ++ (toJson t).compress)
  return ty

structure Kit where
  state : Command.State
  rules : List Name
  checked : Expr

/-- Both arms see the statement before any future target. The reference
only elaborates its type. The buyer obtains the names in the course of
proving it. Both retain the located facts and pay for that work. -/
def prepare (out : IO.Ref (Option Selection)) (s : Command.State) (p : SourceReuse.Plan)
    (rep pos : Nat) (buy : Bool) : IO Kit := do
  out.set none
  let ns ← IO.monoNanosNow
  let hb ← IO.getNumHeartbeats
  let (base, names, ty) ← if buy then do
    let proof := " by first | rfl | (solve | simp) | ratiMeasureBounds"
    let (paid, some ty, _) ← SourceReuse.check s p.goals[0]!.header "setup" proof p.cap
      | throw <| IO.userError "Failed proof"
    let some hit ← out.get | throw <| IO.userError "No selection"
    pure (paid, hit.roles, ty)
  else do
    let ty ← SourceReuse.statement s p.predicates[0]! p.cap
    let some q := query ty | throw <| IO.userError "Expected binary operation"
    pure (s, (nominate s.env.toKernelEnv q).2, ty)
  unless names.size == 3 && names.all (·.size == 1) do
    throw <| IO.userError "Expected three unambiguous roles"
  let rules := names.toList.map (·[0]!)
  let work := (← IO.getNumHeartbeats) - hb
  let time := (← IO.monoNanosNow) - ns
  SourceReuse.emit [("phase", toJson "prepare"), ("repeat", toJson rep),
    ("position", toJson pos), ("buy", toJson buy), ("rules", toJson (rules.map Name.toString)),
    ("heartbeats", toJson work), ("wall_ns", toJson time)]
  return ⟨base, rules, ty⟩

/-- Use the same equality expansion, rewrite-first fallback and primitive
hints as the best two full-coverage scripts in the original join panel. -/
def useKit (k : Kit) (g : Goal) (rep pos cap : Nat) (buy : Bool) : IO Expr := do
  let ns ← IO.monoNanosNow
  let hb ← IO.getNumHeartbeats
  let mention (names : List Name) : IO String := do
    for n in names do
      unless (k.state.env.toKernelEnv.find? n).isSome do throw <| IO.userError "Unknown rule"
    return " [" ++ String.intercalate ", " (names.map Name.toString) ++ "]"
  let last := "grind" ++ (← mention k.rules)
  let keys := (if buy then [SourceReuse.helper] else []) ++ [`le_antisymm_iff]
  let extra := "(simp" ++ (← mention keys) ++ " <;> " ++ last ++ ")"
  let script := " by first | rfl | (solve | simp) | (solve | " ++ extra ++ ") | " ++ last
  let s ← runOne k.state ("theorem _root_.ratiSourceTarget" ++ g.header ++ " :=" ++ script) cap
  let some (.thmInfo t) := s.env.toKernelEnv.find? SourceReuse.target
    | throw <| IO.userError s!"Unproved target at {g.line}: {← errors s.messages}"
  if s.messages.hasErrors || t.type.hasSorry || t.value.hasSorry then
    throw <| IO.userError s!"Invalid proof at {g.line}: {← errors s.messages}"
  let work := (← IO.getNumHeartbeats) - hb
  let time := (← IO.monoNanosNow) - ns
  let used := SourceReuse.usesHelper k.state.env.toKernelEnv s.env.toKernelEnv SourceReuse.target
  unless used == buy do throw <| IO.userError "Changed dependency"
  SourceReuse.emit [("phase", toJson "later"), ("line", toJson g.line),
    ("repeat", toJson rep), ("position", toJson pos), ("buy", toJson buy), ("used", toJson used),
    ("heartbeats", toJson work), ("wall_ns", toJson time)]
  return t.type

def compare (out : IO.Ref (Option Selection)) (s : Command.State) (p : SourceReuse.Plan) :
    IO (Array (Array Expr)) := do
  if s.env.contains SourceReuse.helper || s.env.contains SourceReuse.target then
    throw <| IO.userError "Name clash"
  let mut receipts : Array (Array Expr) := Array.replicate p.goals.size #[]
  for rep in [:p.repeats] do
    let first ← prepare out s p rep 0 (rep % 2 == 1)
    let other ← prepare out s p rep 1 (rep % 2 == 0)
    unless first.rules == other.rules do throw <| IO.userError "Different rule sets"
    receipts := receipts.modify 0 (· ++ #[first.checked, other.checked])
    for g in p.goals[1:] do
      for pos in [:2] do
        let buy := (g.offset + rep + pos) % 2 == 1
        let kit := if buy == (rep % 2 == 1) then first else other
        let ty ← useKit kit g rep pos p.cap buy
        receipts := receipts.modify g.offset (·.push ty)
  return receipts

end BundleSearch

unsafe def main (args : List String) : IO Unit := do
  let reuse := args.head? == some "reuse"
  let [path, manifest] := if reuse then args.drop 1 else args
    | throw <| IO.userError "Use bundle_search.py"
  let p : SourceReuse.Plan ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest) >>= fromJson?)
  unless p.suppliedProof.isEmpty && p.unfoldKey.isNone do throw <| IO.userError "Unexpected hint"
  let out ← IO.mkRef none
  BundleSearch.register out
  let saved ← IO.mkRef (#[] : Array (Array Expr))
  replay path p.source.toName p.goals p.repeats fun s g n first => do
    if reuse then
      if first then saved.set (← BundleSearch.compare out s p)
      return (← saved.get)[g.offset]!
    if s.env.contains SourceReuse.helper then throw <| IO.userError "Helper already available"
    let pred := p.predicates[g.offset]!
    let mut tys := #[]
    for rep in [:n] do
      for pos in [:BundleSearch.arms.size] do
        if let some t ← BundleSearch.attempt out s g pred rep pos p.cap then tys := tys.push t
    return tys.push (← SourceReuse.statement s pred p.cap)
