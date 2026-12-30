import examples.BoundRetrieval
import examples.PurchasePolicy

/-!
# Paying for generated and retrieved bounds

One state per buyer. Opening an account, discovery, retrieval, failed
establishment, feature computation and the proofs themselves are metered.
Only post-hoc checks, dependency tracing and reporting run off the clock.
A separate direct proof plan avoids discovery entirely.
-/

open Lean Elab ProofBenchmark MinedBounds PurchasePolicy

namespace BoundPurchase

def cap := 200000
def plans := #["pass", "all", "notation", "first", "each", "after", "retrieve", "complete", "direct"]

structure Request where
  header : String
  predicate : String
  deriving FromJson

structure Account where
  action : Nat
  cs : Array Candidate
  kit : Library
  found : Array (Option Name) := #[]
  tried : Array Nat := #[]
  bills : Array Nat := #[]

def acquire (next : IO.Ref Candidate) (a : Account) (ids : Array Nat) : IO Account := do
  let mut bought := a
  for i in ids do
    if bought.tried.contains i then continue
    let start ← IO.getNumHeartbeats
    let mut kit := bought.kit
    if let some state ← establish next kit.state a.cs[i]! i cap then
      kit := {kit with state, helpers := kit.helpers.push (freshName i)}
    let bill := (← IO.getNumHeartbeats) - start
    bought := {bought with kit, tried := bought.tried.push i, bills := bought.bills.push bill}
  return bought

def history (a : Account) : List (String × Json) :=
  [("tried", toJson a.tried), ("bills", toJson a.bills),
   ("helpers", toJson (a.kit.helpers.map Name.toString))]

def visibleNotation (op : Name) : Bool :=
  op != `SemilatticeInf.inf && op != `Lattice.inf

def openAccount (next : IO.Ref Candidate) (s : Command.State) (model : Option Model)
    (arm rep pos : Nat) (first : String) : IO Account := do
  let start ← IO.getNumHeartbeats
  let cs := if arm == 8 then #[] else discover s.env.toKernelEnv
  let groups ← cs.mapM fun c => do
    let some pattern := BundleSearch.query c.statement | throw <| IO.userError "Bad proposal"
    pure (pattern.op, c.rules)
  let kit := Library.mk s (cs.toList.flatMap (·.rules)) #[] groups
  let scan := (← IO.getNumHeartbeats) - start
  let mut action := arm
  let mut fee := 0
  let mut leaf : Option Nat := none
  if arm == 9 then
    let some m := model | throw <| IO.userError "Expected a frozen model"
    let tick ← IO.getNumHeartbeats
    let (choice, i) := choose m "" first cs.size 1
    leaf := some i
    action := choice
    fee := (← IO.getNumHeartbeats) - tick
  let mut lookup := 0
  let mut found := #[]
  if action == 6 || action == 7 then
    let tick ← IO.getNumHeartbeats
    found ← BoundRetrieval.find s cs
    lookup := (← IO.getNumHeartbeats) - tick
  let ids := (Array.range cs.size).filter fun i =>
    action == 1 || (action == 2 && visibleNotation groups[i]!.1) ||
    (action == 7 && found[i]!.isNone)
  let a ← acquire next {action, cs, kit, found} ids
  let work := (← IO.getNumHeartbeats) - start
  let obs := leaf.map fun _ => observe 2 "" first cs.size 1
  SourceReuse.emit <| history a ++ [("phase", toJson "open"), ("arm", toJson arm),
    ("action", toJson action), ("rep", toJson rep), ("position", toJson pos),
    ("ops", toJson (groups.map (·.1.toString))), ("sources", toJson (cs.map (·.source.toString))),
    ("rules", toJson (groups.map fun g => g.2.map Name.toString)),
    ("found", toJson (found.map fun n => n.map Name.toString)), ("scan", toJson scan),
    ("work", toJson work), ("fee", toJson fee), ("lookup", toJson lookup),
    ("leaf", toJson leaf), ("observation", toJson obs)]
  if !a.tried.isEmpty then
    let _ ← recordedTypes kit a.kit
  return a

structure Session where
  account : IO.Ref (Option Account)
  selected : IO.Ref (Option (Array Nat))

open Lean.Elab.Tactic in
/-- Keep the same operation filter and fallback order for all eight buyers.
The List prefix predates the availability of le_antisymm_iff. -/
def useRules (r : Session) : Tactic := fun _ => withMainContext do
  let some a ← r.account.get | throwError "Missing library"
  let visible := (← instantiateMVars (← getMainTarget)).getUsedConstants
  let mut hints := []
  let mut extra := #[]
  let mut selected := #[]
  for (op, rules) in a.kit.groups, i in [:a.kit.groups.size] do
    if visible.contains op then
      selected := selected.push i
      hints := hints ++ rules
      if a.kit.helpers.contains (freshName i) then extra := extra.push (freshName i)
      if let some (some k) := a.found[i]? then extra := extra.push k
  r.selected.set (some selected)
  let env ← getEnv
  let keys := extra.toList.eraseDups ++ (if env.contains `le_antisymm_iff then [`le_antisymm_iff] else [])
  for n in hints ++ keys do
    unless env.contains n do throwError s!"Missing rule {n}"
  let last := "grind" ++ (if hints.isEmpty then "" else rulesText hints)
  let trial := "(simp" ++ rulesText keys ++ " <;> " ++ last ++ ")"
  let script := "first | rfl | (solve | simp) | (solve | " ++ trial ++ ") | " ++ last
  let stx ← ofExcept (Parser.runParserCategory env `tactic script)
  evalTactic stx

def session : IO Session := do
  let r : Session := ⟨← IO.mkRef none, ← IO.mkRef none⟩
  let k := `Lean.Parser.Tactic.ratiUseBounds
  Parser.addBuiltinParser `tactic k true (Parser.node k (Parser.symbol "ratiUseBounds")) 1024
  Tactic.tacticElabAttribute.addBuiltin k `BoundPurchase.useRules (useRules r)
  return r

def step (next : IO.Ref Candidate) (r : Session) (a : Account) (audit : Array Name)
    (q : Request) (arm index rep pos : Nat) : IO (Account × Option Expr) := do
  let start ← IO.getNumHeartbeats
  let inspect := (a.action == 3 && index == 1) ||
    (a.action == 4 && a.tried.size < a.cs.size)
  let now ← if inspect then do
    let names := (← SourceReuse.statement a.kit.state q.predicate cap).getUsedConstants
    acquire next a <| (Array.range a.cs.size).filter fun i => names.contains a.kit.groups[i]!.1
  else pure a
  let search ← IO.getNumHeartbeats
  let script ← if now.action == 8 then pure "first | rfl | (solve | simp) | grind" else do
    r.account.set (some now)
    r.selected.set none
    pure "ratiUseBounds"
  let result ← runOne now.kit.state ("theorem _root_.ratiSourceTarget" ++ q.header ++
    " := by " ++ script) cap
  let ty := match result.env.toKernelEnv.find? SourceReuse.target with
    | some (.thmInfo t) =>
      if result.messages.hasErrors || t.type.hasSorry || t.value.hasSorry then none else some t.type
    | _ => none
  let selected ← if now.action == 8 then pure #[] else do
    let some ids ← r.selected.get | throw <| IO.userError "Missing selection"
    pure ids
  let resume ← IO.getNumHeartbeats
  let resultAccount ← if a.action == 5 then acquire next now selected else pure now
  let work := (← IO.getNumHeartbeats) - start
  let errs ← errors result.messages
  let status := if errs.any (·.contains "maximum recursion depth has been reached") then "depth"
    else classify errs ty.isSome
  if status == "infrastructure" || (status == "accepted") != ty.isSome then
    throw <| IO.userError s!"Unexpected proof at {index}: {errs}"
  let names := now.kit.helpers ++ audit
  let used := if ty.isSome then dependencies {now.kit with helpers := names}
    result.env.toKernelEnv else #[]
  SourceReuse.emit <| history resultAccount ++ [("phase", toJson "step"), ("arm", toJson arm),
    ("index", toJson index), ("rep", toJson rep), ("position", toJson pos),
    ("inspect", toJson inspect), ("selected", toJson selected), ("work", toJson work),
    ("pre", toJson (search-start)), ("search", toJson (resume-search)),
    ("status", toJson status), ("message", toJson ((errs.headD "").take 112).toString),
    ("used", toJson (used.map Name.toString))]
  return (resultAccount, ty)

/-- The audit index tracks older theorems in the returned proof even when
`simp` used them implicitly. A buyer has to do its own metered retrieval. -/
def stream (s : Command.State) (path : String) (model : Option Model)
    (r : Session) (next : IO.Ref Candidate) : IO (Array Expr) := do
  if s.env.contains SourceReuse.target || s.env.contains `ratiSourcePredicate then
    throw <| IO.userError "Name clash"
  let cs := discover s.env.toKernelEnv
  let audit := ((← BoundRetrieval.find s cs).filterMap id).toList.eraseDups.toArray
  let base := Library.mk s [] #[] #[]
  let n := plans.size + model.toArray.size
  let mut accounts := #[]
  let mut types := #[]
  let input ← IO.FS.Handle.mk path .read
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let q : Request ← IO.ofExcept (Json.parse line >>= fromJson?)
    let index := types.size + 1
    if index == 1 then
      for rep in [:n] do
        for pos in [:n] do
          accounts := accounts.push (← openAccount next s model ((rep+pos)%n) rep pos q.header)
    let mut receipts := #[]
    for rep in [:n] do
      for pos in [:n] do
        let slot := (pos+index)%n
        let k := rep*n + slot
        let some a := accounts[k]? | throw <| IO.userError "Missing account"
        let (after, ty) ← step next r a audit q ((rep+slot)%n) index rep pos
        if let some t := ty then receipts := receipts.push t
        if after.tried.size != a.tried.size then
          let _ ← recordedTypes base after.kit
        accounts := accounts.set! k after
    let sig ← SourceReuse.statement s q.predicate cap
    unless receipts.all (· == sig) do throw <| IO.userError s!"Wrong goal at {index}"
    types := types.push sig
  return types

unsafe def run (dir mod : String) (line last : Nat) : IO Unit := do
  let model : Option Model ← IO.ofExcept
    (Json.parse (← IO.FS.readFile (dir ++ "/model.json")) >>= fromJson?)
  if let some m := model then check m (Array.range 8)
  let r ← session
  let next ← IO.mkRef (default : Candidate)
  register next
  let store ← IO.mkRef (#[] : Array Expr)
  let marker (n : Nat) : Goal := ⟨n, n, " : True", "ratiMarker", 0⟩
  let names := dir ++ "/names.json"
  replay (dir ++ "/prefix.lean") mod.toName #[marker line] 1 fun s _ _ _ => do
    store.set (← stream s (dir ++ "/requests.jsonl") model r next)
    let keys : Array String ← IO.ofExcept (Json.parse (← IO.FS.readFile names) >>= fromJson?)
    if keys.any (s.env.contains ·.toName) then throw <| IO.userError "Target already available"
    return #[]
  let types ← store.get
  let keys : Array String ← IO.ofExcept (Json.parse (← IO.FS.readFile names) >>= fromJson?)
  unless keys.size == types.size && !types.isEmpty do throw <| IO.userError "Wrong key count"
  replay (dir ++ "/check.lean") mod.toName #[marker last] 1 fun s _ _ _ => do
    for k in keys, ty in types do
      let some (.thmInfo thm) := s.env.toKernelEnv.find? k.toName
        | throw <| IO.userError s!"Missing original {k}"
      unless thm.type == ty do throw <| IO.userError s!"Wrong original {k}: {ty} vs {thm.type}"
    return #[]
  SourceReuse.emit [("phase", toJson "checked"), ("names", toJson keys)]

end BoundPurchase

unsafe def main (args : List String) : IO Unit := do
  let [dir, mod, line, last] := args | throw <| IO.userError "Use bound_purchase.py"
  BoundPurchase.run dir mod line.toNat! last.toNat!
