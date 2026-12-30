import examples.PurchasePolicy
import examples.SourceReuseCore

/-!
# Trading a checked helper against a stream of proof attempts

The offer and each anonymous request are the only statements seen by the
policy. Each arm has an independent account. Earlier goals never get added
to the environment. All trials, including misses, are checked against the
declaration types by replaying the source after the decisions.
-/

open Lean Elab ProofBenchmark PurchasePolicy

namespace PurchaseBenchmark

def cap := 200000
structure Input where
  header : String
  predicate : String
  deriving FromJson, Inhabited

structure Account where
  action : Nat
  paid : Option Command.State := none
  waiting : Bool := false

structure Trial where
  state : Command.State
  ty : Option Expr
  work : Nat

/-- All commands share a per-attempt cap. A second command has its own
bill, even if it only repeats work. The timeouts remain visible. -/
def trial (s : Command.State) (header : String) (action : Nat) : IO Trial := do
  let begin ← IO.getNumHeartbeats
  let script ← match action with
    | 0 => pure "first | rfl | (solve | simp) | grind"
    | 1 | 3 => pure "first | rfl | (solve | simp) | (solve | simp_all) | grind"
    | 2 => pure "first | rfl | (solve | simp) | (solve | simp_all [ratiSourceHelper]) | grind"
    | 4 => pure "simp_all [ratiSourceHelper]"
    | _ => throw <| IO.userError "Unknown proof plan"
  let result ← runOne s ("theorem _root_.ratiSourceTarget" ++ header ++ " := by " ++ script) cap
  let ty := match result.env.toKernelEnv.find? SourceReuse.target with
    | some (.thmInfo t) =>
      if result.messages.hasErrors || t.type.hasSorry || t.value.hasSorry then none else some t.type
    | _ => none
  let work := (← IO.getNumHeartbeats) - begin
  return ⟨result, ty, work⟩

def receipt (base : Command.State) (t : Trial) : IO Json := do
  let msgs ← errors t.state.messages
  let stalled := fun msg : String => msg.contains "`simp_all` made no progress" ||
    msg.contains "simp_all made no progress"
  let status := if !msgs.isEmpty && msgs.all stalled then "failure"
    else if msgs.any (·.contains "maximum recursion depth has been reached") then "depth"
    else classify msgs t.ty.isSome
  if status == "infrastructure" || (status == "accepted") != t.ty.isSome then
    throw <| IO.userError s!"Unexpected proof result: {msgs}"
  let used := t.ty.isSome &&
    SourceReuse.usesHelper base.env.toKernelEnv t.state.env.toKernelEnv SourceReuse.target
  return Json.mkObj [("status", toJson status), ("work", toJson t.work), ("used", toJson used),
    ("message", toJson ((msgs.headD "").take 112).toString)]

/-- The account keeps exactly one extension to the initial environment.
The proof is given by the benchmark, but is never passed to `choose`. -/
def acquire (s : Command.State) (a : Account) (header proof : String) :
    IO (Account × Nat) := do
  if a.paid.isSome then throw <| IO.userError "Repeated purchase"
  let (s', _, bill) ← SourceReuse.check s header "setup" proof cap
  return ({ a with paid := some s' }, bill.heartbeats)

structure Program where
  width : Nat
  init : Nat → Account
  step : Command.State → Input → String → Account → Input → Nat → Nat → Nat → Nat →
    IO (Account × Option Expr)

def stream (s : Command.State) (offer : Input) (proof requests : String)
    (program : Program) : IO (Array Expr) := do
  if s.env.contains SourceReuse.helper || s.env.contains SourceReuse.target ||
      s.env.contains `ratiSourcePredicate then throw <| IO.userError "Name clash"
  let n := program.width
  let mut accounts : Array Account := #[]
  for _ in [:n] do
    for arm in [:n] do
      accounts := accounts.push (program.init arm)
  let mut types := #[← SourceReuse.statement s offer.predicate cap]
  let input ← IO.FS.Handle.mk requests .read
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let q : Input ← IO.ofExcept (Json.parse line >>= fromJson?)
    let index := types.size
    let mut receipts := #[]
    for rep in [:n] do
      for pos in [:n] do
        let arm := (rep + pos + index) % n
        let k := rep * n + arm
        let some a := accounts[k]? | throw <| IO.userError "Missing account"
        let (a', ty) ← program.step s offer proof a q arm rep pos index
        if let some t := ty then receipts := receipts.push t
        if a.paid.isNone then
          if let some paid := a'.paid then
            let some (.thmInfo th) := paid.env.toKernelEnv.find? SourceReuse.helper
              | throw <| IO.userError "Missing helper"
            if th.type != types[0]! then throw <| IO.userError "Helper type mismatch"
        accounts := accounts.set! k a'
    let ty ← SourceReuse.statement s q.predicate cap
    unless receipts.all (· == ty) do throw <| IO.userError s!"Wrong type at {index}"
    types := types.push ty
  return types

def readJson [FromJson α] (path : String) : IO α := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)

/-- The first replay has only a truncated source file. The complete
source and target list are opened after the last request is measured. -/
unsafe def replayProgram (dir mod path : String) (line : Nat) (program : Program) : IO Unit := do
  let offer : Input ← readJson (dir ++ "/offer.json")
  let proof ← IO.FS.readFile (dir ++ "/proof.txt")
  let marker : Goal := ⟨line, line, " : True", "ratiMarker", 0⟩
  let store ← IO.mkRef (#[] : Array Expr)
  replay (dir ++ "/prefix.lean") mod.toName #[marker] 1 fun s _ _ _ => do
    let types ← stream s offer proof (dir ++ "/requests.jsonl") program
    let goals : Array Goal ← readJson (dir ++ "/goals.json")
    unless goals.size == types.size && types.size > 1 do throw <| IO.userError "Missing targets"
    for g in goals do
      if s.env.contains (s.scopes.head!.currNamespace ++ g.target.toName) then
        throw <| IO.userError s!"Statement already present: {g.target}"
    store.set types
    return #[]
  let goals : Array Goal ← readJson (dir ++ "/goals.json")
  replay path mod.toName goals 1 fun _ g _ _ => do
    let types ← store.get
    return #[types[g.offset]!]
  SourceReuse.emit [("verified", toJson goals.size)]

end PurchaseBenchmark
