import examples.InspectionCore

/-!
# Meter the choice to inspect a lemma before using it

A separate development pass records three fees per request with no target
proof attempts. Deployment computes a label, chooses whether to inspect, and
pays for exactly one proof action from the original menu. Only the chosen
action may read the offer's supplied proof.
-/

open Lean Elab PurchaseBenchmark

namespace Inspection

structure Model where
  shared : Array Nat
  repeated : Array Nat
  inspect : Array Nat
  free : Array Nat
  deriving FromJson

def arms := #["shared", "repeated", "inspect", "free", "eager", "matched", "rule"]

def validate (m : Model) : IO Unit := do
  for (ids, width) in [(m.shared, 16), (m.repeated, 16), (m.inspect, 32), (m.free, 32)] do
    if ids.any (· ≥ width) || ids.toList.eraseDups.length != ids.size then
      throw <| IO.userError "Invalid trigger table"

/-- Metering the extra question separately lets us price counterfactual
calls. The proof input and all later requests are outside this function. -/
def record (s : Command.State) (offer : Input) (_proof : String)
    (a : Account) (q : Input) (_arm _rep _pos index : Nat) : IO (Account × Option Expr) := do
  for k in [:3] do
    let (answer, fee) ← ask s offer q
    SourceReuse.emit [("index", toJson index), ("sample", toJson k),
      ("answer", toJson answer), ("inspection", toJson fee)]
  return (a, none)

def decide (m : Model) (s : Command.State) (offer q : Input) (arm index : Nat) :
    IO (Nat × Option Nat × Option Answer × Nat) := do
  if arm == 6 then
    let (answer, fee) ← ask s offer q
    return (if answer.yes then 2 else 0, some answer.yes.toNat, some answer, fee)
  let label := ActivationBenchmark.signal 2 offer.header q.header index
  if arm ≤ 1 then
    let active := if arm == 0 then m.shared else m.repeated
    return (if active.contains label then 2 else 0, some label, none, 0)
  let ids := if arm == 3 then m.free else m.inspect
  let no := ids.contains (2 * label)
  let yes := ids.contains (2 * label + 1)
  let on := if arm == 5 then 1 else 2
  if no == yes && arm != 4 then
    return (if no then on else 0, some label, none, 0)
  let (answer, fee) ← ask s offer q
  let useRule := if answer.yes then yes else no
  return (if useRule then on else 0, some label, some answer, fee)

def step (m : Model) (s : Command.State) (offer : Input) (proof : String)
    (a : Account) (q : Input) (arm rep pos index : Nat) : IO (Account × Option Expr) := do
  let start ← IO.getNumHeartbeats
  let (action, label, answer, extra) ← decide m s offer q arm index
  let fee := (← IO.getNumHeartbeats) - start
  let (now, setup) ← if action == 2 && a.paid.isNone then
    acquire s a offer.header proof else pure (a, 0)
  let base := if action == 2 then now.paid.getD s else s
  let result ← trial base q.header action
  let work := (← IO.getNumHeartbeats) - start
  SourceReuse.emit [("index", toJson index), ("arm", toJson arm), ("rep", toJson rep),
    ("position", toJson pos), ("action", toJson action), ("label", toJson label),
    ("answer", toJson answer), ("inspection", toJson extra),
    ("fee", toJson fee), ("setup", toJson setup), ("work", toJson work),
    ("paid", toJson now.paid.isSome), ("primary", ← receipt s result)]
  return (now, result.ty)

unsafe def run (dir mod path : String) (line : Nat) : IO Unit := do
  let fit : Option Model ← readJson (dir ++ "/models.json")
  if let some m := fit then validate m
  replayProgram dir mod path line {
    width := if fit.isSome then arms.size else 1
    init := fun _ => {action := 0}
    step := match fit with
      | some m => step m
      | none => record
  }

end Inspection

unsafe def main (args : List String) : IO Unit := do
  let [dir, mod, path, line] := args | throw <| IO.userError "Use inspection_experiment.py"
  Inspection.run dir mod path line.toNat!
