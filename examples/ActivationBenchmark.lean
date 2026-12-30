import examples.AcquisitionSignal

/-!
# A paid setup shared by a learned set of request types

A model sees the offer and the current request. On an activation it pays
once if necessary and uses the extended environment. A skipped request
gets the same Direct proof attempt even when a rule has already been bought.
-/

open Lean Elab PurchaseBenchmark

namespace ActivationBenchmark

def arms := #["direct", "buy", "shared", "repeated", "sunk", "matched"]

def step (m : Fit) (s : Command.State) (offer : Input) (proof : String)
    (a : Account) (q : Input) (arm rep pos index : Nat) : IO (Account × Option Expr) := do
  let start ← IO.getNumHeartbeats
  let mut action := if arm == 1 then 2 else 0
  let mut observation := none
  let mut fee := 0
  if arm ≥ 2 then
    let tick ← IO.getNumHeartbeats
    let label := signal m.scope offer.header q.header index
    let ids := if arm == 3 then m.repeated else if arm == 4 then m.sunk else m.shared
    if ids.contains label then action := if arm == 5 then 1 else 2
    observation := some label
    fee := (← IO.getNumHeartbeats) - tick
  let (now, setup) ← if action == 2 && a.paid.isNone then
    acquire s a offer.header proof else pure (a, 0)
  let base := if action == 2 then now.paid.getD s else s
  let result ← trial base q.header action
  let work := (← IO.getNumHeartbeats) - start
  SourceReuse.emit [("index", toJson index), ("arm", toJson arm), ("rep", toJson rep),
    ("position", toJson pos), ("action", toJson action), ("label", toJson observation),
    ("fee", toJson fee), ("setup", toJson setup), ("work", toJson work),
    ("paid", toJson now.paid.isSome), ("primary", ← receipt s result)]
  return (now, result.ty)

unsafe def run (dir mod path : String) (line : Nat) : IO Unit := do
  let fit : Fit ← readJson (dir ++ "/models.json")
  validate fit
  replayProgram dir mod path line {
    width := arms.size
    init := fun _ => {action := 0}
    step := step fit
  }

end ActivationBenchmark

unsafe def main (args : List String) : IO Unit := do
  let [dir, mod, path, line] := args | throw <| IO.userError "Use activation_experiment.py"
  ActivationBenchmark.run dir mod path line.toNat!
