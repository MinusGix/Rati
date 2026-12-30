import examples.AlternativeCore

/-!
# Choosing Direct, Expand or Buy at each request

The first three arms take their fixed action throughout the stream. Every
later arm pays to observe the current scope-2 signal and index its table.
Expansion and lemma purchase have separate caches and costs per account.
The primary receipt covers the actual attempt, including Direct on a
negative lookup. The action field still records the policy's choice.
-/

open Lean Elab PurchaseBenchmark

namespace Alternative

abbrev Policies := Array (Array Nat)

def step (models : Policies) (cache : Cache) (s : Command.State) (offer : Input)
    (proof : String) (a : Account) (q : Input) (arm rep pos index : Nat) :
    IO (Account × Option Expr) := do
  let start ← IO.getNumHeartbeats
  let mut action := arm
  let mut label := none
  let mut fee := 0
  if arm ≥ 3 then
    let tick ← IO.getNumHeartbeats
    let signal := ActivationBenchmark.signal 2 offer.header q.header index
    action := models[arm-3]![signal]!
    label := some signal
    fee := (← IO.getNumHeartbeats) - tick
  let key := rep * (3 + models.size) + arm
  let (entry, charge) ← lookup s offer.predicate cache key (action == 1)
  let (now, setup) ← if action == 2 && a.paid.isNone then
    acquire s a offer.header proof else pure (a, 0)
  let result ← match action, entry.join with
    | 2, _ => trial (now.paid.getD s) q.header 2
    | 1, some hint => expand s q.header hint
    | _, _ => trial s q.header 0
  let work := (← IO.getNumHeartbeats) - start
  SourceReuse.emit [("index", toJson index), ("arm", toJson arm), ("rep", toJson rep),
    ("position", toJson pos), ("action", toJson action), ("label", toJson label),
    ("fee", toJson fee), ("setup", toJson setup), ("lookup", toJson charge),
    ("hint", toJson entry.join), ("checked", toJson entry.isSome),
    ("work", toJson work), ("paid", toJson now.paid.isSome), ("primary", ← receipt s result)]
  return (now, result.ty)

unsafe def run (dir mod path : String) (line : Nat) : IO Unit := do
  let models : Policies ← readJson (dir ++ "/models.json")
  for model in models do
    if model.size != 16 || model.any (· > 2) then
      throw <| IO.userError "Expected 16 actions from Direct, Expand and Buy"
  let width := 3 + models.size
  let cache : Cache ← IO.mkRef (Array.replicate (width * width) none)
  replayProgram dir mod path line {
    width
    init := fun _ => { action := 0 }
    step := step models cache
  }

end Alternative

unsafe def main (args : List String) : IO Unit := do
  let [dir, mod, path, line] := args | throw <| IO.userError "Use the alternative benchmark driver"
  Alternative.run dir mod path line.toNat!
