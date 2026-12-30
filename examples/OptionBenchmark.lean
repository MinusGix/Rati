import examples.OptionPolicy

/-!
# Purchasing with a continuation value

A cursor and an ownership bit suffice for deployment. The known histories
form a prefix tree. Slot zero is the root and slot one is an absorbing
fallback. Each action uses only the current request and its own state.
-/

open Lean Elab PurchaseBenchmark

namespace OptionBenchmark

/-- In this program `action` stores the cursor between requests. The
shadow pays for the decision and the extra attempt. It never receives
the paid environment, but remembers when the policy would have paid. -/
def step (m : Model) (s : Command.State) (offer : Input) (proof : String)
    (a : Account) (q : Input) (arm rep pos index : Nat) : IO (Account × Option Expr) := do
  let start ← IO.getNumHeartbeats
  let label := ActivationBenchmark.signal m.pooled.scope offer.header q.header index
  let shadow := arm == 3
  let owned := if shadow then a.waiting else a.paid.isSome
  let (cursor, active) := decideUse m arm label a.action owned
  let action := if active then (if shadow then 1 else 2) else 0
  let updated := {a with action := cursor, waiting := shadow && (owned || active)}
  let fee := (← IO.getNumHeartbeats) - start
  let (now, setup) ← if action == 2 && a.paid.isNone then
    acquire s updated offer.header proof else pure (updated, 0)
  let base := if action == 2 then now.paid.getD s else s
  let result ← trial base q.header action
  let work := (← IO.getNumHeartbeats) - start
  SourceReuse.emit [("index", toJson index), ("arm", toJson arm), ("rep", toJson rep),
    ("position", toJson pos), ("cursor", toJson cursor), ("label", toJson label),
    ("action", toJson action), ("fee", toJson fee), ("setup", toJson setup),
    ("paid", toJson now.paid.isSome), ("ownedBefore", toJson owned),
    ("work", toJson work), ("primary", ← receipt s result)]
  return (now, result.ty)

unsafe def run (dir mod path : String) (line : Nat) : IO Unit := do
  let model : Model ← readJson (dir ++ "/models.json")
  validate model
  replayProgram dir mod path line {
    width := arms.size
    init := fun _ => {action := 0}
    step := step model
  }

end OptionBenchmark

unsafe def main (args : List String) : IO Unit := do
  let [dir, mod, path, line] := args | throw <| IO.userError "Use option_experiment.py"
  OptionBenchmark.run dir mod path line.toNat!
