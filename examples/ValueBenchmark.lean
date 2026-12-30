import examples.AcquisitionSignal

/-!
# Deploy exact fitted values over a proof stream

The two numerical models predict Buy minus Direct and Buy minus Pass.
A third control sees the first model's prediction but substitutes Pass
for Buy. Every arm pays once to evaluate the signed numerator. The
denominator is positive, so the sign requires no rounding or division.
All arms then replay the original setup and proof commands unchanged.
-/

open Lean Elab PurchaseBenchmark

namespace ValueBenchmark

structure Model where
  scope : Nat
  numerator : Array Int
  denominator : Nat
  deriving FromJson, Inhabited

def check (m : Model) : IO Unit := do
  let some width := #[1, 23, 47, 17][m.scope]? | throw <| IO.userError "Unknown observation"
  unless m.numerator.size == width && m.denominator > 0 do
    throw <| IO.userError "Invalid coefficient vector"

def score (m : Model) (offer request : String) : Int := Id.run do
  if m.scope == 3 then
    let j := ActivationBenchmark.signal 2 offer request 1
    return m.numerator[0]! + m.numerator[j+1]!
  let x := PurchasePolicy.observe m.scope offer request 1 1
  let mut sum := m.numerator[0]!
  for f in x, i in [:x.size] do
    sum := sum + m.numerator[i+1]! * f
  return sum

def step (models : Array Model) (s : Command.State) (offer : Input) (proof : String)
    (account : Account) (q : Input) (arm rep pos index : Nat) : IO (Account × Option Expr) := do
  let start ← IO.getNumHeartbeats
  let mut a := account
  let mut label : Option Int := none
  let mut fee := 0
  if index == 1 then
    let tick ← IO.getNumHeartbeats
    let value := score models[if arm == 1 then 1 else 0]! offer.header q.header
    let action := if value > 0 then (if arm == 2 then 1 else 2) else (if arm == 1 then 1 else 0)
    a := {a with action}
    label := some value
    fee := (← IO.getNumHeartbeats) - tick
  let (now, setup) ← if index == 1 && a.action == 2 then
    acquire s a offer.header proof else pure (a, 0)
  let result ← trial (now.paid.getD s) q.header now.action
  let work := (← IO.getNumHeartbeats) - start
  SourceReuse.emit [("index", toJson index), ("arm", toJson arm), ("rep", toJson rep),
    ("position", toJson pos), ("action", toJson now.action), ("label", toJson label),
    ("fee", toJson fee), ("setup", toJson setup), ("work", toJson work),
    ("paid", toJson now.paid.isSome), ("primary", ← receipt s result)]
  return (now, result.ty)

unsafe def run (dir mod path : String) (line : Nat) : IO Unit := do
  let models : Array Model ← readJson (dir ++ "/models.json")
  unless models.size == 2 do throw <| IO.userError "Expected one model per comparison"
  for m in models do check m
  replayProgram dir mod path line {
    width := 3
    init := fun _ => {action := 0}
    step := step models
  }

end ValueBenchmark

unsafe def main (args : List String) : IO Unit := do
  let [dir, mod, path, line] := args | throw <| IO.userError "Use value_experiment.py"
  ValueBenchmark.run dir mod path line.toNat!
