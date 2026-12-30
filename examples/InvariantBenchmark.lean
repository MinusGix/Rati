import examples.PurchaseCore
import Rati.Bridge.OfferInvariance

/-!
# Reprice the original portfolio beside a presentation-stable one

Only the observer changes. Every proof and setup command receives its
original source text. Both selected portfolios take either Direct or Buy.
The third arm makes the same decision as the second but runs Pass instead
of buying. The observation and choice are paid once per block.
-/

open Lean Elab PurchaseBenchmark

namespace InvariantBenchmark

def choose (m : PurchasePolicy.Model) (stable : Bool) (offer request : String) :
    Nat × Nat := Id.run do
  let mut x := PurchasePolicy.observe m.scope offer request 1 1
  if stable && m.scope > 0 then
    let n := Rati.Bridge.OfferInvariance.reduced x[0]! x[19]!
    x := (x.set! 0 n).set! 19 0
  let mut i := 0
  for _ in [:m.nodes.size] do
    let row := m.nodes[i]!
    if row[2]! == row[3]! then return (row[2]!, i)
    i := if x[row[0]!]! ≤ row[1]! then row[2]! else row[3]!
  panic! "Invalid acquisition tree"

def step (models : Array PurchasePolicy.Model) (s : Command.State) (offer : Input) (proof : String)
    (account : Account) (q : Input) (arm rep pos index : Nat) : IO (Account × Option Expr) := do
  let start ← IO.getNumHeartbeats
  let mut a := account
  let mut leaf := none
  let mut fee := 0
  if index == 1 then
    let tick ← IO.getNumHeartbeats
    let (chosen, label) := choose models[min arm 1]! (arm != 0) offer.header q.header
    let action := if arm == 2 && chosen == 2 then 1 else chosen
    a := {a with action}
    leaf := some label
    fee := (← IO.getNumHeartbeats) - tick
  let (now, setup) ← if index == 1 && a.action == 2 then
    acquire s a offer.header proof else pure (a, 0)
  let result ← trial (now.paid.getD s) q.header now.action
  let work := (← IO.getNumHeartbeats) - start
  SourceReuse.emit [("index", toJson index), ("arm", toJson arm), ("rep", toJson rep),
    ("position", toJson pos), ("action", toJson now.action), ("label", toJson leaf),
    ("fee", toJson fee), ("setup", toJson setup), ("work", toJson work),
    ("paid", toJson now.paid.isSome), ("primary", ← receipt s result)]
  return (now, result.ty)

unsafe def run (dir mod path : String) (line : Nat) : IO Unit := do
  let models : Array PurchasePolicy.Model ← readJson (dir ++ "/models.json")
  unless models.size == 2 do throw <| IO.userError "Expected two portfolio policies"
  for m in models do PurchasePolicy.check m #[0, 2]
  replayProgram dir mod path line {
    width := 3
    init := fun _ => {action := 0}
    step := step models
  }

end InvariantBenchmark

unsafe def main (args : List String) : IO Unit := do
  let [dir, mod, path, line] := args | throw <| IO.userError "Use invariant_experiment.py"
  InvariantBenchmark.run dir mod path line.toNat!
