import Rati.Bridge.AcquisitionThreshold
import Lean

/-!
# Check threshold regret on a forecast ledger

Run `lake env lean -j1 --run examples/ThresholdCertificate.lean INPUT.json`.
Each row gives a signed target and a forecast in the same units. Evaluate
the midpoint areas with rational arithmetic and check both identities.
This checks the accounting on the supplied numbers. The source of the
targets and forecasts needs an independent check.
-/

open Lean Rati.Bridge.AcquisitionThreshold

namespace ThresholdCertificate

structure Row where
  y : Int
  numerator : Int
  denominator : Nat
  deriving FromJson

end ThresholdCertificate

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Expected one JSON file of forecasts"
  let rows : Array ThresholdCertificate.Row ← IO.ofExcept
    (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  if rows.isEmpty then throw <| IO.userError "No forecasts supplied"
  for row in rows, i in [:rows.size] do
    if row.denominator == 0 then throw <| IO.userError s!"Zero denominator at row {i}"
    let p := (row.numerator : ℚ) / row.denominator
    unless check p row.y do throw <| IO.userError s!"Area mismatch at row {i}"
  IO.println (Json.mkObj [("checked", toJson rows.size)]).compress
