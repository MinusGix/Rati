import Rati.Bridge.AcquisitionValue
import Lean

/-!
# Verify a batch of exact acquisition forecasts

Run `lake env lean -j1 --run examples/ValueCertificate.lean INPUT.json`.
Each item contains the complete integer design matrix including the intercept,
the signed targets and one shared positive denominator for all coefficients.
Rows and columns must be nonempty. The equations allow zero penalties. The
separate uniqueness count uses the sufficient condition in `check_unique`.
-/

open Lean Rati.Bridge.AcquisitionValue

namespace ValueCertificate

structure Fit where
  x : Array (Array Int)
  y : Array Int
  multiplier : Nat
  penalty : Array Nat
  numerator : Array Int
  denominator : Nat
  deriving FromJson

/-- Reject malformed values before indexing. The result records whether
the first column can be treated as the sole unpenalized coordinate. -/
def verify (index : Nat) (f : Fit) : IO Bool := do
  let n := f.y.size
  let d := f.penalty.size
  if n == 0 || d == 0 || f.x.size != n || f.x.any (·.size != d) ||
      f.numerator.size != d then
    throw <| IO.userError s!"Case {index} has invalid dimensions"
  if f.multiplier == 0 || f.denominator == 0 then
    throw <| IO.userError s!"Case {index} needs a positive multiplier and denominator"
  let x := fun (i : Fin n) (j : Fin d) => (f.x[i.val]!)[j.val]!
  let y := fun (i : Fin n) => f.y[i.val]!
  let penalty := fun (j : Fin d) => f.penalty[j.val]!
  let num := fun (j : Fin d) => f.numerator[j.val]!
  unless check x y f.multiplier penalty num f.denominator do
    throw <| IO.userError s!"Case {index} fails the integer normal equations"
  return f.x.any (fun row => row[0]! != 0) && (f.penalty.extract 1 d).all (· > 0)

end ValueCertificate

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Expected one JSON file of fits"
  let cases : Array ValueCertificate.Fit ← IO.ofExcept
    (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  if cases.isEmpty then throw <| IO.userError "No fits supplied"
  let mut unique := 0
  for fit in cases, i in [:cases.size] do
    if ← ValueCertificate.verify i fit then unique := unique + 1
  IO.println (Json.mkObj [("checked", toJson cases.size), ("unique", toJson unique)]).compress
