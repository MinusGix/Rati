import Rati.Bridge.AcquisitionHorizon
import Lean

/-!
# Audit first-move reversals on measured blocks

Run `lake env lean -j1 --run examples/HorizonCertificate.lean INPUT.json`.
The first gross gain is today's, followed by the optional tail in order.
Gross gains compare the paid proof with Direct before setup. Check the
two supplied first-move advantages by solving the two continuation trees.
-/

open Lean Rati.Bridge.AcquisitionHorizon

namespace HorizonCertificate

structure Block where
  setup : Nat
  gross : Array Int
  low : Int
  high : Int
  deriving FromJson

/-- Waiting can still buy on the second request. Neither initial choice
requires using the helper on the unprofitable third request. Committing
to the paid route throughout would instead lose seven. -/
theorem reversal :
    advantage 5 2 [] = -3 ∧ advantage 5 2 [6, -10] = 2 ∧
    mix (-3) 2 = 2/5 ∧ risk (-3) 2 = 6/5 ∧ (2 + 6 - 10 - 5 : ℚ) = -7 := by
  decide +kernel

def verify (i : Nat) (r : Block) : IO Bool := do
  let g :: xs := r.gross.toList.map (fun z => (z : ℚ))
    | throw <| IO.userError s!"Block {i} has no first request"
  let c := (r.setup : ℚ)
  let a := advantage c g []
  let b := advantage c g xs
  unless a == r.low && b == r.high do
    throw <| IO.userError s!"Wrong endpoints for block {i}, expected {a} and {b}"
  let switched := decide (a < 0 ∧ 0 < b)
  unless switched == decide (0 < g ∧ g < c ∧ c < g + future xs) &&
      switched == decide (0 < risk a b) do
    throw <| IO.userError s!"Inconsistent switch criterion for block {i}"
  return switched

end HorizonCertificate

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Expected one JSON file of blocks"
  let blocks : Array HorizonCertificate.Block ← IO.ofExcept
    (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  if blocks.isEmpty then throw <| IO.userError "No blocks supplied"
  let mut switches := 0
  for block in blocks, i in [:blocks.size] do
    if ← HorizonCertificate.verify i block then switches := switches + 1
  IO.println (Json.mkObj [("checked", toJson blocks.size), ("switches", toJson switches)]).compress
