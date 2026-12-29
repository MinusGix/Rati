import Rati.Bridge.AcquisitionOnline
import Lean

/-!
# Audit a purchase lottery and a stopping lottery

One-based purchase and horizon dates. Date n+1 means never. A common
denominator represents both lotteries and the claimed risk exactly.
The signed gains were clipped at zero because the prover can skip uses.
-/

open Lean Rati.Bridge.AcquisitionOnline

namespace OnlineCertificate

structure Block where
  setup : Nat
  gains : Array Nat
  scale : Nat
  cdf : Array Nat
  mass : Array Nat
  risk : Nat
  pure : Nat
  date : Nat
  deriving FromJson

def lookup (a : Array Nat) (d : Nat) : ℕ → ℚ
  | 0 => 0
  | i+1 => (a[i]?.getD 0 : ℚ) / d

def verify (i : Nat) (r : Block) : IO Bool := do
  let n := r.gains.size
  unless 0 < n && 0 < r.scale && r.cdf.size == n && r.mass.size == n &&
      0 < r.date && r.date ≤ n+1 do
    throw <| IO.userError s!"Invalid purchase lottery at {i}"
  let c : ℚ := r.setup
  let g := lookup r.gains 1
  let F := lookup r.cdf r.scale
  let μ := lookup r.mass r.scale
  let R := (r.risk : ℚ) / r.scale
  unless check c g F μ n R do
    throw <| IO.userError s!"Unmatched stopping and purchase bounds at {i}"
  let worst := fun j => dateRegret c g j (min j n)
  unless worst r.date == (r.pure : ℚ) do
    throw <| IO.userError s!"Wrong deterministic risk at {i}"
  for j in [1:n+2] do
    unless (r.pure : ℚ) ≤ worst j do
      throw <| IO.userError s!"Better deterministic date {j} at {i}"
    if j ≤ n && g j == 0 then
      unless F j == F (j-1) && j != r.date do
        throw <| IO.userError s!"Unnecessary purchase on date {j} at {i}"
  return r.risk > 0

end OnlineCertificate

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Expected one input path"
  let blocks : Array OnlineCertificate.Block ← IO.ofExcept
    (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  if blocks.isEmpty then throw <| IO.userError "Empty purchase ledger"
  let mut positive := 0
  for block in blocks, i in [:blocks.size] do
    if ← OnlineCertificate.verify i block then positive := positive + 1
  IO.println (Json.mkObj [("checked", toJson blocks.size), ("positive", toJson positive)]).compress
