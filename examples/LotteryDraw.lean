import Rati.Bridge.ActivationDraw
import Lean

/-!
# Draw one complete trigger per proof file

Input is an array of lotteries with integer masses and a file count. The
only assumption about randomness is independent, uniform bytes. A draw
is outside the individual request loop. Charge both the random calls and
the exact map to a branch. Log the candidate integers after measuring.
-/

open Lean Rati.Bridge.ActivationDraw

namespace LotteryDraw

structure Request where
  mass : List Nat
  count : Nat
  deriving FromJson

structure Receipt where
  candidates : Array Nat
  index : Nat
  work : Nat
  deriving ToJson

/-- Big-endian conversion uses no floating point arithmetic. -/
def number (bytes : ByteArray) : Nat :=
  bytes.foldl (fun acc byte => acc * 256 + byte.toNat) 0

def sample (mass : List Nat) (size range : Nat) : IO Receipt := do
  let start ← IO.getNumHeartbeats
  let mut candidates := #[]
  repeat
    let word := number (← IO.getRandomBytes size.toUSize)
    candidates := candidates.push word
    if let some index := draw mass range word then
      let work := (← IO.getNumHeartbeats) - start
      return ⟨candidates, index, work⟩
  throw <| IO.userError "Unreachable"

def collect (r : Request) : IO (Array Receipt) := do
  let total := r.mass.sum
  unless total > 0 && r.count > 0 do
    throw <| IO.userError "Empty lottery or workload"
  let size := total.log2 / 8 + 5
  unless size.toUSize.toNat == size do throw <| IO.userError "Lottery too large"
  let range := 256 ^ size
  let mut receipts := #[]
  for _ in [:r.count] do
    receipts := receipts.push (← sample r.mass size range)
  return receipts

end LotteryDraw

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Expected a lottery input file"
  let inputs : Array LotteryDraw.Request ← IO.ofExcept
    (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  IO.println (toJson (← inputs.mapM LotteryDraw.collect)).compress
