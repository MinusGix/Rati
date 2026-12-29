import Rati.Bridge.ActivationInspection
import Rati.Bridge.ActivationPrice
import Lean

/-!
# Check the fitted diagnostic and the complete path of proof rewards

Use the original table with separate setup, inspection, proof counts and
work. Construct the augmented problem in Lean. At each endpoint the second
certificate on the same trigger settles the tie break by `least_of_checks`.
To cover an interval, the right endpoint's least trigger must also attain
the left optimum. Then `interval` gives optimality throughout and `least_mono`
gives least optimality in the open interval via `interior_iff`.
-/

open Lean Rati.Bridge Rati.Bridge.ActivationInspection

namespace InspectionCertificate

abbrev Signal := Fin 16 × Bool

def index (s : Signal) : Nat := 2*s.1.val + s.2.toNat

structure Table where
  counts : Array Nat
  work : Array Int
  inspection : Array Nat
  cost : Array Nat
  seen : Array (Array Nat)
  deriving FromJson

structure Certificate where
  num : Nat
  den : Nat
  free : Bool
  active : Array Nat
  allocation : Array (Array Nat)
  tie : Array (Array Nat)
  deriving FromJson, Inhabited

structure Path where
  witnesses : Array Certificate
  deriving FromJson

structure Fit where
  table : Table
  paid : Certificate
  free : Certificate
  path : Path
  deriving FromJson

def idsOK (ids : Array Nat) : Bool := ids.all (· < 32) && ids.toList.eraseDups.length == ids.size

def mask (ids : Array Nat) := Finset.univ.filter fun s : Signal => ids.contains (index s)

/-- Check the least trigger at the given price and an alternative trigger
that should also be optimal there. The latter uses the same dual witness. -/
def verify (t : Table) (c : Certificate) (other : Array Nat) : IO Unit := do
  let n := t.cost.size
  unless c.den > 0 && idsOK c.active && idsOK other do throw <| IO.userError "Invalid mask or price"
  for rows in [c.allocation, c.tie] do
    unless rows.size == n + 16 && rows.all (·.size == 32) do
      throw <| IO.userError "Invalid inspection allocation"
  let seen := fun i : Fin n => mask t.seen[i.val]!
  let gain := fun s : Signal => (1000 : ℚ) * c.num * t.counts[index s]! -
    (c.den : ℚ) * t.work[index s]!
  let fee := fun j : Fin 16 => if c.free then (0 : ℚ) else (c.den : ℚ) * t.inspection[j.val]!
  let cost := fun i : Fin n => (c.den : ℚ) * t.cost[i.val]!
  let row := fun b : Fin n ⊕ Fin 16 => Sum.elim Fin.val (fun j => n + j.val) b
  let cert := fun (x : Array (Array Nat)) (b : Fin n ⊕ Fin 16) (s : Signal) =>
    ((x[row b]!)[index s]! : ℚ)
  let T := mask c.active
  unless check seen gain cost fee T (cert c.allocation) do
    throw <| IO.userError "Suboptimal diagnostic or incorrect allocation"
  unless Activation.check (augmentedSeen seen) (fun s => 33 * augmentedGross gain fee s - 1)
      (fun b => 33 * augmentedCost cost fee b) T (cert c.tie) do
    throw <| IO.userError "Uncertified tie break"
  unless value seen gain cost fee (mask other) == value seen gain cost fee T do
    throw <| IO.userError "Interval certificate does not extend to the lower endpoint"

def run (fit : Fit) : IO Unit := do
  let t := fit.table
  if t.counts.size != 32 || t.work.size != 32 || t.inspection.size != 16 ||
      t.seen.size != t.cost.size || t.cost.isEmpty || !t.seen.all idsOK then
    throw <| IO.userError "Invalid raw training panel"
  for (c, free) in [(fit.paid, false), (fit.free, true)] do
    unless c.num == 1000 && c.den == 1 && c.free == free do
      throw <| IO.userError "Wrong deployment price"
    verify t c c.active
  let w := fit.path.witnesses
  if w.size < 2 || w[0]!.num != 0 || w.back!.num != 5000 * w.back!.den then
    throw <| IO.userError "Incomplete price range"
  for c in w, i in [:w.size] do
    if c.free then throw <| IO.userError "Missing price of inspection"
    if let some z := w[i+1]? then
      unless c.num * z.den < z.num * c.den && c.active.all z.active.contains do
        throw <| IO.userError "Unordered prices or triggers"
      verify t c z.active
    else
      verify t c c.active
  IO.println s!"Certified 2 choices and {w.size-1} price intervals on {t.cost.size} files"

end InspectionCertificate

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Expected fit.json"
  let fit ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  InspectionCertificate.run fit
