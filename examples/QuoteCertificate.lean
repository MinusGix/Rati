import Rati.LogicalInduction.QuoteReceipt
import Lean

/-!
# Check portfolios submitted for the acquisition price experiment

Read one exact two-world audit and one or more numerical runs. The
guarantee concerns the submitted fractions. Replaying the solver and
estimating floating-point roundoff are independent of these checks.
-/

open Lean Rati.LogicalInduction.QuoteDistance

namespace QuoteCertificate

abbrev Row := Fin 5 → ℚ
abbrev Weights := Fin 2 → ℚ

structure Audit where
  claims : Array String
  worlds : Array String
  rows : Array (Array String)
  hybrid : Array String
  corrected : Array String
  portfolio : Array String
  weights : Array String
  distance : String
  switch : Bool
  deriving FromJson

structure Snapshot where
  t : Nat
  weights : Array String
  portfolio : Array String
  lower : String
  upper : String
  worst : String
  robust : String
  right : String
  union : String
  switch : Bool
  theorem_lower : String
  meets_reference : Bool
  deriving FromJson

structure Run where
  claims : Array String
  worlds : Array String
  distance : String
  tau : String
  exact_switch : Bool
  steps : Array Snapshot
  deriving FromJson

def fraction (s : String) : Except String ℚ := do
  let bad := "Invalid fraction " ++ s
  match s.splitOn "/" with
  | [a] =>
    let some x := a.toInt? | throw bad
    return x
  | [a,b] =>
    let some x := a.toInt? | throw bad
    let some d := b.toNat? | throw bad
    if d == 0 then throw bad
    return (x : ℚ) / d
  | _ => throw bad

def vec (k : ℕ) (xs : Array String) : Except String (Fin k → ℚ) := do
  unless xs.size == k do throw "Invalid dimensions"
  let vs ← xs.mapM fraction
  return fun j => vs[j.val]!

structure Panel where
  A : Fin 2 → Row
  v : Row
  d : ℚ

def mix (p : Panel) (w : Weights) (j : Fin 5) := ∑ i, w i * p.A i j

def worth (p : Panel) (h : Row) (i : Fin 2) := ∑ j, h j * (p.v j - p.A i j)

def switched (v z : Row) : Bool := decide (v 2 < v 3 ∧ z 3 < z 2)

def balanced (v : Row) := v 1 + v 2 + v 4 == v 0 + v 3

def verifyAudit (a : Audit) : Except String Panel := do
  unless a.claims == #["skip","left","right","union","shared"] &&
      a.worlds == #["train","validation"] && a.rows.size == 2 do
    throw "Expected the five acquisition claims and two development rows"
  let x ← vec 5 a.rows[0]!
  let y ← vec 5 a.rows[1]!
  let p : Panel := ⟨(fun i => if i == 0 then x else y), ← vec 5 a.hybrid, ← fraction a.distance⟩
  let z ← vec 5 a.corrected
  let w ← vec 2 a.weights
  let h ← vec 5 a.portfolio
  let r : Receipt (Fin 2) (Fin 5) := ⟨w,h,p.d,p.d,p.d⟩
  unless balanced x && balanced y && balanced p.v &&
      decide (∀ j, 0 ≤ x j ∧ x j ≤ 1 ∧ 0 ≤ y j ∧ y j ≤ 1 ∧
        min (x j) (y j) ≤ p.v j ∧ p.v j ≤ max (x j) (y j) ∧ z j = mix p w j) &&
      p.v 0 == x 0 && p.v 1 == x 1 && p.v 2 == y 2 && p.v 4 == x 4 &&
      switched p.v z == a.switch && decide (0 ≤ p.d ∧ (∑ j, |h j|) ≤ 1) &&
      r.check p.A p.v 0 do
    throw "Invalid exact audit"
  return p

def verifyRun (a : Audit) (p : Panel) (trial : Run) : Except String Unit := do
  let τ ← fraction trial.tau
  unless trial.claims == a.claims && trial.worlds == a.worlds && trial.distance == a.distance &&
      trial.exact_switch == a.switch && decide (0 ≤ τ ∧ τ ≤ 1) &&
      trial.steps.map (·.t) == (Array.range 9).map (fun k => 4 ^ k) do
    throw "Incompatible panel, tolerance or horizons"
  for s in trial.steps do
    let w ← vec 2 s.weights
    let h ← vec 5 s.portfolio
    let lo ← fraction s.lower
    let hi ← fraction s.upper
    let worst ← fraction s.worst
    let floor ← fraction s.robust
    let ref ← fraction s.theorem_lower
    let r : Receipt (Fin 2) (Fin 5) := ⟨w,h,lo,hi,floor⟩
    let norm := ∑ j, |h j|
    let z := mix p w
    unless r.check p.A p.v τ && decide (∀ j, |h j| ≤ 2) &&
        decide (lo ≤ p.d ∧ p.d ≤ hi ∧ ∃ j, |p.v j - z j| = hi) &&
        lo == max 0 (worst / norm) && worst == min (worth p h 0) (worth p h 1) &&
        floor == worst - τ * norm && (← fraction s.right) == z 2 && (← fraction s.union) == z 3 &&
        switched p.v z == s.switch && ref == max 0 (p.d - τ) ^ 2 - 32 / s.t &&
        decide (ref ≤ floor) == s.meets_reference &&
        decide (max 0 (hi - τ) ^ 2 - 32 / (s.t : ℚ) ≤ floor) do
      throw s!"Invalid certificate at step {s.t}"

end QuoteCertificate

open QuoteCertificate

def main (args : List String) : IO Unit := do
  let audit :: first :: rest := args
    | throw <| IO.userError "Expected an audit and at least one run"
  let a : Audit ← IO.ofExcept (Json.parse (← IO.FS.readFile audit) >>= fromJson?)
  let p ← IO.ofExcept (verifyAudit a)
  for path in first :: rest do
    let trial : Run ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
    IO.ofExcept ((verifyRun a p trial).mapError (fun e => path ++ " " ++ e))
  IO.println s!"Verified exact distance and {9*(rest.length+1)} portfolio certificates"
