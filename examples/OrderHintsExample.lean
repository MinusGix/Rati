import examples.OrderHints

/-!
The names play no part in the search. The local theorems give the
three roles for `Nat.max`. A second proof of one role makes the
nomination ambiguous and the tactic falls back to plain `grind`.
-/

namespace OrderHintsExample

open Lean BundleSearch

theorem firstBound (x y : Nat) : x ≤ max x y := Nat.le_max_left x y

theorem secondBound (x y : Nat) : y ≤ max x y := Nat.le_max_right x y

theorem combine (x y z : Nat) (h : x ≤ z) (k : y ≤ z) : max x y ≤ z :=
  Nat.max_le.mpr ⟨h, k⟩

theorem spec (x y z : Nat) : max x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  rati_grind_bounds

run_cmd do
  let some p := query (← getConstInfo ``spec).type | throwError "Expected a bound"
  let (_, names) := nominate (← getEnv).toKernelEnv p
  unless names == #[#[``firstBound], #[``secondBound], #[``combine]] do
    throwError "Unexpected choices {names}"

theorem sameRole (x y : Nat) : x ≤ max x y := firstBound x y

run_cmd do
  let some p := query (← getConstInfo ``spec).type | throwError "Expected a bound"
  let (_, names) := nominate (← getEnv).toKernelEnv p
  unless names.map Array.size == #[2, 1, 1] do throwError "Expected an ambiguous first bound"

example (n : Nat) : n = n := by rati_grind_bounds

end OrderHintsExample
