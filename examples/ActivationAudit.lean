import Rati.Bridge.ActivationAudit

/-!
# An apparently coherent three-signal quote

Only the trigger containing all three signals is quoted at one. Every
supermodularity inequality holds. The recovered coefficient for all three
signals is positive, contradicting every nonnegative-fee explanation.
-/

namespace ActivationAuditExamples

open Finset Rati.Bridge.ActivationMarket Rati.Bridge.ActivationAudit
open Rati.Bridge.ActivationRecord

abbrev Signal := Fin 3

def catalog : Catalog Signal :=
  ⟨[∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, univ], by decide +kernel⟩

def cliff (T : Finset Signal) : ℚ := if T = univ then 1 else 0

def proposal : Claim Unit Signal → ℚ
  | (_, .inl T) => cliff T
  | (_, .inr _) => 0

theorem unit (T : Finset Signal) : 0 ≤ cliff T ∧ cliff T ≤ 1 := by
  unfold cliff
  split <;> norm_num

theorem supermodular (T U : Finset Signal) :
    cliff T + cliff U ≤ cliff (T ∪ U) + cliff (T ∩ U) := by
  by_cases ht : T = univ
  · simp [ht]
  by_cases hu : U = univ
  · simp [hu, add_comm]
  have t : cliff T = 0 := ite_eq_right ht
  have u : cliff U = 0 := ite_eq_right hu
  rw [t, u, add_zero]
  exact add_nonneg (unit _).1 (unit _).1

theorem passes_pairs (r : Comparison Unit Signal) :
    r.inequality.quote proposal ≤ r.inequality.upper := by
  rw [Comparison.inequality_quote]
  exact neg_nonpos.mpr (sub_nonneg.mpr (supermodular r.left r.right))

theorem triple : recover cliff univ = 1 := by decide +kernel

theorem fails : (test catalog () univ).quote proposal = 1 ∧ ¬ Fits cliff := by
  have three : 1 < (univ : Finset Signal).card := by decide
  constructor
  · rw [test_quote]
    change score cliff univ = 1
    simpa only [score, three, ↓reduceIte] using triple
  · intro h
    have bad := (fits_iff _).mp h univ three
    rw [triple] at bad
    exact one_pos.not_ge bad

theorem corrected :
    Fits (repair cliff) ∧ (∀ T, 0 ≤ repair cliff T ∧ repair cliff T ≤ 1) ∧
    repair cliff ∅ = 1/2 ∧ repair cliff univ = 1/2 := by
  exact ⟨repair_fits _, repair_unit _ unit, by decide +kernel⟩

end ActivationAuditExamples
