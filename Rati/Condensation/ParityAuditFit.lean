/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAuditBounds
import Rati.Learning.PairedRows

/-!
# A single simulator for all four rows

Prescribe the common output law to use when the two bits disagree.
Center a signed candidate pair on this law, then clip and normalize
one side and reflect to get the other side.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public.Audit
open Set TwoReader Masks Rati.Learning
open Channel Rati.Math

variable (n : Noise) {Y : Type} [Fintype Y] (K : Channel State Y ℝ)

theorem center_sum : ∑ y, center (column K y) = 1 := by
  simp only [center, column, ← Finset.sum_div, Finset.sum_add_distrib, ProbDist.sum_eq_one]
  norm_num

def target : ProbDist Y ℝ where
  prob y := shifted (tilt n) (column K y)
  nonneg y := add_nonneg
    (mul_nonneg (sub_nonneg.mpr (balance n).half)
      (div_nonneg (add_nonneg ((K _).nonneg y) ((K _).nonneg y)) zero_le_two))
    (mul_nonneg (balance n).nonneg (add_nonneg ((K _).nonneg y) ((K _).nonneg y)))
  sum_eq_one := by
    simp only [shifted, Finset.sum_add_distrib, ← Finset.mul_sum, center_sum]
    simp only [column, ProbDist.sum_eq_one]
    ring

theorem fit :
    ∃ (G : Channel Bool Y ℝ) (b : Bool),
      (∀ i y, (G.comp (bitChannel n)) (i, !i) y = target n K y) ∧
      (∀ y, (G.comp (bitChannel n)) (b, b) y + (G.comp (bitChannel n)) (!b, !b) y =
        2 * target n K y) ∧
      ∀ y, (G.comp (bitChannel n)) (b, b) y ≤
        max (K (b, b) y + target n K y - center (column K y)) (ratio n * target n K y) := by
  let H := target n K
  let u := fun b y => H y + (K (b, b) y - center (column K y)) / (1 - ratio n)
  have u_sum (y) : u true y + u false y = 2 * H y := by
    simp only [u, center, column]
    ring
  obtain ⟨G, b, a, e⟩ := PairedRows.split H u u_sum
  have d (i : Bool) (y : Y) : (G.comp (bitChannel n)) (i, i) y =
      ratio n * H y + (1 - ratio n) * G i y := by
    have h := congrArg (fun r => agreementFlip n.p * r) (a y)
    cases i <;> simp [comp_apply, bit_true, bit_false, announce, ratio] <;> linarith only [h]
  refine ⟨G, b, ?_, ?_, ?_⟩
  · intro i y
    change _ = H y
    cases i <;> simp [comp_apply, bit_true, bit_false, announce] <;> linarith only [a y]
  · intro y
    rw [d, d]
    have h := congrArg (fun v => (1 - ratio n) * v) (a y)
    change _ = 2 * H y
    cases b <;> simp only [Bool.not_true, Bool.not_false] <;> linarith only [h]
  intro y
  rw [d]
  have p := sub_pos.mpr (ratio_mem n).2
  rcases le_max_iff.mp (e y) with v | v
  · apply le_max_of_le_left
    change _ ≤ K (b, b) y + H y - center (column K y)
    have h := mul_le_mul_of_nonneg_left v p.le
    rw [show u b y = H y +
      (K (b, b) y - center (column K y)) / (1 - ratio n) from rfl,
      mul_add, mul_div_cancel₀ _ p.ne'] at h
    linarith only [h]
  apply le_max_of_le_right
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos p.le v)

end Rati.Condensation.NoisyParity.Words.Public.Audit
