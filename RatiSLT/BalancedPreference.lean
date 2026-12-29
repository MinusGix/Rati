/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BalancedPrior
import RatiSLT.PowerConcentration

/-! # Opposite strict preferences with identical magnitude information

For each member of the balanced family the entire preference is an
exact difference of consecutive even direct moments divided by the
latent evidence factor. This fixes its sign on every record.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped Topology

variable {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
variable {L : ℕ → ℝ → ℝ}
variable {m : ℕ} {v : ℝ → ℝ}

theorem evenMean_lt (hc : Continuous F) (hp : ∀ x, 0 < F x) (m : ℕ) :
    evenMean F (m + 1) < evenMean F m := by
  have hd := direct_pos hc hp
  refine (div_lt_div_iff_of_pos_right hd).mpr
    ((div_lt_div_iff_of_pos_right zero_lt_two).mpr ?_)
  have hi (k : ℕ) : Continuous (fun x => evenWeight k x * F x) := by
    unfold evenWeight
    fun_prop
  have he (x) : evenWeight (m + 1) x = evenWeight m x * x ^ 2 := by
    rw [evenWeight, evenWeight, Nat.mul_add, Nat.mul_one, pow_add]
  refine SymmetricTilt.integral_strict (hi (m + 1)) (hi m) (fun x hx => ?_)
    ⟨1 / 2, by norm_num, ?_⟩
  · rw [he]
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (evenWeight_nonneg _ _) ?_)
      (hp x).le
    simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx) (n := 2)
  rw [he]
  exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _) (by norm_num)) (hp _)

theorem balanced_identity (hc : Continuous F) (hp : ∀ x, 0 < F x) (m : ℕ) :
    2 * factor F * rewardMean (balancedDensity m) (slice F) id =
      (evenMean F (m + 2) - evenMean F (m + 1)) / (m + 3) := by
  have he : fiberPrimitive (balancedDensity m) = fun x =>
      (m + 3 : ℝ)⁻¹ * (evenWeight (m + 1) x - evenWeight (m + 2) x) := by
    ext x
    rw [balanced_primitive, evenWeight, evenWeight, div_eq_inv_mul]
    congr 1
    rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, pow_add, mul_sub, mul_one]
  have hh (k : ℕ) : Continuous (evenWeight k) := by unfold evenWeight; fun_prop
  rw [(balanced_flat m).signed_value (balanced_continuous m) hc hp, balanced_imbalance,
    zero_sub, he, directMean_mul, directMean_sub hc (hh _) (hh _), evenMean, evenMean,
    div_eq_inv_mul, ← mul_neg, neg_sub]

theorem balanced_negative (hc : Continuous F) (hp : ∀ x, 0 < F x) (m : ℕ) :
    rewardMean (balancedDensity m) (slice F) id < 0 := by
  have hh : evenMean F (m + 2) - evenMean F (m + 1) < 0 :=
    sub_neg.mpr (evenMean_lt hc hp (m + 1))
  apply (mul_lt_mul_iff_right₀ (mul_pos zero_lt_two (factor_pos hc hp))).mp
  rw [balanced_identity hc hp, mul_zero]
  exact div_neg_of_neg_of_pos hh (by positivity)

theorem balanced_mirror_positive (hc : Continuous F) (hp : ∀ x, 0 < F x) (m : ℕ) :
    0 < rewardMean (mirror (balancedDensity m)) (slice F) id := by
  rw [rewardMean_mirror_id hc hp]
  exact neg_pos.mpr (balanced_negative hc hp m)

theorem balanced_payoffs (hc : Continuous F) (hp : ∀ x, 0 < F x) (m : ℕ)
    (hg : Continuous g) (he : ∀ x, g (-x) = g x) :
    rewardMean (balancedDensity m) (slice F) g = latentMean F g ∧
      rewardMean (mirror (balancedDensity m)) (slice F) g = latentMean F g := by
  rw [rewardMean_mirror_even hc hp he]
  have hh := (balanced_flat m).reward_even (balanced_continuous m) hc hp hg he
  exact ⟨hh, hh⟩

theorem balanced_evidence (hc : Continuous F) (hp : ∀ x, 0 < F x) (m : ℕ) :
    latent F (balancedDensity m) = latent F 1 ∧
      latent F (mirror (balancedDensity m)) = latent F 1 := by
  rw [latent_reflect]
  have hh := (balanced_flat m).evidence (balanced_continuous m) hc hp
  exact ⟨hh, hh⟩

end Rati.SLT.ProductModel
