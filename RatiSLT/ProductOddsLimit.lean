/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductOdds
import RatiSLT.ProductDecision

/-!
# Limiting model odds for an identified nonzero product

When the two product reports learn their conditional costs at the
same nonzero signal, the limiting Bayes factor is the density ratio
-log |x|. This also holds at the endpoints, where it is zero. For
interior signals, a price between the two costs determines a unique
prior odds threshold for the limiting decision.
-/

noncomputable section
namespace Rati.SLT.ProductModel

open Filter ProductDecision
open scoped Topology

/-- Direct-model probability at nonzero signal, extended at zero
for nonnegative odds ρ of the latent model against the direct model. -/
def limitingProb (ρ x : ℝ) :=
  if x = 0 ∧ 0 < ρ then 0 else 1 / (1 + ρ * (-Real.log |x|))

def limitingCost (ρ x : ℝ) := limitingProb ρ x * (x ^ 2 + ρ / 2 * (1 - x ^ 2))

def threshold (x t : ℝ) := (t - x ^ 2) / ((-Real.log |x|) * (cost x - t))

variable {ρ x t : ℝ} {F : ℕ → ℝ → ℝ}

theorem cost_positive (hx : x ≠ 0) (hu : |x| ≤ 1) : 0 < cost x := by
  rcases hu.eq_or_lt with h | h
  · have he : x ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
    simp [cost, he]
  exact (sq_pos_of_ne_zero hx).trans (cost_strict hx h).1

theorem factor_tendsto (hx : x ≠ 0) (hu : |x| ≤ 1)
    (hF : ∀ n, Continuous (F n)) (hp : ∀ n x, 0 < F n x)
    (hd : Tendsto (fun n => directCost (F n)) atTop (𝓝 (x ^ 2)))
    (hl : Tendsto (fun n => latentCost (F n)) atTop (𝓝 (cost x))) :
    Tendsto (fun n => factor (F n)) atTop (𝓝 (-Real.log |x|)) := by
  have he := (tendsto_const_nhds (x := 1) |>.sub hd).div (hl.const_mul 2)
    (mul_pos (by norm_num) (cost_positive hx hu)).ne'
  rw [show (1 - x ^ 2) / (2 * cost x) = -Real.log |x| by
    rw [div_eq_iff (mul_pos (by norm_num) (cost_positive hx hu)).ne', Real.log_abs]
    linarith only [log_mul_cost hx]] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Pi.div_apply]
  rw [div_eq_iff (mul_pos (by norm_num) (latentCost_pos (hF n) (hp n))).ne']
  linarith only [factor_identity (hF n) (hp n)]

theorem limitingProb_eq (hx : x ≠ 0) (ρ : ℝ) :
    limitingProb ρ x = 1 / (1 + ρ * (-Real.log |x|)) := by
  simp [limitingProb, hx]

theorem models_tendsto (hx : x ≠ 0) (hu : |x| ≤ 1)
    (hF : ∀ n, Continuous (F n)) (hp : ∀ n x, 0 < F n x)
    (hd : Tendsto (fun n => directCost (F n)) atTop (𝓝 (x ^ 2)))
    (hl : Tendsto (fun n => latentCost (F n)) atTop (𝓝 (cost x)))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 ρ)) (hρ : 0 ≤ ρ) :
    Tendsto (fun n => directProb (r n) (F n)) atTop (𝓝 (limitingProb ρ x)) ∧
      Tendsto (fun n => rewardCost (r n) 2 (F n)) atTop (𝓝 (limitingCost ρ x)) := by
  have hk := factor_tendsto hx hu hF hp hd hl
  have hn : 0 ≤ -Real.log |x| := neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) hu)
  have ho := tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))
  have ht : Tendsto (fun n => directProb (r n) (F n)) atTop (𝓝 (limitingProb ρ x)) := by
    rw [limitingProb_eq hx]
    exact (ho.div (ho.add (hr.mul hk)) (by positivity)).congr'
      (Eventually.of_forall fun n => (prob_factor (hF n) (hp n) _).symm)
  exact ⟨ht, (ht.mul (hd.add ((hr.div_const 2).mul (ho.sub hd)))).congr'
    (Eventually.of_forall fun n => (average_eq (hF n) (hp n) _).symm)⟩

theorem threshold_pos (hx : x ≠ 0) (hu : |x| < 1) (ht : x ^ 2 < t) (ht' : t < cost x) :
    0 < threshold x t := div_pos (sub_pos.mpr ht)
  (mul_pos (neg_pos.mpr (Real.log_neg (abs_pos.mpr hx) hu)) (sub_pos.mpr ht'))

theorem threshold_iff (hx : x ≠ 0) (hu : |x| < 1) (ht : t < cost x) (hρ : 0 ≤ ρ) :
    (limitingCost ρ x < t ↔ ρ < threshold x t) ∧
    (t < limitingCost ρ x ↔ threshold x t < ρ) := by
  have hk := neg_pos.mpr (Real.log_neg (abs_pos.mpr hx) hu)
  have hp := mul_pos hk (sub_pos.mpr ht)
  have he := log_mul_cost hx
  rw [← Real.log_abs] at he
  rw [limitingCost, limitingProb_eq hx, one_div, inv_mul_eq_div, threshold,
    div_lt_iff₀ (by positivity), lt_div_iff₀ hp, lt_div_iff₀ (by positivity), div_lt_iff₀ hp]
  constructor <;> constructor <;> intro h <;> linarith only [h, congrArg (ρ * ·) he]

end Rati.SLT.ProductModel
