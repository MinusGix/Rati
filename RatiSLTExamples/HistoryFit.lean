/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ContrastRisk
import RatiSLTExamples.HistoryWindows

/-!
# Estimation without knowing the exponent

Use the expected early and late weighted counts to define an inverse
for the reward. The same inverse works from constant mismatch all the
way to inverse square root decay. It need never recover the exponent.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Rati.Learning BinaryRegression Contrast Filter Set
open scoped Topology

def slope (n : ℕ) := curvature / 6 * logSize n

/-- The two-dimensional observation consists of weighted signed counts. -/
def counts (n : ℕ) := observe (weights n)

def recover (n : ℕ) := read domain (predictor n) Prod.fst (weights n) (slope n)

/-- Use zero for small samples, for which the asymptotic lower
bounds on the window lengths are not needed. -/
def estimateReward (n : ℕ) (a : Fin n → Bool) :=
  if 4 ≤ logSize n then recover n (counts n a) else 0

variable {n : ℕ} {w v : ℝ × ℝ}

theorem slope_pos (hl : 4 ≤ logSize n) : 0 < slope n :=
  mul_pos (div_pos curvature_pos (by norm_num)) (by linarith)

theorem drift_lower_of_bounds (hw : ∀ i, |predictor n w i| ≤ 1)
    (hv : ∀ i, |predictor n v i| ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (d : Fin n → ℝ) (h : ∀ i, d i = 0 ∨ (0 < d i ∧
      d i * r ≤ predictor n w i - predictor n v i)) :
    2 * curvature * strength d * r ≤ drift (predictor n w) d - drift (predictor n v) d := by
  rw [strength, drift, drift, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases h i with he | ⟨hd, he⟩
  · simp [he]
  have ht := tanh_slope (hw i) (hv i)
    (sub_nonneg.mp ((mul_nonneg hd.le hr).trans he))
  have hp := (mul_le_mul_of_nonneg_left he (mul_pos (by norm_num) curvature_pos).le).trans ht
  linarith only [mul_le_mul_of_nonneg_left hp hd.le]

theorem drift_lower (hw : w ∈ domain) (hv : v ∈ domain) {r : ℝ} (hr : 0 ≤ r)
    (d : Fin n → ℝ) (h : ∀ i, d i = 0 ∨ (0 < d i ∧
      d i * r ≤ predictor n w i - predictor n v i)) :
    2 * curvature * strength d * r ≤ drift (predictor n w) d - drift (predictor n v) d :=
  drift_lower_of_bounds (predictor_mem hw) (predictor_mem hv) hr d h

private theorem separate_ordered (hn : 1 ≤ n) (hl : 4 ≤ logSize n)
    (hw : w ∈ domain) (hv : v ∈ domain) (h : v.1 ≤ w.1) :
    ∃ j, slope n * |w.1 - v.1| ≤
      |drift (predictor n w) (weights n j) - drift (predictor n v) (weights n j)| := by
  have hm : 1 ≤ (cut n : ℝ) :=
    by exact_mod_cast (Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hn))
  have hc := curvature_pos
  have hr : 0 ≤ (w.1 - v.1) / 3 := by linarith
  have hb (d : Fin n → ℝ) (hd : logSize n / 4 ≤ strength d) :
      slope n * |w.1 - v.1| ≤ 2 * curvature * strength d * ((w.1 - v.1) / 3) := by
    rw [slope, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc.le) hr]
  rcases power_split h (sub_nonneg.mpr hw.2.2) (sub_nonneg.mpr hv.2.2) hm with h₁ | h₂
  · refine ⟨false, (hb (early n) (early_lower n)).trans
      ((drift_lower hw hv hr _ ?_).trans (le_abs_self _))⟩
    intro i
    rw [early]
    split_ifs with hi
    · refine Or.inr ⟨exposure_pos _, ?_⟩
      rw [predictor_factor, predictor_factor, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (h₁ _ ⟨by simp, by exact_mod_cast hi⟩) (exposure_pos i).le
    · exact Or.inl rfl
  · refine ⟨true, ?_⟩
    rw [abs_sub_comm (drift _ _)]
    refine (hb (late n) (late_lower hn hl)).trans
      ((drift_lower hv hw hr _ ?_).trans (le_abs_self _))
    intro i
    rw [late]
    split_ifs with hi
    · exact Or.inl rfl
    refine Or.inr ⟨exposure_pos _, ?_⟩
    rw [predictor_factor, predictor_factor, ← mul_sub]
    have he := (cut_sq n).trans ((le_of_not_gt hi).trans (Nat.le_succ _))
    exact mul_le_mul_of_nonneg_left (h₂ _ (by exact_mod_cast he)) (exposure_pos i).le

theorem separates (hn : 1 ≤ n) (hl : 4 ≤ logSize n) :
    Separates domain (predictor n) Prod.fst (weights n) (slope n) := by
  intro w hw v hv
  rcases le_total v.1 w.1 with h | h
  · exact separate_ordered hn hl hw hv h
  · obtain ⟨j, hj⟩ := separate_ordered hn hl hv hw h
    exact ⟨j, by rwa [abs_sub_comm, abs_sub_comm (drift _ _)]⟩

theorem record_bound (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (hw : w ∈ domain)
    (a : Fin n → Bool) :
    (estimateReward n a - w.1) ^ 2 ≤
      (∑ j, projection (predictor n w) (weights n j) a ^ 2) / slope n ^ 2 := by
  rw [estimateReward, ite_eq_left hl]
  exact (separates hn hl).record_error (slope_pos hl) hw a

/-- The risk bound is uniform in reward and speed. -/
theorem risk_upper (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (hw : w ∈ domain) :
    (law (predictor n w)).expect (fun a => (estimateReward n a - w.1) ^ 2) ≤
      72 / curvature ^ 2 / logSize n := by
  simp only [estimateReward, ite_eq_left hl]
  refine ((separates hn hl).risk (slope_pos hl) hw).trans ?_
  have hb : (∑ j, strength (weights n j)) ≤ 2 * logSize n :=
    (total_strength n).trans ((harmonic_upper n).trans (by linarith))
  have hp : 0 < logSize n := by linarith
  have hc := curvature_pos
  refine (div_le_div_of_nonneg_right hb (sq_nonneg _)).trans_eq ?_
  unfold slope
  field_simp
  ring

end Rati.SLT.DiscountProbe.Ages
