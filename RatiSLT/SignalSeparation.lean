/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeCalculus
import RatiSLT.AdaptiveRecovery

/-! # Comparing likelihoods on one side of the truth

Candidates separated from a better signal are exponentially
disfavored in squared probe strength, uniformly over both signals.
The comparison does not require either to be the true signal.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open MeasureTheory Set Filter BinaryEvidence
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w r b c ε : ℝ}
variable {D : Design} {A : (n : ℕ) → Fin n → Bool}

theorem score_antitone (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool)
    (hv : |v| ≤ 1) (hw : |w| ≤ 1) (hle : v ≤ w) : score d w a ≤ score d v a := by
  rcases hle.eq_or_lt with rfl | h
  · exact le_rfl
  have hp := curvature_pos
  have hb := strength_nonneg d
  have he := (show 0 ≤ 2 * curvature * strength d * (w - v) ^ 2 by positivity).trans
    (score_decrease hd hv hw a)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left he (sub_pos.mpr h))

theorem likelihood_gap_bound (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1)
    (hv : |v| ≤ 1) (hw : |w| ≤ 1) (ho : v ≤ w ∧ w ≤ u ∨ u ≤ w ∧ w ≤ v)
    (hr : 0 < r) (hgap : r ≤ |v - w|)
    (hs : |score d u a| ≤ curvature * r ^ 2 / 4 * strength d) :
    likelihood d a v ≤ Real.exp (-(curvature * r ^ 2 / 2 * strength d)) * likelihood d a w := by
  have hle : score d w a * (v - w) ≤ score d u a * (v - w) := by
    rcases ho with ⟨hl, ht⟩ | ⟨ht, hl⟩
    · exact mul_le_mul_of_nonpos_right (score_antitone hd a hw hu ht) (sub_nonpos.mpr hl)
    exact mul_le_mul_of_nonneg_right (score_antitone hd a hu hw ht) (sub_nonneg.mpr hl)
  have ha : |score d u a| * |v - w| ≤ curvature * r ^ 2 / 4 * strength d * 2 :=
    mul_le_mul hs ((abs_sub _ _).trans (by linarith only [hv, hw])) (abs_nonneg _)
      ((abs_nonneg _).trans hs)
  rw [← abs_mul] at ha
  have hsq := pow_le_pow_left₀ hr.le hgap 2
  rw [sq_abs] at hsq
  have hb := (mul_le_mul_of_nonneg_left hsq
    (mul_nonneg curvature_pos.le (strength_nonneg d))).trans (divergence_bounds hd hw hv).1
  rw [← div_le_iff₀ (likelihood_pos d a w), likelihood_ratio, Real.exp_le_exp]
  linarith only [hb, hle, (abs_le.mp ha).2]

/-- Separation is uniform even when row lengths and true signals vary. -/
theorem family_separation {N : ℕ → ℕ} {D : (n : ℕ) → Fin (N n) → ℝ}
    {A : (n : ℕ) → Fin (N n) → Bool} {U : ℕ → ℝ}
    (hd : ∀ n i, |D n i| ≤ 1) (hu : ∀ n, |U n| ≤ 1)
    (hB : Tendsto (fun n => strength (D n)) atTop atTop)
    (hx : Tendsto (fun n => score (D n) (U n) (A n) / strength (D n)) atTop (𝓝 0))
    (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v w : ℝ, |v| ≤ 1 → |w| ≤ 1 →
      (v ≤ w ∧ w ≤ U n ∨ U n ≤ w ∧ w ≤ v) → r ≤ |v - w| →
      likelihood (D n) (A n) v ≤ ε * likelihood (D n) (A n) w := by
  have hp := curvature_pos
  have ht : Tendsto (fun n => Real.exp (-(curvature * r ^ 2 / 2 * strength (D n))))
      atTop (𝓝 0) := by
    simp_rw [Real.exp_neg]
    exact (Real.tendsto_exp_atTop.comp
      (hB.const_mul_atTop (show 0 < curvature * r ^ 2 / 2 by positivity))).inv_tendsto_atTop
  have hs := (tendsto_zero_iff_abs_tendsto_zero _).mp hx
  filter_upwards [ht.eventually (gt_mem_nhds he),
    hs.eventually (gt_mem_nhds (show 0 < curvature * r ^ 2 / 4 by positivity)),
    hB.eventually (eventually_gt_atTop 0)] with n hn hm hb v w hv hw ho hgap
  rw [Function.comp_apply, abs_div, abs_of_pos hb, div_lt_iff₀ hb] at hm
  exact (likelihood_gap_bound (hd n) (hu n) hv hw ho hr hgap hm.le).trans
    (mul_le_mul_of_nonneg_right hn.le (likelihood_pos _ _ _).le)

/-- A pathwise statement for arbitrary arrays, including adaptive rows. -/
theorem likelihood_separation (hd : ∀ n i, |D n i| ≤ 1) (hu : |u| ≤ 1)
    (hB : Tendsto (fun n => strength (D n)) atTop atTop)
    (hx : Tendsto (fun n => score (D n) u (A n) / strength (D n)) atTop (𝓝 0))
    (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v w : ℝ, |v| ≤ 1 → |w| ≤ 1 →
      (v ≤ w ∧ w ≤ u ∨ u ≤ w ∧ w ≤ v) → r ≤ |v - w| →
      likelihood (D n) (A n) v ≤ ε * likelihood (D n) (A n) w :=
  family_separation (N := id) (U := fun _ => u) hd (fun _ => hu) hB hx hr he

end Rati.SLT.DiscountProbe
