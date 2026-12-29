/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalWindows

/-! # Posterior tracking of the empirical best fit

All records obey the same concentration bound, even when the data
are adversarial. Compare a poorly fitting signal with an entire
window halfway to the optimum. Its likelihood is exponentially
small relative to the integrated likelihood.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w z R r : ℝ}
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {f : W → ℝ} {m ε : ℝ}

private theorem midpoint_order (hr : 0 < r) (hv : 4 * r < |v - z|)
    (hw : |w - (v + z) / 2| ≤ r) :
    (v ≤ w ∧ w ≤ z ∨ z ≤ w ∧ w ≤ v) ∧ r ≤ |v - w| := by
  obtain ⟨ha, hb⟩ := abs_le.mp hw
  rcases le_total v z with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hv
    exact ⟨Or.inl ⟨by linarith, by linarith⟩,
      le_trans (by linarith : r ≤ -(v - w)) (neg_le_abs _)⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hv
  exact ⟨Or.inr ⟨by linarith, by linarith⟩,
    le_trans (by linarith : r ≤ v - w) (le_abs_self _)⟩

namespace SignalInterval
variable (h : SignalInterval μ S f R)
include h

section
variable (hd : ∀ i, |d i| ≤ 1) (hz : SignalFit d a R z)
  (hr : 0 < r) (hm : 0 < m) (hw : WindowMass μ S f R r m)
include hd hz hr hm hw

theorem far_likelihood (hv : |v| ≤ R) (hg : 4 * r < |v - z|) :
    likelihood d a v ≤ Real.exp (-(curvature * r ^ 2 * strength d)) / m *
      ∫ w in S, likelihood d a (f w) ∂μ := by
  have ht : |(v + z) / 2| ≤ R := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), div_le_iff₀ zero_lt_two]
    exact (abs_add_le _ _).trans (by linarith only [hv, hz.mem])
  obtain ⟨T, hTS, hT, hp, hb⟩ := hw _ ht
  let c := Real.exp (-(curvature * r ^ 2 * strength d))
  have hc : 0 < c := Real.exp_pos _
  have : IsFiniteMeasure (μ.restrict T) :=
    ⟨by simpa using (measure_mono hTS).trans_lt h.finite.lt_top⟩
  have hi := h.integrable d a
  have hl : (∫ _ in T, likelihood d a v ∂μ) ≤
      ∫ w in T, c * likelihood d a (f w) ∂μ := by
    apply setIntegral_mono_on (integrable_const _) ((hi.mono_set hTS).const_mul _) hT
    intro w hx
    obtain ⟨ho, hh⟩ := midpoint_order hr hg (hb w hx)
    exact hz.separation hd h.radius.2 hv ho hr.le hh
  rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hl
  rw [div_mul_eq_mul_div, le_div_iff₀' hm]
  exact (mul_le_mul_of_nonneg_right hp (likelihood_pos d a v).le).trans
    (hl.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
      (ae_of_all _ fun _ => (likelihood_pos _ _ _).le) (Eventually.of_forall hTS)) hc.le))

/-- One inequality for a moving empirical target and any fixed reference. -/
theorem error_bound (hu : |u| ≤ 1) :
    designCost μ S (fun w => |f w - u|) f d a ≤
      |z - u| + 4 * r + 2 * μ.real S / m * Real.exp (-(curvature * r ^ 2 * strength d)) := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using h.finite.lt_top⟩
  let E := ∫ w in S, likelihood d a (f w) ∂μ
  let c := Real.exp (-(curvature * r ^ 2 * strength d))
  have ht : 0 < E := h.evidence d a
  have hc : 0 < c := Real.exp_pos _
  let B := 2 * (c / m * E)
  have hb : 0 ≤ B := by unfold B; positivity
  have hh : (∫ w in S, |f w - u| * likelihood d a (f w) ∂μ) ≤
      ∫ w in S, (|z - u| + 4 * r) * likelihood d a (f w) + B ∂μ := by
    apply integral_mono_ae (h.error_integrable d a hu)
      (((h.integrable d a).const_mul _).add (integrable_const B))
    filter_upwards [h.feasible] with w hv
    change |f w - u| * likelihood d a (f w) ≤
      (|z - u| + 4 * r) * likelihood d a (f w) + B
    rcases le_or_gt |f w - z| (4 * r) with he | he
    · exact le_trans (mul_le_mul_of_nonneg_right
        ((abs_sub_le (f w) z u).trans (show _ ≤ |z - u| + 4 * r by linarith only [he]))
        (likelihood_pos _ _ _).le)
        (le_add_of_nonneg_right hb)
    have hl := h.far_likelihood hd hz hr hm hw hv he
    have hg : |f w - u| ≤ 2 := (abs_sub _ _).trans (by linarith [h.radius.2])
    exact (mul_le_mul hg hl (likelihood_pos _ _ _).le zero_le_two).trans
      (le_add_of_nonneg_left (mul_nonneg (show 0 ≤ |z - u| + 4 * r by positivity)
        (likelihood_pos _ _ _).le))
  rw [integral_add ((h.integrable d a).const_mul _) (integrable_const B),
    integral_const_mul, setIntegral_const, smul_eq_mul] at hh
  rw [designCost, posteriorMean, div_le_iff₀ ht]
  refine hh.trans_eq ?_
  unfold B E c
  ring


end

variable {N : ℕ → ℕ} {D : (n : ℕ) → Fin (N n) → ℝ}

theorem tracks {A : (n : ℕ) → Fin (N n) → Bool} {U : ℕ → ℝ}
    (hd : ∀ n i, |D n i| ≤ 1) (hu : ∀ n, |U n| ≤ 1)
    (hB : Tendsto (fun n => strength (D n)) atTop atTop)
    (he : Tendsto (fun n => empiricalFit (D n) (A n) R - U n) atTop (𝓝 0)) :
    Tendsto (fun n => designCost μ S (fun w => |f w - U n|) f (D n) (A n))
      atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (div_nonneg (integral_nonneg fun _ =>
      mul_nonneg (abs_nonneg _) (likelihood_pos _ _ _).le) (h.evidence (D n) (A n)).le), ?_⟩
  intro e he'
  obtain ⟨b, hb, hw⟩ := h.windows (show 0 < e / 8 by positivity)
  have hc : 0 < curvature * (e / 8) ^ 2 := by have := curvature_pos; positivity
  have ht : Tendsto (fun n => Real.exp (-(curvature * (e / 8) ^ 2 * strength (D n))))
      atTop (𝓝 0) := by
    simp_rw [Real.exp_neg]
    exact (Real.tendsto_exp_atTop.comp (hB.const_mul_atTop hc)).inv_tendsto_atTop
  have hh := (he.abs.add_const (4 * (e / 8))).add (ht.const_mul (2 * μ.real S / b))
  rw [abs_zero, zero_add, mul_zero, add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (by linarith : 4 * (e / 8) < e))] with n hn
  exact (h.error_bound (hd n) (empiricalFit_spec (D n) (A n) h.radius.1)
    (by positivity) hb hw (hu n)).trans_lt hn

theorem tracks_fit
    (A : (n : ℕ) → Fin (N n) → Bool) (hd : ∀ n i, |D n i| ≤ 1)
    (hB : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => designCost μ S (fun w => |f w - empiricalFit (D n) (A n) R|)
      f (D n) (A n)) atTop (𝓝 0) :=
  h.tracks hd (fun n => (empiricalFit_spec _ _ h.radius.1).mem.trans h.radius.2) hB
    (by simp)

end SignalInterval
end Rati.SLT.DiscountProbe
