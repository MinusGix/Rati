/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingTail
import RatiSLT.SpikeRegular

/-! # Negligible mean cost beyond a large multiple of the moving loss cutoff -/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K g : W → ℝ} {F : ℕ → Ω → W → ℝ}
  {T R U J : ℕ → ℝ} {l m u v a b c B r d : ℝ}

namespace Window

variable (hw : Window l m T R U J)
include hw

theorem remote (h : Regular P S K T F) (hm : HasLLCExponentsOn μ S K l m)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r) :
    ∃ d > (0 : ℝ), ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ A ⊆ S, MeasurableSet A → (∀ w ∈ A, d / J n < K w) →
      (∫ w in A, density P (relative μ (R n)) S (F n) w ∂weightedPrior μ g) ≤
        E n * laplaceScale (l + r) m (J n) := by
  obtain ⟨c, hc, _, _, p, hp, M, hM, hex⟩ := h.basic
  obtain ⟨d, hd, ht⟩ := tail_envelope hc hp hr
  obtain ⟨_, _, L, hL, hu⟩ := uniform_laplace_bounds hm hS hμ hK h₀
  have h₁ := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hw.grows).mul_const L
  have h₂ := (hw.outer_rate hl one_lt_two).mul_const M
  have hE := (h₁.add h₂).const_mul B
  rw [zero_mul, zero_mul, add_zero, mul_zero] at hE
  refine ⟨d, hd, _, hE, ?_⟩
  filter_upwards [hex, hw.basic, hw.clock, hw.grows.eventually ht,
    hw.narrows.eventually (eventually_ge_atTop 2)] with n he hn htn hdn hj
  obtain ⟨D, e⟩ := he
  obtain ⟨hU, hJ, _, hR⟩ := hn
  have hu' := zero_lt_one.trans hU
  have hj' := zero_lt_one.trans hJ
  have hv := laplaceScale_pos (lam := l) (theta := m) hJ
  intro A ha hA hcut
  let H := B * (J n ^ (-r) * U n ^ (-(2 : ℝ)))
  have hH : 0 ≤ H := by unfold H; positivity
  refine (e.tail hS hμ hK h₀ hj' hA ha hR hg (measure_ne_top_of_subset ha hν) hH ?_).trans ?_
  · intro w hw
    obtain ⟨h₀', hw'⟩ := hb w (ha hw)
    refine ⟨h₀', fun z q hq hq' => ?_⟩
    rw [htn] at hq'
    have he' := hdn _ hj' _ (hcut w hw) z q hq hq'
    exact (mul_le_mul_of_nonneg_right hw' hq).trans (by
      unfold H
      rw [mul_assoc, mul_assoc B (J n ^ (-r) * _)]
      exact mul_le_mul_of_nonneg_left he' hB)
  · refine (mul_le_mul_of_nonneg_left (add_le_add_left (hu _ hj).2 _) hH).trans_eq ?_
    simp only [H, Function.comp_apply, window_factor hj' l m r]
    field_simp

theorem small (h : Regular P S K T F) (hm : HasLLCExponentsOn μ S K l m)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hb : b < 1) :
    Tendsto (fun n => U n ^ b * ∫ ω,
      cost (relative μ (R n)) (relative μ (R n)) S (F n ω) ∂P) atTop (𝓝 0) := by
  have hv : weightedPrior μ (fun _ => 1) = μ := by simp [weightedPrior]
  obtain ⟨d, _, E, hE, he⟩ := hw.remote h hm hl hS hμ hK h₀
    (g := fun _ => 1) measurable_const (by rwa [hv]) zero_le_one
    (fun _ _ => ⟨zero_le_one, by simp⟩) le_rfl
  simp only [hv, add_zero] at he
  obtain ⟨L, hL, hu⟩ := window_bound hm hS hμ hK h₀ d
  obtain ⟨_, _, _, _, _, _, _, _, hex⟩ := h.basic
  have hh := (hw.inner_rate hl hb).mul (hE.const_add L)
  rw [zero_mul] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hw.basic, hex] with n hn hn'
    obtain ⟨_, e⟩ := hn'
    have hp := zero_lt_one.trans hn.1
    exact mul_nonneg (by positivity) (integral_nonneg fun ω =>
      (cost_self_mem hS (e.nonneg ω)).1)
  filter_upwards [hw.basic, he, hex, hw.narrows.eventually (eventually_ge_atTop 2)]
    with n hn hn' hfn hj
  obtain ⟨_, e⟩ := hfn
  have hp := zero_lt_one.trans hn.1
  have hr := hn.2.2.2
  let A := {w | K w ≤ d / J n}
  have hA : MeasurableSet A := measurableSet_le hK measurable_const
  have hi := e.integrable_density hS (relative_finite (R n) hμ) hμ
  have ht := hn' (S \ A) sdiff_subset (hS.diff hA) fun _ hw => lt_of_not_ge hw.2
  have hh' : (∫ w in S ∩ A, density P (relative μ (R n)) S (F n) w ∂μ) ≤
      L * laplaceScale l m (J n) := by
    refine (setIntegral_mono_on (hi.mono_set inter_subset_left)
      (integrableOn_const (measure_ne_top_of_subset inter_subset_left hμ))
      (hS.inter hA) (fun _ hw => (e.density_mem hS (relative_finite (R n) hμ) hw.1).2)).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact hu _ hj
  rw [e.moving_share hS hμ hr, ← integral_inter_add_sdiff hA hi]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add hh' ht)
    hr.le) (by positivity)).trans_eq ?_
  ring

end Window
end Rati.SLT.Spike
