/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalRates

/-!
# Learning the signal and the unknown speed

The prior need only give polynomial local mass in observable coordinates.
On one event of true probability one, both posterior errors admit
eventual deterministic rate bounds. This includes the edge speeds 0
and 1 / 2 and the extreme signal values ±1.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Set BinaryEvidence
open scoped Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool}
  {μ : Measure W} [IsFiniteMeasure μ] {x b : ℝ} {f α : W → ℝ}

theorem signalLoss_integrable (hf : Measurable f) (hx : |x| ≤ 1)
    (hu : ∀ᵐ w ∂μ, |f w| ≤ 1) : Integrable (signalLoss f x) μ := by
  refine (integrable_const 4).mono' (by unfold signalLoss; fun_prop) ?_
  filter_upwards [hu] with w hw
  rw [Real.norm_eq_abs]
  exact signalLoss_le hx hw

private theorem combine {K G H r y : ℝ} (hK : 0 < K) (hu : |y| ≤ K * G + 4 * r)
    (hr : r ≤ G) (h : G ≤ 16 * H) : |y| ≤ 16 * (K + 4) * H := by
  linarith only [hu, hr, h, mul_le_mul_of_nonneg_left h hK.le]

variable (hs : IsProbeSample P (fun i : ℕ => decay b (i + 1)) x X)
  (ht : Thick μ f α x b) (hb : b ∈ Icc 0 (1 / 2)) (hx : |x| ≤ 1) (hx' : x ≠ 0)
  (hf : Measurable f) (ha : Measurable α) (hu : ∀ᵐ w ∂μ, |f w| ≤ 1 ∧ 0 ≤ α w)

include hs ht hb hx hx' hf ha hu

theorem posterior_rates :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |cost μ f α (signalLoss f x) n (history X n ω)| ≤ C * rewardScale b n ∧
      |cost μ f α (speedLoss α b) n (history X n ω)| ≤ C * speedScale b n := by
  obtain ⟨K, hK, he⟩ := ae_tail hs ht hb hx hx' hf ha hu
  have hv := sequence_measurable hf ha
  have hh : ∀ᶠ k in atTop, Valid b k ∧ 1 ≤ Real.log (info b k) ∧ K * lossScale b k ≤ 1 := by
    have h₁ := ((lossScale_zero hb).const_mul K).eventually
      (gt_mem_nhds (show K * 0 < 1 by simp))
    filter_upwards [eventually_valid hb,
      (Real.tendsto_log_atTop.comp (info_atTop hb)).eventually (eventually_ge_atTop 1), h₁]
      with k hk hl h₀ using ⟨hk, hl, h₀.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hh
  refine ⟨16 * (K + 4), by positivity, ?_⟩
  filter_upwards [he] with ω hw
  filter_upwards [hw, eventually_ge_atTop (2*N)] with n hn hl
  obtain ⟨k, hm, hr⟩ := hn
  obtain ⟨hk, h₁, hl'⟩ := hN k (by have := hm.2; omega)
  obtain ⟨h₂, h₃⟩ := hk.tail_small h₁
  obtain ⟨h₄, h₅⟩ := hk.block_rates hm
  have hS : MeasurableSet (outside f α x b K k) :=
    measurableSet_le measurable_const ((measurable_error hf ha x b k).pow_const 2)
  have hp := (le_abs_self _).trans hr.le
  have hm' := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 4)
  have hi := hk.loss_nonneg
  constructor
  · refine combine hK (le_trans ?_ (add_le_add_right hm' _)) (h₂.trans h₃) h₄
    refine report_of_tail (g := signalLoss f x) ht.measure_pos hv
      (by unfold signalLoss; fun_prop) hS (by unfold rewardScale; positivity)
      (hu.mono fun w h => signalLoss_le hx h.1) ?_ _
    exact hu.mono fun _ h h' => (hk.inside_rates hx hx' hl' h.1 h').1
  · refine combine hK (le_trans ?_ (add_le_add_right hm' _)) h₂ h₅
    refine report_of_tail (g := speedLoss α b) ht.measure_pos hv
      (by unfold speedLoss; fun_prop) hS (by unfold speedScale; positivity)
      (Eventually.of_forall (speedLoss_le α b)) ?_ _
    exact hu.mono fun _ h h' => (hk.inside_rates hx hx' hl' h.1 h').2

theorem posterior_consistent :
    ∀ᵐ ω ∂P, Tendsto (fun n => cost μ f α (signalLoss f x) n (history X n ω))
      atTop (𝓝 0) ∧ Tendsto (fun n => cost μ f α (speedLoss α b) n (history X n ω))
      atTop (𝓝 0) := by
  obtain ⟨C, _, he⟩ := posterior_rates hs ht hb hx hx' hf ha hu
  filter_upwards [he] with ω hw
  constructor
  · exact squeeze_zero_norm' (by simp only [Real.norm_eq_abs]; exact hw.mono fun _ h => h.1)
      (by simpa using (rewardScale_zero hb).const_mul C)
  · exact squeeze_zero_norm' (by simp only [Real.norm_eq_abs]; exact hw.mono fun _ h => h.2)
      (by simpa using (speedScale_zero hb).const_mul C)

theorem functional_limit {G : ℝ → ℝ} {d : ℝ}
    (hg : Measurable G) (hc : ContinuousAt G x) (hg' : ∀ᵐ w ∂μ, |G (f w)| ≤ d) :
    ∀ᵐ ω ∂P, Tendsto (fun n => cost μ f α (fun w => G (f w)) n (history X n ω))
      atTop (𝓝 (G x)) := by
  filter_upwards [posterior_consistent hs ht hb hx hx' hf ha hu] with ω hw
  have h₁ := signalLoss_integrable hf hx (hu.mono fun _ h => h.1)
  refine report_tendsto (A := fun n => history X n ω) (g := fun w => G (f w))
    (h := signalLoss f x) ht.measure_pos (sequence_measurable hf ha) (hg.comp hf)
    hg' h₁ (Eventually.of_forall fun _ => sq_nonneg _) ?_ hw.1
  intro ε hε
  obtain ⟨r, hr, hl⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨r ^ 2, by positivity, Eventually.of_forall fun w h => ?_⟩
  rw [← Real.dist_eq]
  refine (hl (x := f w) ?_).le
  rw [Real.dist_eq]
  change (f w - x) ^ 2 < r ^ 2 at h
  nlinarith only [hr, h, sq_abs (f w - x)]

end Rati.SLT.DiscountProbe.Ages.SpeedBand
