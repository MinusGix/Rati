/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeSpike
import RatiSLT.SpikeRates

/-! # Arithmetic cost at every probe design with a true atom

The bounds include zero information and remain uniform when the
experiment changes with the horizon. The prior and cost stay fixed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ} {u v : ℝ}
  {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {g f : W → ℝ} {w₀ : W} {l m a b B : ℝ}

private theorem scale_bounds_below {T : ℝ} (hT : 2 ≤ T) (a b : ℝ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t ∈ Set.Icc 2 T,
      c ≤ laplaceScale a b t ∧ laplaceScale a b t ≤ C := by
  have ht (t : ℝ) (h : t ∈ Set.Icc 2 T) : 1 < t := lt_of_lt_of_le (by norm_num) h.1
  have he : ContinuousOn (laplaceScale a b) (Set.Icc 2 T) :=
    (continuousOn_id.rpow_const (fun t h => Or.inl (zero_lt_one.trans (ht t h)).ne')).mul
      ((continuousOn_id.log fun t h => (zero_lt_one.trans (ht t h)).ne').rpow_const
        fun t h => Or.inl (Real.log_pos (ht t h)).ne')
  obtain ⟨x, hx, hl⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT) he
  obtain ⟨y, hy, hu⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) he
  exact ⟨_, laplaceScale_pos (ht x hx), _, laplaceScale_pos (ht y hy),
    fun _ ht => ⟨hl ht, hu ht⟩⟩

variable [MeasurableSingletonClass W]

private theorem spike_large (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S (fun w => (f w - u) ^ 2) a b)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hw : w₀ ∈ S) (hfw : f w₀ = u)
    (hg : Measurable g) (hc : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B) (hz : g w₀ = 0) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ T ≥ (2 : ℝ),
      ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ), (∀ i, |d i| ≤ 1) →
      let t := 2 + strength d
      let y := meanCost (Measure.dirac w₀ + μ) S g f d u
      T ≤ t → c * laplaceScale a (b + a) t ≤ y ∧ y ≤ C * laplaceScale a (b + a) t := by
  obtain ⟨c, hc', C, hC, h⟩ := Spike.posterior_bounds h h' hl hS hμ (by fun_prop)
    (fun _ _ => sq_nonneg _) hw hg hc hz (half_pos curvature_pos) zero_lt_two
    (half_pos curvature_pos) (by positivity : 0 ≤ Real.exp (4 * curvature ^ 2) * Real.sqrt 2)
  obtain ⟨T, he⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (2 : ℝ)))
  have hT := (he T le_rfl).2
  refine ⟨c, hc', C, hC, T, hT, ?_⟩
  intro I _ _ d hd
  dsimp only
  intro ht
  have hr (x : I → Bool) : probeRatio d u f x w₀ = 1 := by
    rw [probeRatio, hfw, div_self (likelihood_pos _ _ _).ne']
  have hE := (he _ ht).1 _ _ _ (spike_experiment hd hu hf hb) (ae_of_all _ hr)
  simp only [probeRatio_cost, ProbDist.integral_toPMF] at hE
  exact hE

theorem meanCost_spike (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S (fun w => (f w - u) ^ 2) a b)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hw : w₀ ∈ S) (hfw : f w₀ = u)
    (hg : Measurable g) (hc : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B) (hz : g w₀ = 0) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ), (∀ i, |d i| ≤ 1) →
      let t := 2 + strength d
      let y := meanCost (Measure.dirac w₀ + μ) S g f d u
      c * laplaceScale a (b + a) t ≤ y ∧ y ≤ C * laplaceScale a (b + a) t := by
  obtain ⟨c, hc', C, hC, T, hT, he⟩ := spike_large hu h h' hl hS hμ hf hb hw hfw hg hc hz
  have hν := weightedPrior_finite hS hμ fun w hw => (hc w hw).2
  rw [← Spike.weighted_add μ hg hz] at h' hν
  obtain ⟨r, hr, h₁⟩ := meanCost_lower hu
    (Spike.exponents_add (K := fun w => (f w - u) ^ 2) hw (by simp [hfw]) hμ)
    h' hS hg (fun w hw => (hc w hw).1) hf hb (Spike.finite_add _ hμ) hν
  obtain ⟨s, hs, _, _, h₂⟩ := scale_bounds_below hT a b
  obtain ⟨x, hx, y, hy, h₃⟩ := scale_bounds_below hT a (b + a)
  refine ⟨min c (r * s / y), lt_min hc' (by positivity), max C (B / x),
    hC.trans_le (le_max_left _ _), ?_⟩
  intro I _ _ d hd
  let t := 2 + strength d
  have ht : 2 ≤ t := le_add_of_nonneg_right (strength_nonneg _)
  have ht' : 1 < t := by linarith
  have hp : 0 < laplaceScale a (b + a) t := laplaceScale_pos ht'
  rcases le_total T t with htT | htT
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans (he _ hd htT).1,
      (he _ hd htT).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)⟩
  have hm : t ∈ Set.Icc 2 T := ⟨ht, htT⟩
  have hB : 0 ≤ B := (hc w₀ hw).1.trans (hc w₀ hw).2
  constructor
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (h₃ t hm).2 (by positivity : 0 ≤ r * s / y)).trans ?_
    rw [div_mul_cancel₀ _ hy.ne']
    have h₀ := h₁ d hd
    rw [zero_sub] at h₀
    exact (mul_le_mul_of_nonneg_left (h₂ t hm).1 hr.le).trans h₀
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₃ t hm).1 (by positivity : 0 ≤ B / x))
    rw [div_mul_cancel₀ _ hx.ne']
    unfold meanCost
    refine le_trans ((probeChannel d u).expect_mono (g := fun _ => B) fun x => ?_) ?_
    · exact (posteriorMean_bounded hS hB (fun w _ => (likelihood_pos d x (f w)).le) hc).2
    · simp

theorem probe_spike_rates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
    (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S (fun w => (f w - u) ^ 2) a b)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hw : w₀ ∈ S) (hfw : f w₀ = u)
    (hg : Measurable g) (hc : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B) (hz : g w₀ = 0)
    (hd : ∀ n i, |D n i| ≤ 1) (hY : ∀ n, IsProbeSample P (D n) u (Y n)) :
    Spike.Rates P
      (fun n ω => designCost (Measure.dirac w₀ + μ) S g f (D n) (fun i => Y n i ω))
      (fun n => 2 + strength (D n)) a b := by
  have ht : ∀ᶠ n in atTop, 1 < 2 + strength (D n) :=
    Eventually.of_forall fun n => by have := strength_nonneg (D n); linarith
  refine ⟨ht, ?_, ?_, ?_⟩
  · filter_upwards with n
    exact integral_nonneg fun ω =>
      (posteriorMean_bounded hS ((hc _ hw).1.trans (hc _ hw).2)
        (fun w _ => (likelihood_pos (D n) (fun i => Y n i ω) (f w)).le) hc).1
  · have hν := weightedPrior_finite hS hμ fun w hw => (hc w hw).2
    rw [← Spike.weighted_add μ hg hz] at h' hν
    simpa only [zero_sub, laplaceScale] using designCost_rate hu
      (Spike.exponents_add (K := fun w => (f w - u) ^ 2) hw (by simp [hfw]) hμ) h'
      hS hg (fun w hw => (hc w hw).1) hf hb (Spike.finite_add _ hμ) hν hd hY
  · obtain ⟨c, hc', C, _, he⟩ := meanCost_spike hu h h' hl hS hμ hf hb hw hfw hg hc hz
    refine Spike.order_of_bounds (b := C) hc' (ht.mono fun _ hn => laplaceScale_pos hn) ?_
    filter_upwards with n
    rw [(hY n).integral_joint (designCost _ _ _ _ _)]
    exact he (D n) (hd n)

end Rati.SLT.DiscountProbe
