/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorMixture
import RatiSLT.ProbeExpectation
import RatiSLTExamples.HistoryScore
import RatiSLTExamples.HistoryBayes

/-!
# Posterior contraction at zero for a hidden speed

For any bounded signal with ordinary sublevel exponents for its
square, control posterior squared signal error on every fair record.
The bound depends on the signal prior and a single fluctuation.
It holds simultaneously for all speed priors on [0, 1/2].
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Rati.Learning MeasureTheory Set SingularLearningTheory Filter
open scoped ENNReal Topology

/-- We use the restriction to these speeds throughout. A positive mass
is needed to interpret this restriction as a prior after normalization. -/
def speeds := Icc (0 : ℝ) (1/2)

variable {n : ℕ} {α : ℝ}

/-- One hidden exponent per history. Integrate the joint likelihood. -/
def blend (ν : Measure ℝ) (a : Fin n → Bool) (v : ℝ) :=
  ∫ α in speeds, experiment n (v, α) a ∂ν

theorem blend_nonneg (ν : Measure ℝ) (a : Fin n → Bool) (v : ℝ) : 0 ≤ blend ν a v :=
  integral_nonneg fun _ => (experiment _ _).nonneg _

/-- One hidden exponent per history with no truncation of the prior. -/
def fullLikelihood (ν : Measure ℝ) (a : Fin n → Bool) (v : ℝ) :=
  ∫ α, experiment n (v, α) a ∂ν

theorem continuous_fullLikelihood (ν : Measure ℝ) [IsFiniteMeasure ν] (a : Fin n → Bool) :
    Continuous (fullLikelihood ν a) := by
  refine continuous_of_dominated (F := fun v α => experiment n (v, α) a)
    (bound := fun _ => 1) (fun v => ((continuous_experiment n a).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun v => Eventually.of_forall fun α => ?_) (integrable_const _)
    (Eventually.of_forall fun α => (continuous_experiment n a).comp
      (continuous_id.prodMk continuous_const))
  rw [Real.norm_eq_abs, abs_of_nonneg ((experiment _ _).nonneg _)]
  exact (experiment _ _).le_one _

theorem continuous_blend (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (a : Fin n → Bool) :
    Continuous (blend ν a) := by
  have : IsFiniteMeasure (ν.restrict speeds) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  exact continuous_fullLikelihood _ a

theorem fullLikelihood_eq {ν : Measure ℝ} (hs : ∀ᵐ α ∂ν, α ∈ speeds) (a : Fin n → Bool) :
    fullLikelihood ν a = blend ν a := by
  ext
  rw [blend, Measure.restrict_eq_self_of_ae_mem hs]
  rfl

def envelope (n : ℕ) (a : ℕ → Bool) :=
  4 / logSize n + (8 * (fluctuation a n / logSize n)) ^ 2

theorem envelope_nonneg (n : ℕ) (a : ℕ → Bool) : 0 ≤ envelope n a := by
  have hl : 0 ≤ logSize n := Real.log_nonneg (by simp)
  unfold envelope
  positivity

theorem normalized_score (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (ha : α ≤ 1 / 2) (a : ℕ → Bool) :
    let t := 2 + strength (cumulative (decay α) n)
    let s := score (cumulative (decay α) n) 0 (fun i => a i)
    (1 + t⁻¹ * s ^ 2) / t ≤ envelope n a := by
  intro t s
  have hp : 0 < logSize n := by linarith
  have ht : 0 < t := by unfold t; have := strength_nonneg (cumulative (decay α) n); linarith
  have he : (n : ℝ) ^ (1/2 - α) * (logSize n / 4) ≤ t :=
    (strength_lower hn hl ha).trans (le_add_of_nonneg_left (by norm_num))
  have h₁ : 1 / t ≤ 4 / logSize n := by
    have hb := (le_mul_of_one_le_left (by positivity : 0 ≤ logSize n / 4)
      (Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) (sub_nonneg.mpr ha))).trans he
    rw [div_le_div_iff₀ ht hp]
    linarith
  have h₂ : |s| / t ≤ 8 * (fluctuation a n / logSize n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ ht hp]
    have hm : 0 ≤ fluctuation a n := ProbDist.PartialSums.peak_nonneg _ _
    have hs : |s| ≤ _ := score_upper hn ha a
    linarith only [mul_le_mul_of_nonneg_right hs hp.le, mul_le_mul_of_nonneg_right he hm]
  have h₃ := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) ht.le) h₂ 2
  rw [div_pow, sq_abs] at h₃
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₃)
  field_simp

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W} {f g : W → ℝ}
  {l m : ℝ}

def mixedCost (μ : Measure W) (S : Set W) (g f : W → ℝ)
    (ν : Measure ℝ) (a : Fin n → Bool) :=
  posteriorMean μ S g (fun w => blend ν a (f w))

theorem mixed_nonneg (hg : ∀ w, 0 ≤ g w) (μ : Measure W) (S : Set W) (f : W → ℝ)
    (ν : Measure ℝ) (a : Fin n → Bool) : 0 ≤ mixedCost μ S g f ν a :=
  div_nonneg (integral_nonneg fun w => mul_nonneg (hg w) (blend_nonneg _ _ _))
    (integral_nonneg fun _ => blend_nonneg _ _ _)

theorem mixed_le_ae (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hg : Measurable g) (hb : ∀ w ∈ S, |g w| ≤ 1) (hf : Measurable f)
    (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (a : Fin n → Bool) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ α ∂ν.restrict speeds, designCost μ S g f (cumulative (decay α) n) a ≤ c) :
    mixedCost μ S g f ν a ≤ c := by
  have := isFiniteMeasure_restrict.mpr hμ
  have : IsFiniteMeasure (ν.restrict speeds) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  refine posteriorMean_integral_le (T := speeds) (ν := ν)
    (F := fun z : W × ℝ => experiment n (f z.1, z.2) a) hS hc
    ((continuous_experiment n a).measurable.comp ((hf.comp measurable_fst).prodMk measurable_snd))
    (fun _ => ⟨(experiment _ _).nonneg _, (experiment _ _).le_one _⟩) hg hb h

theorem mixed_le (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hg : Measurable g) (hb : ∀ w ∈ S, |g w| ≤ 1) (hf : Measurable f)
    (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (a : Fin n → Bool) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ α ∈ speeds, designCost μ S g f (cumulative (decay α) n) a ≤ c) :
    mixedCost μ S g f ν a ≤ c := by
  refine mixed_le_ae hS hμ hg hb hf ν a hc ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet speeds from measurableSet_Icc)] with α hα
  exact h α hα

theorem signal_upper_of_ae (h : HasLLCExponentsOn μ S (fun w => f w ^ 2) l m) (hS : MeasurableSet S)
    (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ A > (0 : ℝ), ∀ {n : ℕ} (a : Fin n → Bool), ∀ (ν : Measure ℝ) [IsLocallyFiniteMeasure ν],
      ∀ E : ℝ, 0 ≤ E → (∀ᵐ α ∂ν.restrict speeds,
        let d := cumulative (decay α) n
        let t := 2 + strength d
        (1 + t⁻¹ * score d 0 a ^ 2) / t ≤ E) →
      mixedCost μ S (fun w => f w ^ 2) f ν a ≤ A * E := by
  obtain ⟨A, hA, hc⟩ := signal_cost_bound (f := f) (u := 0) (by norm_num)
    (by simpa only [sub_zero] using h : HasLLCExponentsOn μ S (fun w => (f w - 0) ^ 2) l m)
    hS hμ hf hb
  simp only [sub_zero] at hc
  refine ⟨A, hA, fun {n} a ν _ E hE he => mixed_le_ae hS hμ (hf.pow_const _) ?_ hf ν a
    (mul_nonneg hA.le hE) ?_⟩
  · intro w hw
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hb w hw)
  filter_upwards [he, ae_restrict_mem (show MeasurableSet speeds from measurableSet_Icc)]
    with α ha hα
  let d := cumulative (decay α) n
  have ht : 0 < 2 + strength d := by have := strength_nonneg d; linarith
  have hk := hc d (cumulative_bounded hα.1 _) a
  refine le_trans ((le_div_iff₀ ht).mpr ((mul_comm _ _).le.trans hk)) ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ha hA.le

theorem signal_upper (h : HasLLCExponentsOn μ S (fun w => f w ^ 2) l m) (hS : MeasurableSet S)
    (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ A > (0 : ℝ), ∀ n, 1 ≤ n → 4 ≤ logSize n → ∀ (a : ℕ → Bool),
      ∀ (ν : Measure ℝ) [IsLocallyFiniteMeasure ν],
      mixedCost μ S (fun w => f w ^ 2) f ν (n := n) (fun i => a i) ≤ A * envelope n a := by
  obtain ⟨A, hA, he⟩ := signal_upper_of_ae h hS hμ hf hb
  refine ⟨A, hA, fun n hn hl a ν _ => he _ ν _ (envelope_nonneg n a) ?_⟩
  filter_upwards [ae_restrict_mem (show MeasurableSet speeds from measurableSet_Icc)] with α hα
  exact normalized_score hn hl hα.2 a

theorem envelope_mean (hl : 4 ≤ logSize n) :
    (fair n).expect (fun a => envelope n (extend a)) ≤ 516 / logSize n := by
  have hp : 0 < logSize n := by linarith
  have he (a : Fin n → Bool) : envelope n (extend a) =
      4 / logSize n + (64 / logSize n ^ 2) * fluctuation (extend a) n ^ 2 := by
    unfold envelope
    ring
  simp_rw [he]
  rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul]
  have hb : (harmonic n : ℝ) ≤ 2 * logSize n := (harmonic_upper n).trans (by linarith)
  have hm := (fluctuation_sq n).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 4))
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hm (by positivity :
    0 ≤ 64 / logSize n ^ 2))).trans_eq ?_
  field_simp
  ring

/-- Even speed weights chosen from the data satisfy this frequentist bound. -/
theorem signal_mean (h : HasLLCExponentsOn μ S (fun w => f w ^ 2) l m) (hS : MeasurableSet S)
    (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ C > (0 : ℝ), ∀ n, 1 ≤ n → 4 ≤ logSize n → ∀ ν : (Fin n → Bool) → Measure ℝ,
      (∀ a, IsLocallyFiniteMeasure (ν a)) →
      (fair n).expect (fun a => mixedCost μ S (fun w => f w ^ 2) f (ν a) a) ≤
        C / logSize n := by
  obtain ⟨A, hA, he⟩ := signal_upper h hS hμ hf hb
  refine ⟨A * 516, by positivity, fun n hn hl ν hν => ?_⟩
  have hi (a : Fin n → Bool) :
      mixedCost μ S (fun w => f w ^ 2) f (ν a) a ≤ A * envelope n (extend a) := by
    have := hν a
    simpa only [extend_fin] using he n hn hl (extend a) (ν a)
  refine ((fair n).expect_mono hi).trans ?_
  rw [ProbDist.expect_const_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (envelope_mean hl) hA.le

theorem signal_limit (h : HasLLCExponentsOn μ S (fun w => f w ^ 2) l m) (hS : MeasurableSet S)
    (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1)
    {a : ℕ → Bool} (ha : Tendsto (fun n => fluctuation a n / logSize n) atTop (𝓝 0))
    (ν : ℕ → Measure ℝ) (hν : ∀ n, IsLocallyFiniteMeasure (ν n)) :
    Tendsto (fun n => mixedCost μ S (fun w => f w ^ 2) f (ν n) (n := n) (fun i => a i))
      atTop (𝓝 0) := by
  obtain ⟨A, _, he⟩ := signal_upper h hS hμ hf hb
  have ht := (((tendsto_const_nhds (x := (4 : ℝ))).div_atTop logSize_atTop).add
    ((ha.const_mul 8).pow 2)).const_mul A
  norm_num at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => mixed_nonneg (fun _ => sq_nonneg _) _ _ _ _ _) ?_
  filter_upwards [eventually_ge_atTop 1, logSize_atTop.eventually (eventually_ge_atTop 4)]
    with n hn hl
  have := hν n
  exact he n hn hl a (ν n)

end Rati.SLT.DiscountProbe.Ages
