/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Decision
import SLT.VolumeScaling.Comparison

/-!
# Stochastic posterior costs

Compare empirical and population losses on one event for the whole parameter
region. Both the original and the cost-weighted integral obey Laplace bounds
on this event. No independence of the two integrals is needed.
-/

namespace Rati.SLT

open SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} {S : Set W} {μ : Measure W} {K g : W → ℝ} {l m l' m' : ℝ}

/-- Two-sided order in probability for a nonnegative statistic. For each
confidence level, fixed positive multiples bound the statistic for every
sufficiently large sample size with at least that confidence. Outer
probabilities allow exceptional sets defined by uncountable unions. -/
def HasRateInProbability (P : Measure Ω) (Y : ℕ → Ω → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n in atTop,
    P {ω | ¬ (a * r n ≤ Y n ω ∧ Y n ω ≤ b * r n)} ≤ ENNReal.ofReal ε

/-- The squared fluctuation of the *sum* scales at most as `n K` uniformly
on the region with high probability. `L` is the sample *average*. -/
def HasRelativeFluctuations (P : Measure Ω) (S : Set W) (K : W → ℝ)
    (L : ℕ → Ω → W → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D > (0 : ℝ), ∀ᶠ n in atTop,
    P {ω | ¬ ∀ w ∈ S, (n * L n ω w - n * K w) ^ 2 ≤ D * (n * K w)} ≤ ENNReal.ofReal ε

/-- A vanishing rate gives consistency against a fixed positive alternative. -/
theorem HasRateInProbability.below_threshold {Y : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (h : HasRateInProbability P Y r) (hr : Tendsto r atTop (nhds 0))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n in atTop, P {ω | c ≤ Y n ω} ≤ ENNReal.ofReal ε := by
  obtain ⟨a, _, b, _, hb⟩ := h ε hε
  have ht : Tendsto (fun n => b * r n) atTop (nhds 0) := by
    simpa using hr.const_mul b
  filter_upwards [hb, ht.eventually (gt_mem_nhds hc)] with n hn hlt
  refine le_trans (measure_mono ?_) hn
  intro ω hω h'
  exact (not_lt.mpr (le_trans (show c ≤ Y n ω from hω) h'.2)) hlt

private theorem integral_bounds (h : HasLLCExponentsOn μ S K l m)
    (hS : MeasurableSet S) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hf : μ S ≠ ⊤)
    {D : ℝ} (hD : 0 < D) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ L : W → ℝ, Measurable L →
      (∀ w ∈ S, (n * L w - n * K w) ^ 2 ≤ D * (n * K w)) →
      a * laplaceScale l m n ≤ laplaceIntegral μ S L n ∧
      laplaceIntegral μ S L n ≤ b * laplaceScale l m n := by
  have scale (t : ℝ) (ht : 0 < t) :
      laplaceIntegral μ S (fun w => t * K w) =Θ[atTop] laplaceScale l m := by
    have h' := h.mul_unit (u := fun _ => t) h₀ ht ht (fun _ _ => ⟨le_rfl, le_rfl⟩)
    exact h'.laplace_isTheta (by fun_prop)
      ((ae_restrict_mem hS).mono fun w hw => mul_nonneg ht.le (h₀ w hw)) hf
  obtain ⟨A, hA, hlow⟩ := (scale 2 (by norm_num)).2.exists_pos
  obtain ⟨B, hB, hupp⟩ := (scale (1/2) (by norm_num)).1.exists_pos
  refine ⟨Real.exp (-D) / A, by positivity, Real.exp D * B, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlow.bound,
    tendsto_natCast_atTop_atTop.eventually hupp.bound,
    eventually_gt_atTop (1 : ℕ)] with n hl hu hn
  intro L hL herr
  have hp := laplaceScale_pos (lam := l) (theta := m) (by exact_mod_cast hn : (1:ℝ) < n)
  have nonneg (f : W → ℝ) : 0 ≤ laplaceIntegral μ S f n :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  simp only [Real.norm_eq_abs, abs_of_nonneg hp.le, abs_of_nonneg (nonneg _)] at hl hu
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hf.lt_top⟩
  let F (f : W → ℝ) (w : W) := Real.exp (-(n * f w))
  have hi (t : ℝ) (ht : 0 < t) : IntegrableOn (F (fun w => t * K w)) S μ := by
    refine (integrable_const (μ := μ.restrict S) (1 : ℝ)).mono'
      (by unfold F; fun_prop) ?_
    filter_upwards [ae_restrict_mem hS] with w hw
    simp only [F, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by positivity) (mul_nonneg ht.le (h₀ w hw))
  have hs (w : W) (hw : w ∈ S) :
      Real.exp (-D) * F (fun u => 2 * K u) w ≤ F L w ∧
      F L w ≤ Real.exp D * F (fun u => 1/2 * K u) w := by
    have hsq := herr w hw
    have hnk := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (h₀ w hw)
    unfold F
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    constructor <;> nlinarith [sq_nonneg (n * L w - n * K w + D),
      sq_nonneg (n * L w - n * K w - D)]
  have hiL : IntegrableOn (F L) S μ := by
    refine ((hi (1/2) (by norm_num)).const_mul (Real.exp D)).mono'
      (by unfold F; fun_prop) ?_
    filter_upwards [ae_restrict_mem hS] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (hs w hw).2
  constructor
  · have he := setIntegral_mono_on ((hi 2 (by norm_num)).const_mul (Real.exp (-D)))
      hiL hS (fun w hw => (hs w hw).1)
    rw [integral_const_mul] at he
    refine le_trans ?_ he
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    exact (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans_eq (by
      unfold F laplaceIntegral; ring)
  · have he := setIntegral_mono_on hiL ((hi (1/2) (by norm_num)).const_mul (Real.exp D))
      hS (fun w hw => (hs w hw).2)
    rw [integral_const_mul] at he
    rw [mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)

/-- The decision rate survives random perturbations controlled relative
to the population loss. The same sample is used for both integrals. -/
theorem empiricalCost_rate {L : ℕ → Ω → W → ℝ}
    (h : HasLLCExponentsOn μ S K l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S K l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hf : μ S ≠ ⊤)
    (hf' : weightedPrior μ g S ≠ ⊤) (hL : ∀ n ω, Measurable (L n ω))
    (hrel : HasRelativeFluctuations P S K L) :
    HasRateInProbability P (fun n ω => gibbsCost μ S g (L n ω) n)
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) := by
  intro ε hε
  obtain ⟨D, hD, he⟩ := hrel ε hε
  obtain ⟨a, ha, b, hb, hden⟩ := integral_bounds h hS hK h₀ hf hD
  obtain ⟨u, hu, v, hv, hnum⟩ := integral_bounds h' hS hK h₀ hf' hD
  refine ⟨u / b, by positivity, v / a, by positivity, ?_⟩
  filter_upwards [he, hden, hnum, eventually_gt_atTop (1 : ℕ)] with n hn hd hn' hn1
  refine le_trans (measure_mono ?_) hn
  intro ω hbad
  by_contra hgood
  apply hbad
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn1
  have hs : (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m) =
      laplaceScale l' m' n / laplaceScale l m n := by
    unfold laplaceScale
    rw [mul_div_mul_comm, ← Real.rpow_sub (by linarith : (0:ℝ) < n),
      ← Real.rpow_sub (Real.log_pos hn₁)]
    ring_nf
  simp only [Set.mem_ofPred_eq, not_not] at hgood
  obtain ⟨hd₁, hd₂⟩ := hd _ (hL n ω) hgood
  obtain ⟨hn₁', hn₂'⟩ := hn' _ (hL n ω) hgood
  have hp := laplaceScale_pos (lam := l) (theta := m) hn₁
  have hq := laplaceScale_pos (lam := l') (theta := m') hn₁
  rw [gibbsCost_eq_ratio hS hg hg₀, hs, div_mul_div_comm, div_mul_div_comm]
  exact ⟨div_le_div₀ ((mul_pos hu hq).le.trans hn₁') hn₁' ((mul_pos ha hp).trans_le hd₁) hd₂,
    div_le_div₀ (mul_pos hv hq).le hn₂' (mul_pos ha hp) hd₁⟩

end Rati.SLT
