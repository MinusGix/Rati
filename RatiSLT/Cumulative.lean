/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.IndependentSeries
import RatiSLT.WeakDesign

/-!
# Cumulative experiments with finite total information

A square-summable sequence of probes leaves a limiting posterior
equivalent to the prior. It remembers the observed score, including the
early data. All assertions for bounded costs hold on one common event.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool}
  {d : ℕ → ℝ} {u v : ℝ}

def cumulativeScore (d : ℕ → ℝ) (u : ℝ) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  score (cumulative d n) u (fun i => X i ω)

omit [MeasurableSpace Ω] in
theorem cumulativeScore_eq (d : ℕ → ℝ) (u : ℝ) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    cumulativeScore d u X n ω =
      ∑ i ∈ range n, scoreTerm (d (i + 1)) u (X i ω) :=
  Fin.sum_univ_eq_sum_range (fun i => scoreTerm (d (i + 1)) u (X i ω)) n

theorem IsProbeSample.ae_score_limit (hx : IsProbeSample P (fun i => d (i + 1)) u X)
    (hs : Summable (fun i => d i ^ 2)) :
    ∀ᵐ ω ∂P, ∃ z : ℝ, Tendsto (fun n => cumulativeScore d u X n ω) atTop (𝓝 z) := by
  let f (i : ℕ) := scoreTerm (d (i + 1)) u
  let Y (i : ℕ) (ω : Ω) := f i (X i ω)
  have hm (i : ℕ) : StronglyMeasurable (Y i) :=
    ((measurable_of_finite (f i)).comp (hx.law i).measurable).stronglyMeasurable
  have hi : iIndepFun Y P := hx.indep.comp f fun _ => measurable_of_finite _
  have h₂ (i : ℕ) : MemLp (Y i) 2 P :=
    (show MemLp (f i) 2 _ from MemLp.of_discrete).comp_measurePreserving (hx.law i)
  have hv : Summable (fun i => variance (Y i) P) := by
    refine ((summable_nat_add_iff 1).mpr hs).of_nonneg_of_le
      (fun _ => variance_nonneg _ _) fun i => ?_
    exact (hx.term_variance i).le.trans
      (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _)))
  simp_rw [cumulativeScore_eq]
  exact ae_tendsto_sum_of_summable_variance hm hi h₂ (hx.term_mean) hv

/-- The weight sequence may differ from the actual probe schedule.
Only the observations, not their weights, use the true predictors. -/
theorem IsProbeSample.ae_projection_div_strength {w v : ℕ → ℝ}
    (hx : IsProbeSample P v u X)
    (hB : Tendsto (fun n => strength (cumulative w n)) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      (∑ i ∈ range n, w (i + 1) * (sign (X i ω) - Real.tanh (v i * u))) /
        strength (cumulative w n)) atTop (𝓝 0) := by
  let f (i : ℕ) := fun a => w (i + 1) * (sign a - Real.tanh (v i * u))
  let Y (i : ℕ) (ω : Ω) := f i (X i ω)
  let b (n : ℕ) := 1 + strength (cumulative w n)
  have hp (n : ℕ) : 0 < b n := add_pos_of_pos_of_nonneg zero_lt_one (strength_nonneg _)
  have hstep (i : ℕ) : b (i + 1) - b i = w (i + 1) ^ 2 := by
    simp only [b, strength_cumulative, sum_range_succ]
    ring
  have hm : Monotone b := monotone_nat_of_le_succ fun i =>
    sub_nonneg.mp ((hstep i).symm ▸ sq_nonneg _)
  have ht : Tendsto b atTop atTop := tendsto_atTop_add_const_left _ _ hB
  have hX (i : ℕ) : StronglyMeasurable (Y i) :=
    ((measurable_of_finite (f i)).comp (hx.law i).measurable).stronglyMeasurable
  have hi : iIndepFun Y P := hx.indep.comp f fun _ => measurable_of_finite _
  have h₂ (i : ℕ) : MemLp (Y i) 2 P :=
    (show MemLp (f i) 2 _ from MemLp.of_discrete).comp_measurePreserving (hx.law i)
  have hv (i : ℕ) : variance (Y i) P ≤ b (i + 1) - b i := by
    rw [hstep]
    exact (hx.weighted_variance i (w (i + 1))).le.trans
      (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _)))
  filter_upwards [ae_normalized_sum_tendsto_zero hp hm ht hX hi h₂
    (fun i => hx.weighted_mean i (w (i + 1))) hv] with ω hω
  have hlim := hω.mul (hB.inv_tendsto_atTop.add_const 1)
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hB.eventually (eventually_gt_atTop 0)] with n hn
  change (∑ i ∈ range n, Y i ω) / (1 + strength (cumulative w n)) *
    ((strength (cumulative w n))⁻¹ + 1) = (∑ i ∈ range n, Y i ω) / strength (cumulative w n)
  field_simp

/-- The score is negligible compared with accumulated information on
almost every history if strength tends to infinity. -/
theorem IsProbeSample.ae_score_div_strength (hx : IsProbeSample P (fun i => d (i + 1)) u X)
    (hB : Tendsto (fun n => strength (cumulative d n)) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n => cumulativeScore d u X n ω / strength (cumulative d n))
      atTop (𝓝 0) := by
  simp_rw [cumulativeScore_eq]
  exact hx.ae_projection_div_strength hB

def totalStrength (d : ℕ → ℝ) := ∑' i, d (i + 1) ^ 2

def totalDivergence (d : ℕ → ℝ) (u v : ℝ) :=
  ∑' i, klDiv (choice (d (i + 1) * u)) (choice (d (i + 1) * v))

theorem tendsto_totalStrength (hs : Summable (fun i => d i ^ 2)) :
    Tendsto (fun n => strength (cumulative d n)) atTop (𝓝 (totalStrength d)) := by
  simp_rw [strength_cumulative]
  exact ((summable_nat_add_iff 1).mpr hs).tendsto_sum_tsum_nat

private theorem term_kl_bounds (hu : |u| ≤ 1) (hv : |v| ≤ 1) (t : ℝ) :
    0 ≤ klDiv (choice (t * u)) (choice (t * v)) ∧
    klDiv (choice (t * u)) (choice (t * v)) ≤ 2 * t ^ 2 := by
  obtain ⟨z, _, he⟩ := kl_choice_taylor (t * u) (t * v)
  have hz : |v - u| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hz' : (v - u) ^ 2 ≤ 4 := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hc := inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh z) (n := 2))
  rw [he, ← mul_sub, mul_pow]
  refine ⟨by positivity, ?_⟩
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_left
    (by positivity : 0 ≤ t ^ 2 * (v - u) ^ 2) hc) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hz' (sq_nonneg t)]

theorem totalDivergence_bounds (hs : Summable (fun i => d i ^ 2))
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (n : ℕ) :
    0 ≤ totalDivergence d u v ∧ totalDivergence d u v ≤ 2 * totalStrength d ∧
    |totalDivergence d u v - divergence (cumulative d n) u v| ≤
      2 * (totalStrength d - strength (cumulative d n)) := by
  let K (i : ℕ) := klDiv (choice (d (i + 1) * u)) (choice (d (i + 1) * v))
  let B (i : ℕ) := d (i + 1) ^ 2
  have hB : Summable B := (summable_nat_add_iff 1).mpr hs
  have h₀ (i : ℕ) : 0 ≤ K i := (term_kl_bounds hu hv _).1
  have h₁ (i : ℕ) : K i ≤ 2 * B i := (term_kl_bounds hu hv _).2
  have hK := (hB.mul_left 2).of_nonneg_of_le h₀ h₁
  refine ⟨tsum_nonneg h₀, (hK.tsum_le_tsum h₁ (hB.mul_left 2)).trans_eq tsum_mul_left, ?_⟩
  rw [strength_cumulative, show divergence (cumulative d n) u v =
    ∑ i ∈ range n, K i from Fin.sum_univ_eq_sum_range K n]
  change |(∑' i, K i) - ∑ i ∈ range n, K i| ≤ 2 * ((∑' i, B i) - ∑ i ∈ range n, B i)
  rw [← hK.sum_add_tsum_nat_add n, ← hB.sum_add_tsum_nat_add n, add_sub_cancel_left,
    add_sub_cancel_left, abs_of_nonneg (tsum_nonneg (fun i => h₀ (i + n))), ← tsum_mul_left]
  exact ((summable_nat_add_iff n).mpr hK).tsum_le_tsum (fun i => h₁ (i + n))
    (((summable_nat_add_iff n).mpr hB).mul_left 2)

variable {μ : Measure W} {S : Set W} {f g : W → ℝ}

/-- The limiting posterior for a retained history with limiting score z. -/
def historyCost (μ : Measure W) (S : Set W) (g f : W → ℝ)
    (d : ℕ → ℝ) (u z : ℝ) :=
  posteriorMean μ S g (fun w => Real.exp (z * (f w - u) - totalDivergence d u (f w)))

theorem measurable_totalDivergence (hf : Measurable f) (d : ℕ → ℝ) (u : ℝ) :
    Measurable fun w => totalDivergence d u (f w) := by
  unfold totalDivergence
  apply Measurable.tsum
  intro i
  simp_rw [kl_choice_eq]
  fun_prop

private theorem history_exponent_bound (hs : Summable (fun i => d i ^ 2))
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (z : ℝ) :
    |z * (v - u) - totalDivergence d u v| ≤ 2 * |z| + 2 * totalStrength d := by
  obtain ⟨h₀, h₁, _⟩ := totalDivergence_bounds hs hu hv 0
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h₀, mul_comm 2]
  exact add_le_add (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (by linarith)) (abs_nonneg _)) h₁

/-- The limiting posterior and prior control each other by a common finite
factor. Applying the bounds to indicators gives mutual absolute continuity. -/
theorem historyCost_prior_comparison (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hu : |u| ≤ 1)
    (hs : Summable (fun i => d i ^ 2)) (z : ℝ) :
    let C := Real.exp (2 * (2 * |z| + 2 * totalStrength d))
    let m := posteriorMean μ S g (fun _ => 1)
    historyCost μ S g f d u z ≤ C * m ∧ m ≤ C * historyCost μ S g f d u z := by
  let L (w : W) := z * (f w - u) - totalDivergence d u (f w)
  let R := 2 * |z| + 2 * totalStrength d
  have he (w : W) (hw : w ∈ S) : |L w| ≤ R := history_exponent_bound hs hu (hb w hw) z
  have hi := integrableOn_exp_of_le hS hμ (L := L)
    ((measurable_const.mul (hf.sub_const _)).sub (measurable_totalDivergence hf d u))
    (M := R) (fun w hw => (le_abs_self _).trans (he w hw))
  have hj := integrableOn_exp_of_le hS hμ (L := fun _ => 0) measurable_const
    (M := 0) (fun _ _ => le_rfl)
  have h₁ := posteriorMean_exp_le hS hp hg hg' hi hj (δ := R)
    (fun w hw => by simpa using he w hw)
  have h₂ := posteriorMean_exp_le hS hp hg hg' hj hi (δ := R)
    (fun w hw => by simpa using he w hw)
  simp only [Real.exp_zero] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem cumulative_error (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hu : |u| ≤ 1)
    (hs : Summable (fun i => d i ^ 2)) (z : ℝ) (n : ℕ) (x : Fin n → Bool) :
    |designCost μ S g f (cumulative d n) x - historyCost μ S g f d u z| ≤
    Real.exp (2 * (2 * |score (cumulative d n) u x - z| +
      2 * (totalStrength d - strength (cumulative d n)))) - 1 := by
  have htail : 0 ≤ totalStrength d - strength (cumulative d n) := by
    rw [strength_cumulative]
    exact sub_nonneg.mpr (((summable_nat_add_iff 1).mpr hs).sum_le_tsum _
      (fun _ _ => sq_nonneg _))
  rw [designCost_eq_exp _ _ _ _ _ _ u, historyCost]
  refine posteriorMean_exp_stability hS hμ hp hg hg'
    ((measurable_const.mul (hf.sub_const _)).sub (measurable_divergence hf _ u))
    ((measurable_const.mul (hf.sub_const _)).sub (measurable_totalDivergence hf d u))
    (fun w hw => (le_abs_self _).trans (history_exponent_bound hs hu (hb w hw) z))
    (by positivity) ?_
  intro w hw
  rw [sub_sub_sub_comm, ← sub_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hb w hw])) (abs_nonneg _)
  · rw [abs_sub_comm]
    exact (totalDivergence_bounds hs hu (hb w hw) n).2.2

/-- On a common event of probability one the posterior converges
uniformly over measurable costs in [0,1], for every bounded signal. -/
theorem IsProbeSample.ae_history_limit (hx : IsProbeSample P (fun i => d (i + 1)) u X)
    (hu : |u| ≤ 1) (hs : Summable (fun i => d i ^ 2))
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S) :
    ∀ᵐ ω ∂P, ∃ z : ℝ, Tendsto (fun n => cumulativeScore d u X n ω) atTop (𝓝 z) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ f g : W → ℝ, Measurable f →
        (∀ w ∈ S, |f w| ≤ 1) → Measurable g → (∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1) →
        |designCost μ S g f (cumulative d n) (fun i => X i ω) - historyCost μ S g f d u z| < ε := by
  filter_upwards [hx.ae_score_limit hs] with ω hω
  obtain ⟨z, hz⟩ := hω
  refine ⟨z, hz, fun ε hε => ?_⟩
  have htail := tendsto_const_nhds (x := totalStrength d) |>.sub (tendsto_totalStrength hs)
  have ht := ((((hz.sub_const z).abs.const_mul 2).add (htail.const_mul 2)).const_mul 2).rexp
    |>.sub_const 1
  norm_num at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  exact fun f g hf hb hg hg' => lt_of_le_of_lt
    (cumulative_error hS hμ hp hg hg' hf hb hu hs z n (fun i => X i ω)) hn

end Rati.SLT.DiscountProbe
