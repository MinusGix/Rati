/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.IID
import RatiSLT.SubgaussianSquare
import RatiSLT.ExponentialMoment

/-! # Simultaneous control by a finite vector of scores

The feature coordinates may be arbitrarily dependent on each other. Only
independence across observations is used. The same nonnegative random
variable controls every parameter, with an exceptional set independent
of sample size.
-/

noncomputable section
namespace Rati.SLT
open SingularLearningTheory ProbabilityTheory MeasureTheory Filter Rati.Learning
open scoped NNReal ENNReal

variable {Ω X W ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype ι]
  {P : Measure Ω} {q : Measure X} {Xs : ℕ → Ω → X}
  {C : ℝ} {b : ℝ≥0} {z : ι → X → ℝ}

/-- A simultaneous relative bound on fluctuations about K, with an
exponentially integrable random multiplier. -/
def HasExpFluctuations (P : Measure Ω) (S : Set W) (K : W → ℝ)
    (L : ℕ → Ω → W → ℝ) (p : ℝ) : Prop :=
  ∃ D : ℕ → Ω → ℝ, BoundedExpMoment P D p ∧
    ∀ᶠ n in atTop, ∀ᵐ ω ∂P, 0 ≤ D n ω ∧
      ∀ w ∈ S, (n * L n ω w - n * K w) ^ 2 ≤ D n ω * (n * K w)

def featureScore (z : X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, z (Xs j ω)

def featureBudget (C : ℝ) (z : ι → X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) : ℝ :=
  C * (∑ i, featureScore (z i) Xs n ω ^ 2) / n

theorem feature_control (hiid : IsIIDSample q Xs P)
    {S : Set W} {K : W → ℝ} {f : X → W → ℝ} (hC : 0 < C)
    {a : W → ι → ℝ} (ha : ∀ w ∈ S, ∑ i, a w i ^ 2 ≤ C * K w)
    (hrep : ∀ᵐ x ∂q, ∀ w ∈ S, f x w - K w = ∑ i, z i x * a w i) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n → 0 ≤ featureBudget C z Xs n ω ∧
      ∀ w ∈ S, (n * ((∑ j ∈ Finset.range n, f (Xs j ω) w) / n) - n * K w) ^ 2 ≤
        featureBudget C z Xs n ω * (n * K w) := by
  have he : ∀ᵐ ω ∂P, ∀ j, ∀ w ∈ S, f (Xs j ω) w - K w = ∑ i, z i (Xs j ω) * a w i :=
    ae_all_iff.mpr fun j => (hiid.measurePreserving j).quasiMeasurePreserving.ae hrep
  filter_upwards [he] with ω hω
  intro n hn
  have hn' : 0 < (n : ℝ) := by positivity
  unfold featureBudget
  refine ⟨by positivity, fun w hw => ?_⟩
  have hsum : (n : ℝ) * ((∑ j ∈ Finset.range n, f (Xs j ω) w) / n) - n * K w =
      ∑ i, featureScore (z i) Xs n ω * a w i := by
    rw [mul_div_cancel₀ _ hn'.ne']
    simp_rw [featureScore, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [← fun j => hω j w hw, Finset.sum_sub_distrib]
    simp
  rw [hsum]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (ha w hw) (by positivity)).trans_eq ?_
  field_simp

theorem featureScore_measurable (hiid : IsIIDSample q Xs P) {f : X → ℝ}
    (hf : Measurable f) (n : ℕ) : Measurable (featureScore f Xs n) :=
  Finset.measurable_fun_sum _ fun i _ => hf.comp (hiid.measurePreserving i).measurable

theorem featureScore_subgaussian (hiid : IsIIDSample q Xs P) {f : X → ℝ}
    (hf : Measurable f) (hs : HasSubgaussianMGF f b q) (n : ℕ) :
    HasSubgaussianMGF (featureScore f Xs n) (n • b) P := by
  have h (i : ℕ) : HasSubgaussianMGF (f ∘ Xs i) b P :=
    HasSubgaussianMGF.of_map (hiid.measurePreserving i).measurable.aemeasurable
      (by rwa [(hiid.measurePreserving i).map_eq])
  have he := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.range n) (c := fun _ => b)
    (hiid.indep.comp (fun _ => f) (fun _ => hf)) (fun i _ => h i)
  rw [Finset.sum_const, Finset.card_range] at he
  exact he

/-- A uniform positive radius. The extra unit allows even the empty feature family. -/
def featureRadius (ι : Type*) [Fintype ι] (C : ℝ) (b : ℝ≥0) : ℝ :=
  1 / (4 * C * (Fintype.card ι + 1 : ℝ) * b)

private theorem score_max (hC : 0 < C) (hb : 0 < b) (s : ι → ℝ) {n : ℝ} (hn : 0 < n) :
    Real.exp (featureRadius ι C b * (C * (∑ i, s i ^ 2) / n)) ≤
      1 + ∑ i, Real.exp (s i ^ 2 / (4 * (n * b))) := by
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i, hi, hm⟩ := Finset.exists_max_image _ (fun j => s j ^ 2) h
    have hu := Finset.sum_le_card_nsmul _ _ _ hm
    rw [Finset.card_univ, nsmul_eq_mul] at hu
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
      Real.exp (s j ^ 2 / (4 * (n * b)))) (fun _ _ => (Real.exp_pos _).le) hi)
    rw [Real.exp_le_exp, featureRadius]
    have hb' := NNReal.coe_pos.mpr hb
    field_simp
    nlinarith [sq_nonneg (s i)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

variable [IsProbabilityMeasure P]

theorem featureBudget_moment (hiid : IsIIDSample q Xs P) (hC : 0 < C) (hb : 0 < b)
    (hz : ∀ i, Measurable (z i)) (hs : ∀ i, HasSubgaussianMGF (z i) b q) :
    BoundedExpMoment P (featureBudget C z Xs) (featureRadius ι C b) := by
  have hb' := NNReal.coe_pos.mpr hb
  refine ⟨by unfold featureRadius; positivity,
    1 + Fintype.card ι * Real.sqrt 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let F (i : ι) (ω : Ω) := Real.exp (featureScore (z i) Xs n ω ^ 2 / (4 * (n * (b : ℝ))))
  have hm (i : ι) := featureScore_measurable hiid (hz i) n
  have he (i : ι) : Integrable (F i) P ∧ (∫ ω, F i ω ∂P) ≤ Real.sqrt 2 := by
    have hn' : 0 < n • b := by rw [nsmul_eq_mul]; positivity
    simpa only [F, NNReal.coe_nsmul, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast] using
      subgaussian_exp_square hn' (hm i)
        (featureScore_subgaussian hiid (hz i) (hs i) n)
  have hi := integrable_finsetSum Finset.univ fun i _ => (he i).1
  have hj := (integrable_const (1 : ℝ)).add hi
  have hle (ω : Ω) : Real.exp (featureRadius ι C b * featureBudget C z Xs n ω) ≤
      1 + ∑ i, F i ω := score_max hC hb (fun i => featureScore (z i) Xs n ω) (by positivity)
  have hf : Integrable (fun ω => Real.exp (featureRadius ι C b * featureBudget C z Xs n ω)) P := by
    refine hj.mono' (Measurable.aestronglyMeasurable ?_) ?_
    · unfold featureBudget
      fun_prop
    · filter_upwards with ω
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact hle ω
  refine ⟨hf, (integral_mono hf hj hle).trans ?_⟩
  simp only [Pi.add_apply, integral_add (integrable_const _) hi, integral_const, probReal_univ,
    one_smul, integral_finsetSum Finset.univ (fun i _ => (he i).1)]
  refine add_le_add le_rfl ?_
  simpa only [Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (he i).2

theorem expFluctuations_of_features (hiid : IsIIDSample q Xs P)
    {S : Set W} {K : W → ℝ} {f : X → W → ℝ} (hC : 0 < C) (hb : 0 < b)
    {a : W → ι → ℝ}
    (hz : ∀ i, Measurable (z i)) (hs : ∀ i, HasSubgaussianMGF (z i) b q)
    (ha : ∀ w ∈ S, ∑ i, a w i ^ 2 ≤ C * K w)
    (hrep : ∀ᵐ x ∂q, ∀ w ∈ S, f x w - K w = ∑ i, z i x * a w i) :
    HasExpFluctuations P S K (fun n ω w => (∑ j ∈ Finset.range n, f (Xs j ω) w) / n)
      (featureRadius ι C b) := by
  refine ⟨featureBudget C z Xs, featureBudget_moment hiid hC hb hz hs, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  filter_upwards [feature_control hiid hC ha hrep] with ω hω
  exact hω n hn

omit [Fintype ι] in
theorem subgaussian_finite [Finite ι] [Finite X] [MeasurableSingletonClass X]
    [IsProbabilityMeasure q]
    (h : ∀ i, ∫ x, z i x ∂q = 0) :
    ∃ b : ℝ≥0, 0 < b ∧ ∀ i, HasSubgaussianMGF (z i) b q := by
  obtain ⟨B, hb⟩ := Finite.bddAbove_range (fun v : ι × X => |z v.1 v.2|)
  let A := max B 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(‖A - -A‖₊ / 2) ^ 2, ?_, fun i => ?_⟩
  · have : A - -A ≠ 0 := by linarith
    exact pow_pos (div_pos (nnNorm_pos.mpr this) (by norm_num)) _
  refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_finite _).aemeasurable ?_ (h i)
  exact ae_of_all _ fun x => abs_le.mp ((hb (Set.mem_range_self (i, x))).trans (le_max_left _ _))

/-- RFV alone gives a positive fluctuation radius for IID finite observations. -/
theorem expFluctuations_finite [Fintype X] [MeasurableSingletonClass X] {d : ℕ}
    {Q : ProbDist X ℝ} {p : (Fin d → ℝ) → X → ℝ} {w₀ : Fin d → ℝ}
    {S : Set (Fin d → ℝ)}
    (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure p w₀ S) :
    ∃ r > (0 : ℝ), HasExpFluctuations P S (excessLoss Q.toPMF.toMeasure p w₀)
      (empiricalExcessLoss p w₀ Xs) r := by
  obtain ⟨C, hC, z, a, hz, ha, hrep⟩ := finite_features hrfv
  obtain ⟨b, hb, hs⟩ := subgaussian_finite hz
  refine ⟨featureRadius X C b, ?_, expFluctuations_of_features (f := logDensityRatio p w₀)
    hiid hC hb (fun _ => measurable_of_finite _) hs ha hrep⟩
  have := NNReal.coe_pos.mpr hb
  unfold featureRadius
  positivity

end Rati.SLT
