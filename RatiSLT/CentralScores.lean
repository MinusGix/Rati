/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreDominance

/-! # Central condition and finite-dimensional scores

The central condition is a pointwise exponential bound on excess log
loss. It is distinct from the sub-Gaussian feature assumption. Both
are allowed to hold directly for a whole experiment, including one
with non-identical observations.
-/

noncomputable section
namespace Rati.SLT
open SingularLearningTheory ProbabilityTheory MeasureTheory Filter Rati.Learning
open scoped NNReal ENNReal

variable {Ω X W ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype ι]
  {P : Measure Ω} {q : Measure X} {Xs : ℕ → Ω → X}
  {S : Set W} {K : W → ℝ} {L : ℕ → Ω → W → ℝ}
  {f : X → W → ℝ} {p η : ℝ}

/-- A pointwise exponential moment inequality for a single observation. -/
def CentralCondition (q : Measure X) (S : Set W) (f : X → W → ℝ) (η : ℝ) : Prop :=
  ∀ w ∈ S, Integrable (fun x => Real.exp (η * -f x w)) q ∧
    (∫ x, Real.exp (η * -f x w) ∂q) ≤ 1

/-- A pointwise bound for the sum of excess losses. -/
def HasCentralBound (P : Measure Ω) (S : Set W) (L : ℕ → Ω → W → ℝ) (η : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ w ∈ S, Integrable (fun ω => Real.exp (η * -(n * L n ω w))) P ∧
    (∫ ω, Real.exp (η * -(n * L n ω w)) ∂P) ≤ 1

/-- Rescale so that the coefficient energy is at most nK, while the
random score has a uniform exponential moment of its squared norm. -/
def HasLinearScores (ι : Type*) [Fintype ι] (P : Measure Ω) (S : Set W) (K : W → ℝ)
    (L : ℕ → Ω → W → ℝ) (p : ℝ) : Prop :=
  ∃ (a : ℕ → W → ι → ℝ) (z : ℕ → Ω → ι → ℝ),
    BoundedExpMoment P (fun n ω => ∑ i, z n ω i ^ 2) p ∧
    ∀ᶠ n in atTop, (∀ w ∈ S, ∑ i, a n w i ^ 2 ≤ n * K w) ∧
      ∀ᵐ ω ∂P, ∀ w ∈ S, -(n * L n ω w) = (∑ i, z n ω i * a n w i) - n * K w

variable [IsProbabilityMeasure P]

theorem CentralCondition.iid (h : CentralCondition q S f η) (hiid : IsIIDSample q Xs P)
    (hm : ∀ w ∈ S, Measurable fun x => f x w) :
    HasCentralBound P S (fun n ω w => (∑ i ∈ Finset.range n, f (Xs i ω) w) / n) η := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  intro w hw
  let Y (i : ℕ) (ω : Ω) := -f (Xs i ω) w
  have hy (i : ℕ) : Measurable (Y i) := ((hm w hw).comp (hiid.measurePreserving i).measurable).neg
  have hd : iIndepFun Y P := hiid.indep.comp (fun _ x => -f x w) fun _ => (hm w hw).neg
  obtain ⟨hi, hu⟩ := h w hw
  have hY (i : ℕ) : Integrable (fun ω => Real.exp (η * Y i ω)) P :=
    (hiid.measurePreserving i).integrable_comp_of_integrable hi
  have he (i : ℕ) : mgf (Y i) P η ≤ 1 := by
    have hj := hiid.measurePreserving i
    rw [← hj.map_eq] at hi hu
    rw [integral_map hj.measurable.aemeasurable hi.aestronglyMeasurable] at hu
    exact hu
  have hsum (ω : Ω) : -(n * ((∑ i ∈ Finset.range n, f (Xs i ω) w) / n)) =
      (∑ i ∈ Finset.range n, Y i) ω := by
    rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), Finset.sum_apply]
    simp [Y]
  simp_rw [hsum]
  refine ⟨hd.integrable_exp_mul_sum hy (fun i _ => hY i), ?_⟩
  change mgf _ _ _ ≤ _
  rw [hd.mgf_sum hy]
  exact Finset.prod_le_one₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    (fun i _ => he i)

theorem linearScores_of_features (hiid : IsIIDSample q Xs P)
    {C : ℝ} {b : ℝ≥0} (hC : 0 < C) (hb : 0 < b)
    {z : ι → X → ℝ} {a : W → ι → ℝ}
    (hz : ∀ i, Measurable (z i)) (hs : ∀ i, HasSubgaussianMGF (z i) b q)
    (ha : ∀ w ∈ S, ∑ i, a w i ^ 2 ≤ C * K w)
    (hrep : ∀ᵐ x ∂q, ∀ w ∈ S, f x w - K w = ∑ i, z i x * a w i) :
    HasLinearScores ι P S K (fun n ω w => (∑ j ∈ Finset.range n, f (Xs j ω) w) / n)
      (featureRadius ι C b) := by
  let A (n : ℕ) (w : W) (i : ι) := Real.sqrt (n / C) * a w i
  let Z (n : ℕ) (ω : Ω) (i : ι) := -Real.sqrt (C / n) * featureScore (z i) Xs n ω
  have heq : (fun n ω => ∑ i, Z n ω i ^ 2) = featureBudget C z Xs := by
    funext n ω
    simp only [Z, mul_pow, neg_sq, Real.sq_sqrt (by positivity : 0 ≤ C / n),
      ← Finset.mul_sum, featureBudget]
    rw [div_mul_eq_mul_div]
  refine ⟨A, Z, heq.symm ▸ featureBudget_moment hiid hC hb hz hs, ?_⟩
  have he : ∀ᵐ ω ∂P, ∀ j, ∀ w ∈ S, f (Xs j ω) w - K w = ∑ i, z i (Xs j ω) * a w i :=
    ae_all_iff.mpr fun j => (hiid.measurePreserving j).quasiMeasurePreserving.ae hrep
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by positivity
  constructor
  · intro w hw
    simp only [A, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ n / C), ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (ha w hw) (by positivity)).trans_eq ?_
    field_simp
  · filter_upwards [he] with ω hω
    intro w hw
    have hid (i : ι) : Z n ω i * A n w i = -(featureScore (z i) Xs n ω * a w i) := by
      unfold Z A
      rw [mul_mul_mul_comm, neg_mul, ← Real.sqrt_mul (by positivity),
        show C / n * (n / C) = 1 by field_simp, Real.sqrt_one, neg_one_mul]
    rw [mul_div_cancel₀ _ hn'.ne']
    simp_rw [hid, Finset.sum_neg_distrib, featureScore, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [← fun j => hω j w hw, Finset.sum_sub_distrib]
    simp

end Rati.SLT
