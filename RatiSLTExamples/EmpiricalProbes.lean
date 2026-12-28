/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.IID
import RatiSLT.Product
import RatiSLTExamples.Irrationality
import Rati.Learning.ActiveProbing

/-!
# Reward inference from noisy demonstrations

Compare the costs for an IID sequence of actions at the fair-action truth.
The second experiment adds an independent action with either known mismatch
or known reward. In all cases deployment cost is the square of the unknown
reward coefficient. These are pointwise rates for a uniform prior on the box.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe

open Rati.Irrationality Rati.Learning Rati.Math
open SingularLearningTheory MeasureTheory ProbeRates Filter

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem square_cost_rate {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {Q : ProbDist X ℝ} {Xs : ℕ → Ω → X}
    (hiid : IsIIDSample Q.toPMF.toMeasure Xs P) (M : W → ProbDist X ℝ)
    (hp : ∀ w x, 0 < M w x) (hm : ∀ x, Measurable fun w => M w x)
    (hr : RelativelyFiniteVariance Q.toPMF.toMeasure (fun w => (M w).prob) 0 box)
    {K : W → ℝ} (he : ∀ w, excessLoss Q.toPMF.toMeasure (fun w => (M w).prob) 0 w = K w)
    {l m l' m' : ℝ} (h : HasLLCExponentsOn (prior 0) box K l m)
    (h' : HasLLCExponentsOn (prior 2) box K l' m') :
    HasRateInProbability P
      (samplePosteriorCost volume box (fun w => w 0 ^ 2) M Xs)
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) := by
  rw [prior_zero, ← funext he] at h
  rw [prior_two, ← funext he] at h'
  exact samplePosteriorCost_rate hiid (fun x _ => (hp _ x).ne')
    (fun w _ x _ => (hp w x).ne') hm hr h h' box_measurable (by fun_prop)
    (fun _ _ => sq_nonneg _) (prior_zero ▸ prior_finite (a := 0) le_rfl)
    (prior_two ▸ prior_finite (a := 2) (by norm_num))

private theorem measurable_choice (u : W → ℝ) (hu : Measurable u) (a : Bool) :
    Measurable (fun w => choice (u w) a) := by
  simp only [choice, boltzPolicy_apply, Fintype.sum_bool]
  fun_prop

/-- The demonstrator acts with log odds twice the product of reward and mismatch. -/
def behavior (w : W) := choice (w 0 * w 1)

variable {Xs : ℕ → Ω → Bool}

/-- Unknown mismatch gives a logarithmic rate for the actual posterior. -/
theorem unknown_empirical_rate (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) :
    HasRateInProbability P (samplePosteriorCost volume box (fun w => w 0 ^ 2) behavior Xs)
      (fun n => (Real.log n)⁻¹) := by
  let u : W → ℝ := fun w => w 0 * w 1
  have hu : u 0 = 0 := by simp [u]
  have hh := square_cost_rate hiid behavior (fun _ => choice_pos _)
    (measurable_choice u (by unfold u; fun_prop))
    (rfv_choice u hu (fun _ hw => abs_prod_le hw)) (excessLoss_choice u hu)
    loss_plain loss_weighted
  norm_num [Real.rpow_neg_one] at hh
  exact hh

/-- Any fixed known nonzero mismatch gives a parametric rate. -/
theorem known_empirical_rate (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    {y : ℝ} (hy : |y| ≤ 1) (hne : y ≠ 0) :
    HasRateInProbability P
      (samplePosteriorCost volume box (fun w => w 0 ^ 2) (fun w => choice (w 0 * y)) Xs)
      (fun n => (n : ℝ)⁻¹) := by
  let u : W → ℝ := fun w => w 0 * y
  have hu : u 0 = 0 := by simp [u]
  have hh := square_cost_rate hiid (fun w => choice (u w)) (fun _ => choice_pos _)
    (measurable_choice u (by unfold u; fun_prop))
    (rfv_choice u hu (fun _ hw => abs_known_le hy hw)) (excessLoss_choice u hu)
    (known_exponents (a := 0) le_rfl hy hne) (known_exponents (a := 2) (by norm_num) hy hne)
  norm_num [Real.rpow_neg_one] at hh
  exact hh

/-- Probe 0 fixes the mismatch to one. Probe 1 fixes the reward to one. -/
def paired (i : Fin 2) (w : W) := (behavior w).prod (choice (w i))

theorem paired_dominates (i : Fin 2) :
    Channel.BlackwellDominates (⟨paired i⟩ : Channel W (Bool × Bool) ℝ) ⟨behavior⟩ :=
  Channel.prod_blackwellDominates_fst ⟨behavior⟩ ⟨fun w => choice (w i)⟩

/-- The true law of one observed pair at the origin. -/
def fairPair := (choice 0).prod (choice 0)

private theorem paired_loss (i : Fin 2) (w : W) :
    excessLoss fairPair.toPMF.toMeasure (fun v => (paired i v).prob) 0 w =
      loss w + Real.log (Real.cosh (w i)) := by
  unfold paired behavior fairPair
  rw [excessLoss_prod _ _ (p := fun v : W => choice (v 0 * v 1))
      (r := fun v => choice (v i)) (choice_pos _) (choice_pos _) (choice_pos _) (choice_pos _),
    excessLoss_choice _ (by simp), excessLoss_choice _ (by simp)]
  rfl

private theorem paired_exponents (i : Fin 2) {a l m : ℝ}
    (h : HasLLCExponentsOn (prior a) box (fun w => base w + (w i) ^ 2) l m) :
    HasLLCExponentsOn (prior a) box (fun w => loss w + Real.log (Real.cosh (w i))) l m := by
  refine h.of_bounded_unit' (by norm_num : (0 : ℝ) < 1/3) (by norm_num : (0 : ℝ) < 1/2) ?_ ?_
  all_goals
    intro w hw
    obtain ⟨hx, hx'⟩ := log_cosh_bounds (abs_prod_le hw)
    rw [mul_pow] at hx hx'
    obtain ⟨hy, hy'⟩ := log_cosh_bounds (abs_coord_le hw i)
    unfold base loss
    linarith

variable {Zs : ℕ → Ω → Bool × Bool}

/-- Both probe protocols use the same fair data law at the origin. -/
def pairedCost (i : Fin 2) (Zs : ℕ → Ω → Bool × Bool) :=
  samplePosteriorCost volume box (fun w => w 0 ^ 2) (paired i) Zs

private theorem paired_rate (hiid : IsIIDSample fairPair.toPMF.toMeasure Zs P)
    (i : Fin 2) {l m l' m' : ℝ}
    (h : HasLLCExponentsOn (prior 0) box (fun w => base w + (w i) ^ 2) l m)
    (h' : HasLLCExponentsOn (prior 2) box (fun w => base w + (w i) ^ 2) l' m') :
    HasRateInProbability P (pairedCost i Zs)
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) := by
  refine square_cost_rate hiid (paired i) ?_ ?_ ?_ (paired_loss i)
    (paired_exponents i h) (paired_exponents i h')
  · intro w z
    exact mul_pos (choice_pos _ _) (choice_pos _ _)
  · intro z
    exact (measurable_choice (fun w => w 0 * w 1) (by fun_prop) z.1).mul
      (measurable_choice (fun w => w i) (by fun_prop) z.2)
  · exact relativelyFiniteVariance_prod (Q := choice 0) (R := choice 0)
      (p := behavior) (r := fun w => choice (w i))
      (choice_pos _) (choice_pos _) (fun _ _ => choice_pos _) (fun _ _ => choice_pos _)
      (rfv_choice (fun w => w 0 * w 1) (by simp) (fun _ hw => abs_prod_le hw))
      (rfv_choice (fun w => w i) (by simp) (fun _ hw => abs_coord_le hw i))

/-- The direct reward probe speeds up learning from logarithmic to inverse n. -/
theorem direct_empirical_rate (hiid : IsIIDSample fairPair.toPMF.toMeasure Zs P) :
    HasRateInProbability P (pairedCost 0 Zs) (fun n => (n : ℝ)⁻¹) := by
  have hh := paired_rate hiid 0 (direct_exponents (a := 0) le_rfl)
    (direct_exponents (a := 2) (by norm_num))
  norm_num [Real.rpow_neg_one] at hh
  exact hh

/-- The calibration probe leaves a cost bounded away from zero in probability. -/
theorem calibration_empirical_rate (hiid : IsIIDSample fairPair.toPMF.toMeasure Zs P) :
    HasRateInProbability P (pairedCost 1 Zs) (fun _ => 1) := by
  have hh := paired_rate hiid 1 (calibration_exponents (a := 0) le_rfl)
    (calibration_exponents (a := 2) (by norm_num))
  norm_num at hh
  exact hh

omit [MeasurableSpace Ω] in
/-- The two protocols give identical evidence on every possible sequence
of observed pairs. Both integrals omit the common prior normalization. -/
theorem paired_equal_evidence (Zs : ℕ → Ω → Bool × Bool) (n : ℕ) (ω : Ω) :
    (∫ w in box, ∏ j ∈ Finset.range n, paired 0 w (Zs j ω)) =
    (∫ w in box, ∏ j ∈ Finset.range n, paired 1 w (Zs j ω)) := by
  apply integral_swap
  intro v w h0 h1
  simp only [paired, behavior, h0, h1, mul_comm (w 1) (w 0)]

omit [IsProbabilityMeasure P] in
private theorem iid_behavior (hiid : IsIIDSample fairPair.toPMF.toMeasure Zs P) :
    IsIIDSample (choice 0).toPMF.toMeasure (fun i ω => (Zs i ω).1) P := by
  have hm : MeasurePreserving Prod.fst fairPair.toPMF.toMeasure (choice 0).toPMF.toMeasure := by
    refine ⟨measurable_fst, ?_⟩
    rw [PMF.toMeasure_map _ _ measurable_fst]
    congr 1
    ext a
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have h : ENNReal.ofReal (choice 0 true) + ENNReal.ofReal (choice 0 false) = 1 := by
      rw [← ENNReal.ofReal_add ((choice 0).nonneg _) ((choice 0).nonneg _),
        ← Fintype.sum_bool, (choice 0).sum_eq_one, ENNReal.ofReal_one]
    cases a <;> simp [fairPair, ProbDist.prod_apply, (choice 0).nonneg, ← mul_add, h]
  exact ⟨fun i => hm.comp (hiid.measurePreserving i),
    hiid.indep.comp (fun _ => Prod.fst) (fun _ => measurable_fst)⟩

/-- For any desired confidence, choose one safe cost before seeing the data.
At every sufficiently large sample size, behavior alone and the direct probe
then favor deployment, while calibration favors the safe action, with at least
that confidence. The cost may depend on the confidence but not on sample size.
All three posteriors use the same realization of the behavior observations. -/
theorem different_empirical_decisions (hiid : IsIIDSample fairPair.toPMF.toMeasure Zs P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, P {ω | ¬ (
      samplePosteriorCost volume box (fun w => w 0 ^ 2) behavior
        (fun i ω => (Zs i ω).1) n ω < c ∧
      pairedCost 0 Zs n ω < c ∧ c < pairedCost 1 Zs n ω)} ≤ ENNReal.ofReal ε := by
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨a, ha, b, _, hcal⟩ := calibration_empirical_rate hiid _ hδ
  have hc : 0 < a / 2 := by positivity
  have hb := (unknown_empirical_rate (iid_behavior hiid)).below_threshold
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop hc hδ
  have hd := (direct_empirical_rate hiid).below_threshold
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop hc hδ
  refine ⟨a / 2, hc, ?_⟩
  filter_upwards [hb, hd, hcal] with n h₁ h₂ h₃
  have bound {A B C : Set Ω} (hA : P A ≤ ENNReal.ofReal (ε/3))
      (hB : P B ≤ ENNReal.ofReal (ε/3)) (hC : P C ≤ ENNReal.ofReal (ε/3)) :
      P (A ∪ B ∪ C) ≤ ENNReal.ofReal ε := by
    refine (measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add hA hB)) hC).trans ?_)
    rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (measure_mono ?_).trans (bound h₁ h₂ h₃)
  intro ω hω
  by_contra hno
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not, mul_one] at hno
  exact hω ⟨hno.1.1, hno.1.2, (half_lt_self ha).trans_le hno.2.1⟩

end Rati.SLT.DiscountProbe
