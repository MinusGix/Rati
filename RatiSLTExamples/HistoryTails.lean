/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeMoments
import RatiSLTExamples.HistoryEnvelope
import RatiSLTExamples.HistoryMoments

/-!
# Posterior tails and joint moments of the signal and speed gap

Integrating over both the fair record and the posterior, the joint
error has a uniform exponential tail. For the observable squared
signal and the speed gap, every product of nonnegative real powers
has the same order in arithmetic mean and in probability.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter SingularLearningTheory BinaryEvidence Rati.Learning Asymptotics
open scoped ENNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} {S : Set U} {f : U → ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν] {b l m p q s r : ℝ}

def jointMoment (μ : Measure U) (S : Set U) (f : U → ℝ) (ν : Measure ℝ) (b s r : ℝ) :=
  productCost μ S f ν (fun w => (f w ^ 2) ^ s)
    (fun α => UnknownSpeed.speedGap b α ^ r)

def momentScale (b s r : ℝ) := fun n : ℕ =>
  endpointStrength b n ^ (-s) * Real.log n ^ (-r)

theorem report_const_mul (μ : Measure U) (v : U → ℕ → ℝ) (g : U → ℝ) (c : ℝ) (n : ℕ) :
    (reference n).expect (report μ v (fun w => c * g w) n) =
      c * (reference n).expect (report μ v g n) := by
  rw [← ProbDist.expect_const_mul]
  congr 1
  funext a
  exact posteriorMean_const_mul _ _ _ _ _

omit [MeasurableSpace U] in
private theorem scaled_moment_bound (hl : 0 < l) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ∃ A > (0 : ℝ), ∀ n, 1 ≤ n → 0 < endpointStrength b n →
      ∀ z : U × ℝ, |(A * momentScale b s r n)⁻¹ *
        ((f z.1 ^ 2) ^ s * UnknownSpeed.speedGap b z.2 ^ r)| ≤ Real.exp (jointError f b l n z) := by
  have hk := curvature_pos
  obtain ⟨C, hC, hc⟩ := rpow_le_exp hs (by positivity : 0 < curvature ^ 2 / 576)
  obtain ⟨D, hD, hd⟩ := rpow_le_exp hr (by positivity : 0 < l / 16)
  refine ⟨C*D, by positivity, fun n hn hB z => ?_⟩
  have hL := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hG : 0 ≤ UnknownSpeed.speedGap b z.2 := le_max_right _ _
  have hx := hc (endpointStrength b n * f z.1 ^ 2) (by positivity)
  have hy := hd (Real.log n * UnknownSpeed.speedGap b z.2) (by positivity)
  rw [Real.mul_rpow hB.le (sq_nonneg _)] at hx
  rw [Real.mul_rpow hL hG] at hy
  rw [momentScale, Real.rpow_neg hB.le, Real.rpow_neg hL, ← mul_inv, mul_inv, inv_inv,
    abs_of_nonneg (by positivity), mul_assoc, inv_mul_le_iff₀ (by positivity)]
  rw [mul_mul_mul_comm]
  refine (mul_le_mul hx hy (by positivity) (by positivity)).trans ?_
  rw [mul_mul_mul_comm C, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (add_le_add_left ?_ _)) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hB.le (Real.one_le_exp (mul_nonneg hL hG))) (sq_nonneg _)

variable (h : HasLLCExponentsOn μ S (fun w => f w ^ 2) l m) (hl : 0 < l)
  (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hf : Measurable f)
  (hν : HasLLCExponentsOn ν univ (UnknownSpeed.speedGap b) p q) (hb : b ≤ 1 / 2)
  (hx : ∀ w ∈ S, |f w| ≤ 1) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b)

include h hl hS hμ hf hν hb hx ha

theorem joint_tail :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ,
      (reference n).expect (report (joint μ S ν) (curve f)
        ({z | t ≤ jointError f b l n z}.indicator (fun _ => 1)) n) ≤ M * Real.exp (-t) := by
  obtain ⟨M, hM, ht⟩ := joint_envelope h hl hS hμ hf hν hb hx ha
  refine ⟨M, hM, ht.mono fun n hn t => ?_⟩
  let E := {z | t ≤ jointError f b l n z}
  have he : MeasurableSet E := measurableSet_le measurable_const (by
    unfold jointError nestedLoss UnknownSpeed.speedGap; fun_prop)
  have hu := hn (fun z => Real.exp t * E.indicator (fun _ => 1) z)
    (measurable_const.mul (measurable_const.indicator he)) (Eventually.of_forall fun z => by
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz, mul_one, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr hz
      · rw [Set.indicator_of_notMem hz, mul_zero, abs_zero]
        exact (Real.exp_pos _).le)
  rw [report_const_mul] at hu
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hu

/-- At zero no speed is identifiable. Yet the average posterior probability
of a region a fixed distance below the endpoint vanishes polynomially. -/
theorem speed_exclusion :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop, ∀ δ ≥ (0 : ℝ),
      (reference n).expect (report (joint μ S ν) (curve f)
        ({z | z.2 ≤ b - δ}.indicator (fun _ => 1)) n) ≤ M * (n : ℝ) ^ (-(l/16) * δ) := by
  obtain ⟨M, hM, ht⟩ := joint_envelope h hl hS hμ hf hν hb hx ha
  refine ⟨M, hM, ?_⟩
  filter_upwards [ht, eventually_ge_atTop 1] with n hn hn'
  intro δ _
  let E : Set (U × ℝ) := {z | z.2 ≤ b - δ}
  have he : MeasurableSet E := measurableSet_le measurable_snd measurable_const
  have hL := Real.log_nonneg (by exact_mod_cast hn' : (1 : ℝ) ≤ n)
  have hB : 0 ≤ endpointStrength b n := strength_nonneg _
  let t := l / 16 * (Real.log n * δ)
  have hu := hn (fun z => Real.exp t * E.indicator (fun _ => 1) z)
    (measurable_const.mul (measurable_const.indicator he)) (Eventually.of_forall fun z => by
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz, mul_one, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        have hg : δ ≤ UnknownSpeed.speedGap b z.2 :=
          le_trans (by linarith [show z.2 ≤ b - δ from hz]) (le_max_left (b-z.2) 0)
        refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hL)
          (by positivity : 0 ≤ l / 16)) (le_add_of_nonneg_left ?_)
        unfold nestedLoss
        positivity
      · rw [Set.indicator_of_notMem hz, mul_zero, abs_zero]
        exact (Real.exp_pos _).le)
  rw [report_const_mul] at hu
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn' : (0 : ℝ) < n),
    show Real.log n * (-(l/16) * δ) = -t by unfold t; ring, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hu

theorem joint_moment_upper (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      (reference n).expect (jointMoment μ S f ν b s r n) ≤ C * momentScale b s r n := by
  obtain ⟨A, hA, he⟩ := scaled_moment_bound (f := f) (b := b) hl hs hr
  obtain ⟨M, hM, ht⟩ := joint_envelope h hl hS hμ hf hν hb hx ha
  refine ⟨M*A, by positivity, ?_⟩
  filter_upwards [ht, (endpoint_atTop hb).eventually (eventually_gt_atTop 0),
    log_n_atTop.eventually (eventually_gt_atTop 0), eventually_ge_atTop 1] with n hu hB hL hn
  let g := fun z : U × ℝ => (f z.1 ^ 2) ^ s * UnknownSpeed.speedGap b z.2 ^ r
  have hg : Measurable g := by unfold g UnknownSpeed.speedGap; fun_prop
  have hi := hu (fun z => (A * momentScale b s r n)⁻¹ * g z)
    (measurable_const.mul hg) (Eventually.of_forall (he n hn hB))
  have hp : 0 < momentScale b s r n := by unfold momentScale; positivity
  rw [report_const_mul, inv_mul_le_iff₀ (mul_pos hA hp)] at hi
  rw [mul_assoc, mul_comm M]
  exact hi

theorem joint_moment_log (hp : 0 < p) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    HasLogRate reference (jointMoment μ S f ν b s r) (momentScale b s r) := by
  have hw := weightedPrior_loss_power h hl hS hμ (by fun_prop)
    (fun _ _ => sq_nonneg _) hs
  have hv := weightedPrior_loss_power hν hp MeasurableSet.univ (measure_ne_top _ _)
    (by unfold UnknownSpeed.speedGap; fun_prop) (fun _ _ => le_max_right _ _) hr
  have hfin : weightedPrior μ (fun w => (f w ^ 2) ^ s) S ≠ ⊤ := by
    refine weightedPrior_finite (c := 1) hS hμ fun w h' =>
      Real.rpow_le_one (sq_nonneg _) ?_ hs
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hx w h') 2
  have ht := product_log_rate (g := fun w => (f w ^ 2) ^ s)
    (k := fun α => UnknownSpeed.speedGap b α ^ r) h hl hS hμ hf hν hb hx ha
    (by fun_prop) (fun _ => by positivity) (by unfold UnknownSpeed.speedGap; fun_prop)
    (fun _ => Real.rpow_nonneg (le_max_right _ _) _) hw (by positivity) hfin hv
    (gap_finite hb ha hr)
  unfold momentScale
  simpa only [jointMoment, momentScale, changeScale, sub_self, Real.rpow_zero,
    mul_one, sub_add_cancel_left] using ht

theorem joint_moment_mean (hp : 0 < p) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (fun n => (reference n).expect (jointMoment μ S f ν b s r n)) =Θ[atTop]
      momentScale b s r := by
  obtain ⟨C, _, hu⟩ := joint_moment_upper h hl hS hμ hf hν hb hx ha hs hr
  exact (joint_moment_log h hl hS hμ hf hν hb hx ha hp hs hr).mean_order hu

theorem gap_mean_order (hp : 0 < p) (hr : 0 ≤ r) :
    (fun n => (reference n).expect (gapMoment μ S f ν b r n)) =Θ[atTop]
      fun n => Real.log n ^ (-r) := by
  have ht := joint_moment_mean h hl hS hμ hf hν hb hx ha hp (le_refl 0) hr
  unfold momentScale at ht
  simpa only [jointMoment, productCost, Real.rpow_zero, one_mul, momentScale,
    neg_zero, gapMoment] using ht

end Rati.SLT.DiscountProbe.Ages
