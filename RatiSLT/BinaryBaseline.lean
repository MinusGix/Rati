/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryThreshold
import RatiSLT.PopulationMean

/-! # Binary regret measured against an experiment with no information

When the gap ranges from -a to b, balancing the risks of the
two possible mistakes gives ab/(a+b). A prior with unequal
weights on opposite truths gives a lower bound for arbitrary
experiments, sharp if the two data laws agree.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory ProbabilityTheory Set Filter Experiments BinaryDecision
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y] {u : W → Bool → ℝ}
    {x y : W} {a b r : ℝ} {B : Type*} [Fintype B] [Nonempty B] {L : W → B → ℝ}
variable (P : LawFamily W Y)

theorem weighted_two_point [MeasurableSingletonClass W] (hl : BoundedLoss L)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s + t = 1)
    (h : ∀ i, r ≤ s * L x i + t * L y i) :
    r * (1 - tvDist (P.law x) (P.law y)) ≤ P.worstRisk L := by
  let μ : ProbabilityMeasure W := ⟨Measure.dirac x, inferInstance⟩
  let ν : ProbabilityMeasure W := ⟨Measure.dirac y, inferInstance⟩
  let π := populationMix μ ν hs ht he
  let d := P.posteriorAction (π : Measure W) L
  let f (w : W) := (P.law w).expect (fun a => L w (d a))
  refine le_trans ?_ (P.le_worstRisk hl (π : Measure W))
  change _ ≤ populationMean f (populationMix μ ν hs ht he)
  rw [populationMean_mix μ ν hs ht he (P.actionLoss_integrable hl d) (P.actionLoss_integrable hl d)]
  have hh := two_point_loss (P.law x) (P.law y)
    (fun i => mul_nonneg hs (hl.nonneg x (d i)))
    (fun i => mul_nonneg ht (hl.nonneg y (d i))) (fun i => h (d i))
  rw [ProbDist.expect_const_mul, ProbDist.expect_const_mul] at hh
  change _ ≤ s * (∫ w, f w ∂Measure.dirac x) + t * (∫ w, f w ∂Measure.dirac y)
  rw [integral_dirac, integral_dirac]
  exact hh

theorem binary_baseline_lower [MeasurableSingletonClass W]
    (hl : BoundedLoss (actionRegret u)) (ha : 0 < a) (hb : 0 < b)
    (hx : b ≤ payoffGap u true false x) (hy : payoffGap u true false y ≤ -a) :
    a*b/(a+b) * (1 - tvDist (P.law x) (P.law y)) ≤ P.worstRisk (actionRegret u) := by
  have hs : 0 ≤ a / (a+b) := by positivity
  have ht : 0 ≤ b / (a+b) := by positivity
  refine P.weighted_two_point (x := x) (y := y) hl hs ht
    (by rw [← add_div, div_self (by positivity)]) fun i => ?_
  cases i
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg ht (hl.nonneg _ _)))
    rw [binary_regret_eq]
    change _ ≤ _ * max _ _
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) hs
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hs (hl.nonneg _ _)))
  rw [binary_regret_eq]
  change _ ≤ _ * max _ _
  rw [mul_comm a b, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left ((le_neg.mp hy).trans (le_max_right _ _)) ht

theorem binary_baseline_upper [Nonempty (ProbabilityMeasure W)]
    (hl : BoundedLoss (actionRegret u)) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x, payoffGap u true false x ∈ Icc (-a) b) :
    P.worstRisk (actionRegret u) ≤ a*b/(a+b) := by
  have hp : b / (a+b) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  refine ciSup_le fun π => P.optimalRisk_le_rule
    (d := fun _ => Choice.draw false true (b / (a+b)) hp) hl fun w => ?_
  rw [ProbDist.expect_const, binary_mixed_loss]
  change regret (payoffGap u true false w) _ ≤ _
  rcases le_total 0 (payoffGap u true false w) with hg | hg
  · rw [regret_positive hg]
    refine (mul_le_mul_of_nonneg_right (h w).2 (sub_nonneg.mpr hp.2)).trans_eq ?_
    field_simp
    ring
  rw [regret_negative hg]
  refine (mul_le_mul_of_nonneg_right (neg_le.mp (h w).1) hp.1).trans_eq ?_
  ring

end Rati.SLT.LawFamily
