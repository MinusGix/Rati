/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorActions
import Rati.Learning.FeatureActions

/-! # Randomized decisions and uniform Bayes risk bounds

A distribution over actions covering each feature fiber at
loss r suffices for asymptotic risk at most r. The choice of
randomization may depend on the fiber. The posterior optimizer
matches or improves the bound under every prior.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W B Y : Type*} [MeasurableSpace W] [Fintype B] [Nonempty B] [Fintype Y]
    {π : Measure W} [IsProbabilityMeasure π] {L : W → B → ℝ}

def mixedLoss (L : W → B → ℝ) (w : W) (p : ProbDist B ℝ) := p.expect (L w)

omit [MeasurableSpace W] [Nonempty B] in
theorem mixed_bounds {M : ℝ} (hn : ∀ w a, 0 ≤ L w a) (hb : ∀ w a, L w a ≤ M)
    (w : W) (p : ProbDist B ℝ) : mixedLoss L w p ∈ Icc (0 : ℝ) M :=
  ⟨Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg _) (hn w a),
    (p.expect_mono (g := fun _ => M) (hb w)).trans_eq (p.expect_const _)⟩

omit [Nonempty B] in
theorem BoundedLoss.mixed (hl : BoundedLoss L) : BoundedLoss (mixedLoss L) := by
  obtain ⟨M, hm, hb⟩ := hl.bound
  exact ⟨Measurable.of_eval fun p => Finset.measurable_fun_sum _ fun a _ =>
    measurable_const.mul ((hl.report a).measurable),
    fun w p => (mixed_bounds hl.nonneg hb w p).1, M, hm,
    fun w p => (mixed_bounds hl.nonneg hb w p).2⟩

variable (P : LawFamily W Y)

omit [Nonempty B] in
theorem posterior_mixed (hl : BoundedLoss L) (p : ProbDist B ℝ) (y : Y) :
    P.posterior π (fun w => mixedLoss L w p) y =
      p.expect (fun a => P.posterior π (fun w => L w a) y) := by
  have hi (a) : Integrable (fun w => p a * (L w a * P.law w y)) π :=
    (integrableOn_univ.mp ((hl.report a).moments P y).first).const_mul _
  simp only [posterior, PosteriorRisk.report, posteriorMean, setIntegral_univ,
    mixedLoss, ProbDist.expect, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun a _ => hi a), Finset.sum_div]
  simp_rw [integral_const_mul, mul_div_assoc]

theorem optimalRisk_le_mixed (hl : BoundedLoss L) (d : Y → ProbDist B ℝ) :
    P.optimalRisk π L ≤ P.policyRisk π (mixedLoss L) d := by
  rw [optimalRisk, P.policyRisk_eq hl, P.policyRisk_eq hl.mixed]
  apply ProbDist.expect_mono
  intro y
  rw [P.posterior_mixed hl]
  exact ((d y).expect_const _).symm.trans_le
    ((d y).expect_mono fun a => P.posteriorAction_optimal π L y a)

variable {A : ℕ → Type*} [∀ n, Fintype (A n)] {Q : ∀ n, LawFamily W (A n)}
    {I : Type*} {f : I → W → ℝ} {r : ℝ}

theorem optimalRisk_le_rule {d : Y → ProbDist B ℝ} (hl : BoundedLoss L)
    (h : ∀ w, (P.law w).expect (fun y => mixedLoss L w (d y)) ≤ r) :
    P.optimalRisk π L ≤ r := by
  refine (P.optimalRisk_le_mixed hl d).trans ?_
  have hu := integral_mono (P.actionLoss_integrable (π := π) hl.mixed d)
    (integrable_const _) h
  simpa only [policyRisk, integral_const, probReal_univ, one_smul] using hu

variable [TopologicalSpace W] [CompactSpace W]

theorem mixed_action_upper (hl : BoundedLoss L) (hc : ∀ a, Continuous (fun w => L w a))
    (hf : ∀ j, Continuous (f j)) (he : ∀ j, Estimable (fun n => (Q n).law) (f j))
    (hr : 0 ≤ r)
    (h : ∀ w, ∃ p : ProbDist B ℝ, ∀ v, (∀ j, f j w = f j v) → mixedLoss L v p ≤ r) :
    ∃ R, ∀ ε > 0, ∀ᶠ n in atTop, ∀ w,
      actionLoss (fun i => (Q i).law) (mixedLoss L) R n w ≤ r + ε := by
  classical
  have : Nonempty (ProbDist B ℝ) := ⟨ProbDist.dirac (Classical.arbitrary B)⟩
  let C (w : W) (p : ProbDist B ℝ) := max 0 (mixedLoss L w p - r)
  have hh : CommonActionOn f C univ := by
    intro w _
    obtain ⟨p, hp⟩ := h w
    exact ⟨p, fun v _ hv => max_eq_left (sub_nonpos.mpr (hp v hv))⟩
  have hC (p) : Continuous (fun w => C w p) :=
    continuous_const.max ((continuous_finsetSum _ fun a _ =>
      continuous_const.mul (hc a)).sub continuous_const)
  obtain ⟨M, hm, hb⟩ := hl.mixed.bound
  obtain ⟨R, hu⟩ := hh.uniform hf he hC hm fun w p =>
    max_le hm ((sub_le_self _ hr).trans (hb w p))
  refine ⟨R, fun ε hε => ?_⟩
  filter_upwards [hu ε hε] with n hn w
  refine le_trans ?_ (add_le_add le_rfl (hn w))
  simp only [actionLoss]
  conv => rhs; lhs; rw [← ((Q n).law w).expect_const r]
  rw [← ProbDist.expect_add]
  exact ProbDist.expect_mono _ fun y =>
    (sub_le_iff_le_add'.mp (le_max_right _ _))

theorem uniform_bayes_upper (hl : BoundedLoss L) (hc : ∀ a, Continuous (fun w => L w a))
    (hf : ∀ j, Continuous (f j)) (he : ∀ j, Estimable (fun n => (Q n).law) (f j))
    (hr : 0 ≤ r)
    (h : ∀ w, ∃ p : ProbDist B ℝ, ∀ v, (∀ j, f j w = f j v) → mixedLoss L v p ≤ r) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ π : Measure W, IsProbabilityMeasure π →
      (Q n).optimalRisk π L ≤ r + ε := by
  obtain ⟨R, hu⟩ := mixed_action_upper (Q := Q) hl hc hf he hr h
  intro ε hε
  filter_upwards [hu ε hε] with n hn π hπ
  exact (Q n).optimalRisk_le_rule (d := R n) hl hn

end Rati.SLT.LawFamily
