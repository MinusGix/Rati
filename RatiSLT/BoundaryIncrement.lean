/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixtureLaplace
import RatiSLT.RuleLearning

/-! # Paying for the moving action boundary

When the safe action loses at price a t^r, the discrepancy
is at most a fixed multiple of 1/t provided costly loss is
bounded below by a positive multiple of K^r. The drop in the
safe action's regret as price rises is bounded by a priced
Laplace integral at scale t.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SingularLearningTheory

variable {W : Type*} [MeasurableSpace W] {x : W} {K : W → ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {U R : ℕ → ℝ}
variable {d : ∀ n, Y n → ProbDist Bool ℝ}
namespace PricedChoice
variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] (D : PricedChoice W)
    {C : ℕ → ℝ} {r L s : ℝ}
open Real (rpow_nonneg rpow_pos_of_pos zero_rpow div_rpow exp_le_one_iff)
variable {π : Measure W} [IsProbabilityMeasure π] {l m a g t : ℝ}
open Real (rpow_le_rpow mul_rpow one_le_exp_iff)

omit [MeasurableSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] in
theorem safe_drop {u v M : ℝ} (w : W) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u * D.costly w < D.safe w → t * K w ≤ M) :
    D.regret u w false - D.regret v w false ≤
      exp M * (v * D.costly w * exp (-(t * K w))) := by
  have hb := D.costly_nonneg w
  rcases le_or_gt (D.safe w) (u * D.costly w) with hw|hw
  · rw [D.safe_regret, max_eq_right (sub_nonpos.mpr hw), D.safe_regret]
    exact (sub_nonpos.mpr (le_max_right _ _)).trans (by positivity)
  have hx : D.safe w - v * D.costly w ≤ D.regret v w false := by
    rw [D.safe_regret]
    exact le_max_left _ _
  refine le_trans (b := v * D.costly w) (by linarith only [D.safe_bound hu w, hx]) ?_
  rw [mul_left_comm, ← exp_add]
  exact le_mul_of_one_le_right (by positivity)
    (one_le_exp_iff.mpr (by linarith only [h hw]))

omit [MeasurableSingletonClass W] in
theorem safe_regret_integrable (π : Measure W) [IsProbabilityMeasure π] (c : ℝ) :
    Integrable (fun w => D.regret c w false) π := by
  simp_rw [D.safe_regret]
  exact (D.safe_continuous.sub (continuous_const.mul D.costly_continuous) |>.max
    continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [MeasurableSingletonClass W] in
theorem blindTail_antitone (π : Measure W) [IsProbabilityMeasure π] :
    Antitone (D.blindTail π) := by
  have hi := D.safe_regret_integrable π
  intro a b h
  unfold blindTail
  refine sub_le_sub ?_ le_rfl
  refine integral_mono (hi b) (hi a) fun w => ?_
  rw [D.safe_regret, D.safe_regret]
  exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right h (D.costly_nonneg w)) _) le_rfl

omit [MeasurableSingletonClass W] [OpensMeasurableSpace W] [IsProbabilityMeasure π] in
theorem boundary_radius (hr : 0 < r) (ha : 0 < a) (hg : 0 < g)
    (hn : ∀ w, 0 ≤ K w) (hb : ∀ᵐ w ∂π, g * K w ^ r ≤ D.costly w) :
    ∃ M : ℝ, ∀ t > (0 : ℝ), ∀ᵐ w ∂π,
      a * t ^ r * D.costly w < D.safe w → t * K w ≤ M := by
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn D.safe_continuous.continuousOn
  obtain ⟨M, hp, hm⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_rpow_atTop hr).eventually (eventually_ge_atTop (L / (a * g))))).exists
  refine ⟨M, fun t ht => ?_⟩
  filter_upwards [hb] with w hw hh
  by_contra! h
  have he := (div_le_iff₀' (mul_pos ha hg)).mp (hm.trans (rpow_le_rpow hp.le h.le hr.le))
  rw [mul_rpow ht.le (hn w)] at he
  have hx := (le_abs_self _).trans (hL w (mem_univ _))
  linarith only [he, hx, hh, mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ a * t ^ r)]

omit [MeasurableSingletonClass W] in
theorem boundary_increment (hr : 0 < r) (ha : 0 < a) (hg : 0 < g)
    (hk : Measurable K) (hn : ∀ w, 0 ≤ K w)
    (hb : ∀ᵐ w ∂π, g * K w ^ r ≤ D.costly w) :
    ∃ M : ℝ, ∀ t > (0 : ℝ), ∀ v ≥ (0 : ℝ),
      D.blindTail π (a * t ^ r) - D.blindTail π v ≤
        exp M * (v * laplaceIntegral (weightedPrior π D.costly) univ K t) := by
  obtain ⟨M, hm⟩ := D.boundary_radius hr ha hg hn hb
  have hi := D.safe_regret_integrable π
  refine ⟨M, fun t ht v hv => ?_⟩
  have ht' := D.dampedCost_integrable (T := fun _ => t) (C := fun _ => v) (n := 0)
    π hk hn one_pos ht.le
  rw [blindTail, blindTail, sub_sub_sub_cancel_right, ← integral_sub (hi _) (hi _),
    ← D.pricedLaplace_eq (π := π) (fun _ => v) (fun _ => t) K 0,
    pricedLaplace, ← integral_const_mul]
  refine integral_mono_ae ((hi _).sub (hi _)) (ht'.const_mul _) ?_
  filter_upwards [hm t ht] with w hw
  simpa only [dampedCost, one_mul] using
    D.safe_drop w (by positivity : 0 ≤ a * t ^ r) hv hw

end PricedChoice

end Rati.SLT.LawFamily
