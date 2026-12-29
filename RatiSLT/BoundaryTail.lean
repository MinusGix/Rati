/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BoundaryIncrement
import RatiSLT.DyadicBound
import RatiSLT.ConfidenceInflation

/-! # Removing the contribution of the moving boundary

For costly loss bounded below by a power r of the discrepancy,
the weighted learning coefficient l controls the boundary when
l > r. Doubling the scale gives a geometric tail estimate.
No separate unweighted volume estimate is required.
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
open Asymptotics ConfidenceRadius
variable {T : ℕ → ℝ} (hr : 0 < r) (hrl : r < l) (hg : 0 < g)
    (hk : Measurable K) (hn : ∀ w, 0 ≤ K w)
    (hb : ∀ᵐ w ∂π, g * K w ^ r ≤ D.costly w)
    (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
include hr hrl hg hk hn hb hv

theorem boundary_power (ha : 0 < a) :
    ∃ M > (0 : ℝ), ∀ᶠ t in atTop, D.blindTail π (a * t ^ r) ≤
      M * (t ^ r * laplaceScale l m t) := by
  let _ := (BoundedReport.of_continuous D.costly_continuous).finite_weight (π := π)
  obtain ⟨M, hd⟩ := D.boundary_increment hr ha hg hk hn hb
  obtain ⟨_, _, b, h₁, hu⟩ := uniform_laplace_bounds hv MeasurableSet.univ
    (measure_ne_top _ _) hk (fun w _ => hn w)
  have hf : Tendsto (fun t : ℝ => D.blindTail π (a * t ^ r)) atTop (𝓝 0) := by
    apply tendsto_of_seq_tendsto
    intro u h
    exact D.blindTail_limit π (((tendsto_rpow_atTop hr).comp h).const_mul_atTop ha)
  refine dyadic_laplace hf hrl (b := exp M * a * 2 ^ r * b) (by positivity) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  have hp : 0 < t := two_pos.trans_le ht
  refine (hd t hp _ (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hu t ht).2 (by positivity : 0 ≤ a * (2 * t) ^ r))
    (exp_pos M).le).trans_eq ?_
  rw [mul_rpow zero_le_two hp.le]
  ring

theorem boundary_negligible_at (ht : Tendsto T atTop atTop) (hc : Tendsto C atTop atTop)
    (hs : Tendsto (priced C T l m) atTop (𝓝 0))
    (hsmall : Tendsto (fun n => resolution T (budget C T l m) 1 n ^ r / C n)
      atTop (𝓝 0)) :
    (fun n => D.blindTail π (C n / 2)) =o[atTop] rate C T l m := by
  let R := resolution T (budget C T l m) 1
  have hl := hr.trans hrl
  have hR : Tendsto R atTop atTop :=
    resolution_grows ht (budget_grows ht hc hs) (log_budget ht hc hs hl) one_pos
  obtain ⟨B, hB, hu⟩ := D.boundary_power hr hrl hg hk hn hb hv one_pos
  have h := (hsmall.mul (priced_volume ht hc hs hl one_pos)).const_mul B
  rw [zero_mul, mul_zero] at h
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [hR.eventually hu, hsmall.eventually (gt_mem_nhds (half_pos one_pos)),
    h.eventually (gt_mem_nhds hε), rate_pos ht hc hs,
    hc.eventually (eventually_gt_atTop 0)] with n hn h₁ h₂ h₃ h₄
  rw [Real.norm_of_nonneg (D.blindTail_nonneg _ _), Real.norm_of_nonneg h₃.le]
  have h₅ : R n ^ r ≤ C n / 2 := by
    change R n ^ r / C n < 1 / 2 at h₁
    linarith only [(div_lt_iff₀ h₄).mp h₁]
  rw [one_mul] at hn
  refine ((D.blindTail_antitone π h₅).trans hn).trans ((div_le_iff₀ h₃).mp ?_)
  convert h₂.le using 1
  change B * (R n ^ r * laplaceScale l m (R n)) / rate C T l m n =
    B * (R n ^ r / C n * (C n * laplaceScale l m (R n) / rate C T l m n))
  field_simp

theorem boundary_negligible (ht : Tendsto T atTop atTop) (hc : Tendsto C atTop atTop)
    (hs : Tendsto (priced C T l m) atTop (𝓝 0)) (ha : 0 < a)
    (hp : ∀ᶠ n in atTop, a * T n ^ r ≤ C n) :
    (fun n => D.blindTail π (C n / 2)) =o[atTop] rate C T l m := by
  refine D.boundary_negligible_at hr hrl hg hk hn hb hv ht hc hs ?_
  have hu := budget_grows ht hc hs
  have h := ((tendsto_rpow_atTop hr).comp (Real.tendsto_sqrt_atTop.comp hu)).const_mul_atTop ha
  refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp h)
  · filter_upwards [hc.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_gt_atTop 0)] with n h₁ h₂
    unfold resolution
    positivity
  filter_upwards [hp, hc.eventually (eventually_gt_atTop 0), ht.eventually (eventually_gt_atTop 0),
    hu.eventually (eventually_gt_atTop 0)] with n h₁ h₂ h₃ h₄
  simp only [resolution, one_mul, Function.comp_apply]
  rw [div_rpow h₃.le (Real.sqrt_nonneg _)]
  field_simp
  rwa [mul_comm]

end PricedChoice

end Rati.SLT.LawFamily
