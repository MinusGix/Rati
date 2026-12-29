/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PowerEnvelope
import RatiSLT.CostlyPrior

/-! # Lower bounds on prices at the endpoint

Small sublevel sets must contain alternatives attaining
the claimed order of costly loss. Local closeness yields
the obstruction for prior-specific learning. Uniform
contiguity gives a sharper obstruction for one common rule.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] [MeasurableSingletonClass W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {π : Measure W} [IsProbabilityMeasure π] {C : ℕ → ℝ}
    {d : ∀ n, Y n → ProbDist Bool ℝ} {s : ℝ}
variable {T a : ℕ → ℝ} {K : W → ℝ} {r L : ℝ}
open Real (exp exp_pos exp_le_one_iff sqrt sqrt_pos sq_sqrt)
open Real (rpow_nonneg rpow_pos_of_pos div_rpow inv_rpow)
variable {b : ℝ}

/-- Every small sublevel set contains a state of loss at least a fixed power. -/
def PowerFloor (K : W → ℝ) (r : ℝ) : Prop :=
  ∃ b > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ w, K w ≤ t ∧ b * t ^ r ≤ D.costly w

omit [MeasurableSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] in
theorem floor_at_scale (ht : Tendsto T atTop atTop) (hc : Tendsto C atTop atTop)
    (hf : D.PowerFloor K r) :
    ∃ b > (0 : ℝ), ∀ a > (0 : ℝ), ∀ᶠ n in atTop, ∃ w, K w ≤ a / T n ∧
      C n / T n ^ r * (b * a ^ r) ≤ C n * D.costly w := by
  obtain ⟨b, hb, h⟩ := hf
  refine ⟨b, hb, fun a ha => ?_⟩
  have hu : Tendsto (fun n => a / T n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop ht,
      (ht.eventually (eventually_gt_atTop 0)).mono fun n hn => div_pos ha hn⟩
  filter_upwards [hu.eventually h, ht.eventually (eventually_gt_atTop 0),
    hc.eventually (eventually_ge_atTop 0)] with n hh hn hn'
  obtain ⟨w, hw, hw'⟩ := hh
  refine ⟨w, hw, ?_⟩
  rw [div_rpow ha.le hn.le] at hw'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw' hn')
  exact le_of_eq (by ring)

omit [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W] in
theorem nearby_of_unbounded_price (he : EndpointScale P D.endpoint K T)
    (hf : D.PowerFloor K r) (hc : Tendsto C atTop atTop)
    (hu : ¬ IsBoundedUnder (· ≤ ·) atTop (fun n => C n / T n ^ r)) :
    D.UnboundedNearby P C := by
  obtain ⟨b, hb, hh⟩ := D.floor_at_scale he.grows hc hf
  intro M hM δ hδ j
  obtain ⟨c, h₀, h₁⟩ := he.close _ hδ
  let a := c⁻¹
  have ha := inv_pos.mpr h₀
  have hz : 0 < b * a ^ r := mul_pos hb (rpow_pos_of_pos ha _)
  by_contra! h
  refine hu ⟨M / (b * a ^ r), ?_⟩
  change ∀ᶠ n in atTop, C n / T n ^ r ≤ M / (b * a ^ r)
  filter_upwards [hh _ ha, h₁, eventually_ge_atTop j] with n hn hn' hj
  obtain ⟨w, hw, hw'⟩ := hn
  rw [le_div_iff₀ hz]
  refine hw'.trans (le_of_not_gt fun ht => ?_)
  have hk : K w ≤ (c * T n)⁻¹ := by rw [mul_inv, ← div_eq_mul_inv]; exact hw
  exact not_lt_of_ge (hn' w hk) (h n hj w ht.le)

omit [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W] in
theorem price_of_bounded_expense (ht : Tendsto T atTop atTop)
    (hj : LocallyContiguous P D.endpoint K T)
    (hf : D.PowerFloor K r) (hr : 0 < r) (hc : Tendsto C atTop atTop)
    (hu : Tendsto (fun n => (P n).uptake (d n) D.endpoint) atTop (𝓝 1))
    (hd : D.BoundedExpense P d C) :
    Tendsto (fun n => C n / T n ^ r) atTop (𝓝 0) := by
  obtain ⟨M, hM, hm⟩ := hd
  obtain ⟨b, hb, hh⟩ := D.floor_at_scale ht hc hf
  refine tendsto_order.mpr ⟨fun _ h => ?_, fun ε hε => ?_⟩
  · filter_upwards [ht.eventually (eventually_gt_atTop 0),
      hc.eventually (eventually_gt_atTop 0)] with n hn hn'
    exact h.trans (by positivity)
  obtain ⟨a, ha, ha'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_rpow_atTop hr).eventually (eventually_gt_atTop (2 * M / (ε * b))))).exists
  rw [div_lt_iff₀ (by positivity : 0 < ε * b)] at ha'
  filter_upwards [hm, hh _ ha, hj.uptake hu ha,
    hc.eventually (eventually_gt_atTop 0)] with n hn hn' he hc'
  obtain ⟨w, hw, hw'⟩ := hn'
  have h := hn w
  rw [expense, ← mul_assoc] at h
  have h' := (mul_le_mul_of_nonneg_left (he w hw) (mul_nonneg hc'.le (D.costly_nonneg w))).trans h
  apply (mul_lt_mul_iff_left₀ (by positivity : 0 < b * a ^ r)).mp
  linarith only [ha', hw', h']

end PricedChoice

end Rati.SLT.LawFamily
