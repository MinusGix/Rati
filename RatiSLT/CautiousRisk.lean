/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ActionStability
import Rati.Learning.CautiousChoice
import RatiSLT.GapEstimate

/-! # Approaching the loss of always taking the safe action

When the positive stake is bounded above, bounded error in
estimating the gap gives a uniform strict improvement over
that bound, even with unbounded growth of the opposite stakes.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments BinaryDecision
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y] {u : W → Bool → ℝ}
    {b e : ℝ} {z : Y → ℝ}

theorem worstRisk_le_cautious [Nonempty (ProbabilityMeasure W)] (P : LawFamily W Y)
    (hl : BoundedLoss (actionRegret u)) (hb : 0 < b) (he : 0 ≤ e)
    (hu : ∀ w, payoffGap u true false w ≤ b)
    (hz : ∀ w, (P.law w).expect (fun y => |z y - payoffGap u true false w|) ≤ e) :
    P.worstRisk (actionRegret u) ≤ b - b * (b / (b + 3 * e)) / 2 := by
  let d (y : Y) := Choice.draw false true (cautious b e (z y)) (cautious_mem hb he _)
  refine ciSup_le fun π => P.optimalRisk_le_rule (d := d) hl fun w => ?_
  simp only [d, binary_mixed_loss]
  exact cautious_bound (P.law w) hb he (hu w) (hz w)

theorem error_diverges_of_full_risk {A : ℕ → Type*} [∀ i, Fintype (A i)]
    [Nonempty (ProbabilityMeasure W)] {P : ∀ i, LawFamily W (A i)}
    {U : ℕ → W → Bool → ℝ} {E : ℕ → ℝ}
    (hl : ∀ n, BoundedLoss (actionRegret (U n))) (hb : 0 < b)
    (hu : ∀ᶠ n in atTop, ∀ w, payoffGap (U n) true false w ≤ b)
    (hz : ∀ᶠ n in atTop, ∃ z : A n → ℝ, ∀ w,
      ((P n).law w).expect (fun y => |z y - payoffGap (U n) true false w|) ≤ E n)
    (h : Tendsto (fun n => (P n).worstRisk (actionRegret (U n))) atTop (𝓝 b)) :
    Tendsto E atTop atTop := by
  apply tendsto_atTop.2
  intro r
  have hm : 0 ≤ max 0 r := le_max_left _ _
  have hv : b - b * (b / (b + 3 * max 0 r)) / 2 < b :=
    sub_lt_self _ (by positivity)
  filter_upwards [hu, hz, h.eventually (lt_mem_nhds hv)] with n hn he hn'
  by_contra! hh
  obtain ⟨z, h'⟩ := he
  exact (not_lt.mpr ((P n).worstRisk_le_cautious (z := z) (hl n) hb hm hn
    (fun w => (h' w).trans (hh.le.trans (le_max_right _ _))))) hn'

end Rati.SLT.LawFamily
