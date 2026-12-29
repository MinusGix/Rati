/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SaturatingRisk
import RatiSLTExamples.Irrationality

/-! # A vanishing, saturating discount mismatch in the shaped MDP

At nonnegative input d the normalized mismatch is y d / (1 + y d).
Even with unbounded nonnegative amplitude y the demonstrator's
discount lies in (1/4, 1/2]. The hidden reward coefficient x
determines the signed immediate reward gap 4x.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {ω : Ω} {H : ProbePlan} {s : Stream}
    {p q x y w z : ℝ} {d : ℕ → ℝ}
variable {α : ℝ}
open Rati.Irrationality

theorem discount_bounds (hy : 0 ≤ y) (hz : 0 ≤ z) :
    discount (mismatch y z) ∈ Ioc (1 / 4 : ℝ) (1 / 2) := by
  obtain ⟨hl, hu⟩ := mismatch_bounds hy hz
  unfold discount
  constructor <;> linarith

theorem mismatch_valid (hy : 0 ≤ y) (hz : 0 ≤ z) : |mismatch y z| ≤ 1 := by
  obtain ⟨hl, hu⟩ := mismatch_bounds hy hz
  rw [abs_of_nonneg hl]
  exact hu.le

theorem discount_limit (y : ℝ) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => discount (mismatch y (d n))) atTop (𝓝 (1 / 2)) := by
  simpa only [discount, zero_div, sub_zero] using
    ((mismatch_tendsto y hd).div_const 4).const_sub (1 / 2)

theorem shaped_policy (x : ℝ) (hy : 0 ≤ y) (n : ℕ) (a : Row n) (b : Bool)
    (hd : 0 ≤ H.pick n a) :
    let m := mismatch y (H.pick n a)
    let h := mismatch_valid hy hd
    (planner m).fixedPointPolicy (planner_lipschitz h) (valid_discount h).2
      (world.pbrs (potential x)) b = (plan H x y).prediction 1 n a := by
  dsimp only
  rw [fixedPointPolicy_eq_choice _ (mismatch_valid hy hd), prediction, mul_one, ← curve_eq]
  rfl

theorem power_discount_limit (ha : 0 < α) (y : ℝ) (s : Stream) :
    Tendsto (fun n => discount (mismatch y ((powerPlan α).inputs coord s n)))
      atTop (𝓝 (1 / 2)) :=
  discount_limit y (power_inputs ha coord s)

theorem immediate_gap (x : ℝ) (s : Bool) :
    (world.pbrs (potential x)).reward s true true -
      (world.pbrs (potential x)).reward s false false = 4 * x := by
  simp only [MDP.pbrs, world, potential, sign]
  norm_num
  ring

theorem gap_recovery (ha : α ∈ Ioc (0 : ℝ) (1 / 4)) (hy : 0 < y) (x : ℝ) :
    ∀ᵐ s ∂(plan (powerPlan α) x y).actionLaw 1, ∀ b, Tendsto
      (fun n => 4 * rewardFit (powerPlan α) n (history coord n s))
      atTop (𝓝 ((world.pbrs (potential x)).reward b true true -
        (world.pbrs (potential x)).reward b false false)) := by
  filter_upwards [reward_recovery ha hy.ne' x] with s hs b
  rw [immediate_gap]
  exact hs.const_mul _

end Rati.SLT.DiscountProbe.Saturating
