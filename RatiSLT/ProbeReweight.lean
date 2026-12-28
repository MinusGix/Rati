/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeCutoff

/-! # Reweighting the action record to a different signal -/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {d : ι → ℝ} {Y : ι → Ω → Bool}
  {u v B : ℝ}

theorem IsProbeSample.reweight (h : IsProbeSample P d u Y)
    (v : ℝ) (g : (ι → Bool) → ℝ) :
    (∫ ω, g (fun i => Y i ω) * (likelihood d (fun i => Y i ω) v /
      likelihood d (fun i => Y i ω) u) ∂P) = (probeChannel d v).expect g := by
  rw [h.integral_joint (fun a => g a * (likelihood d a v / likelihood d a u))]
  unfold ProbDist.expect
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [probeChannel_apply, probeChannel_apply, mul_left_comm,
    mul_div_cancel₀ _ (likelihood_pos d a u).ne', mul_comm]

omit [DecidableEq ι] in
theorem IsProbeSample.ratio_tail (h : IsProbeSample P d u Y)
    (v : ℝ) (hb : 0 < B) {G : Set Ω} (hG : MeasurableSet G)
    (hg : ∀ ω ∈ G, B * (2 + strength d) ≤ score d v (fun i => Y i ω) ^ 2) :
    (∫ ω in G, likelihood d (fun i => Y i ω) v / likelihood d (fun i => Y i ω) u ∂P)
      ≤ B⁻¹ := by
  classical
  let F := fun a => likelihood d a v / likelihood d a u
  let g := fun a => score d v a ^ 2 * F a
  let X := fun ω i => Y i ω
  have hi (f : (ι → Bool) → ℝ) : Integrable (fun ω => f (X ω)) P :=
    h.joint_law.integrable_comp_of_integrable (g := f) Integrable.of_finite
  have hp (a) : 0 < F a := div_pos (likelihood_pos _ _ _) (likelihood_pos _ _ _)
  have ht : 0 < 2 + strength d := add_pos_of_pos_of_nonneg zero_lt_two (strength_nonneg d)
  have hu : (∫ ω, g (X ω) ∂P) ≤ strength d := by
    unfold g F X
    rw [h.reweight v (fun a => score d v a ^ 2), score_square_mean]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
  rw [← mul_le_mul_iff_right₀ (mul_pos hb ht), ← integral_const_mul]
  refine (integral_mono_ae ((hi F).restrict.const_mul _) (hi g).restrict ?_).trans ?_
  · filter_upwards [ae_restrict_mem hG] with ω hω
    exact mul_le_mul_of_nonneg_right (hg ω hω) (hp _).le
  refine (setIntegral_le_integral (hi g) (ae_of_all _ fun ω =>
    mul_nonneg (sq_nonneg _) (hp _).le)).trans (hu.trans ?_)
  rw [mul_right_comm, mul_inv_cancel₀ hb.ne', one_mul]
  exact le_add_of_nonneg_left zero_le_two

end Rati.SLT.DiscountProbe
