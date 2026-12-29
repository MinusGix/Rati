/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogScoreError

/-! # Bias of the log likelihood ratio in a nearby population

Expand under the sampling law as well as the reference
law. The resulting bound is uniform over the full range
of sampling fractions, including one.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning

variable {A : Type*} [Fintype A] {p q : ProbDist A ℝ} {s v : unitInterval}

theorem mixture_square (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) (v : unitInterval) :
    (mixtureLaw p q v).expect (fun a => mixtureScore p q a ^ 2) ≤ scoreBudget p q :=
  mixture_moment hp q v (f := fun r => r ^ 2) fun _ => le_add_of_nonneg_right (by positivity)

theorem mixture_fourth (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) (v : unitInterval) :
    (mixtureLaw p q v).expect (fun a => mixtureScore p q a ^ 4) ≤ scoreBudget p q :=
  mixture_moment hp q v (f := fun r => r ^ 4) fun _ => le_add_of_nonneg_left (by positivity)

theorem score_third (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) :
    p.expect (fun a => |mixtureScore p q a| ^ 3) ≤ scoreBudget p q := by
  have h := mixture_moment hp q 0 (f := fun r => |r| ^ 3) abs_cube_cost
  rwa [mixtureLaw_zero] at h

theorem mixture_log_bias (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ)
    (v : unitInterval) (hs : s.val ≤ 1 / 2) :
    |(mixtureLaw p q v).expect (logEvidence (mixtureLaw p q) s) -
      p.referenceDistance p q * s.val * (v.val - s.val / 2)| ≤
      4 * scoreBudget p q * s.val ^ 2 * (v.val + s.val) := by
  let r := mixtureScore p q
  let g := fun a => (1 + v.val * r a) * log (1 + s.val * r a) - s.val * r a -
    s.val * (v.val - s.val / 2) * r a ^ 2
  have he : (mixtureLaw p q v).expect (logEvidence (mixtureLaw p q) s) -
      p.referenceDistance p q * s.val * (v.val - s.val / 2) = p.expect g := by
    rw [mixtureLaw_expect hp]
    simp only [g, r, mixtureLog_eq hp, ProbDist.expect_sub, ProbDist.expect_const_mul,
      mixtureScore_mean hp, mixtureScore_second hp]
    ring
  rw [he]
  have hh := p.expect_mono fun a => score_cell_error s.property.1 v.property.1
    (score_half hp q hs a)
  rw [ProbDist.expect_const_mul] at hh
  refine (p.abs_expect_le g).trans (hh.trans ?_)
  have ht := s.property.1
  have hu := v.property.1
  exact (mul_le_mul_of_nonneg_left (score_third hp q)
    (show 0 ≤ 4 * s.val ^ 2 * (v.val + s.val) by positivity)).trans_eq (by ring)

end Rati.SLT.Switch
