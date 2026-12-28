/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.FrequencyTail
import Rati.Learning.SampleRule

/-!
# From a local decision to finite sample accuracy
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {E A : Type*} [Fintype E] {N : ℕ}

def errorBound (E : Type*) [Fintype E] (N : ℕ) (r : ℝ) :=
  Fintype.card E * (2 * Real.exp (-N * r^2 / 4))

theorem errorBound_tendsto (E : Type*) [Fintype E] {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N => errorBound E N r) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => -(N : ℝ) * r^2 / 4) atTop atBot := by
    simp_rw [neg_mul]
    exact (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hr))).atBot_div_const
        (by norm_num)
  simpa [errorBound] using ((Real.tendsto_exp_atBot.comp ht).const_mul 2).const_mul
    (Fintype.card E : ℝ)

/-- If empirical accuracy guarantees conditional success at least
`1 / m`, the total success loses at most the empirical tail on that
scale. No support assumption is needed. -/
theorem Rule.accuracy_on_support [NeZero N] (C : Rule (Fin N → E) A) (p : ProbDist E ℝ)
    (a : A) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {m : ℕ}
    (h : ∀ w, (p.iid N) w ≠ 0 → dist (ProbDist.empirical w).prob p.prob < r → 1 ≤ m * C.prob w a) :
    1 - errorBound E N r ≤ m * C.response p.prob a := by
  classical
  apply le_trans (sub_le_sub_left (p.empirical_tail N hr) 1)
  unfold ProbDist.chance
  rw [C.response_eq,← ProbDist.expect_const_mul,
    ← (p.iid N).expect_const (1 : ℝ),← ProbDist.expect_sub]
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : (p.iid N) w = 0
  · rw [hw,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ ((p.iid N).nonneg w)
  simp only [ProbDist.expect_const]
  split
  · rw [sub_self]
    exact mul_nonneg (by positivity) (C.nonneg w a)
  rw [sub_zero]
  exact h w hw (lt_of_not_ge (by assumption))

theorem Rule.accuracy [NeZero N] (C : Rule (Fin N → E) A) (p : ProbDist E ℝ)
    (a : A) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {m : ℕ}
    (h : ∀ w, dist (ProbDist.empirical w).prob p.prob < r → 1 ≤ m * C.prob w a) :
    1 - errorBound E N r ≤ m * C.response p.prob a :=
  C.accuracy_on_support p a hr fun w _ => h w

end Rati.Learning.Classification
