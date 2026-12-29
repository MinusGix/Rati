/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.BinaryFeedback
import Rati.Learning.EmpiricalFrequency

/-!
# A packing bound for noisy binary transmissions

For separated targets, sum the squared success probabilities.
Even if each sender sees all previous outputs, the sum cannot
exceed the exponential of the total strength.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

variable {Y W D : Type*} [Fintype Y] [Fintype W] {N : ℕ} {K : Fin N → Channel Bool Y ℝ}

theorem Feedback.event {p : ProbDist (Fin N → Y) ℝ} (h : Feedback K p)
    (A : (Fin N → Y) → Prop) :
    p.chance A ^ 2 ≤ (baseline K).chance A * Real.exp (total K) := by
  classical
  obtain ⟨f, e, b⟩ := h.moment
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (ProbDist.chance_nonneg _ _))
  unfold ProbDist.chance ProbDist.expect
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => mul_nonneg ((baseline K).nonneg _) (by dsimp only; split <;> norm_num)
  · exact fun x _ => mul_nonneg ((baseline K).nonneg _) (sq_nonneg _)
  intro w _
  rw [e]
  dsimp only
  split <;> exact le_of_eq (by ring)

theorem event_bound (p : ProbDist W ℝ) {g : W → ProbDist (Fin N → Y) ℝ}
    (h : ∀ w, Feedback K (g w)) (A : (Fin N → Y) → Prop) :
    (p.bind g).chance A ^ 2 ≤ (baseline K).chance A * Real.exp (total K) := by
  have a : (p.bind g).chance A = p.expect (fun w => (g w).chance A) := ProbDist.expect_bind _ _ _
  rw [a]
  calc
    _ ≤ p.expect (fun w => (g w).chance A ^ 2) * ∑ w, p w := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun w _ => mul_nonneg (p.nonneg _) (sq_nonneg _)
      · exact fun w _ => p.nonneg _
      exact fun w _ => le_of_eq (by ring)
    _ ≤ _ := by
      rw [p.sum_eq_one, mul_one, ← p.expect_const ((baseline K).chance A * _)]
      exact p.expect_mono fun w => (h w).event A

variable [MetricSpace D] {S : Finset D} {ε : ℝ}

theorem disjoint_balls (p : ProbDist W ℝ) (d : W → D)
    (e : ∀ x y : S, x ≠ y → 2 * ε < dist x.val y.val) :
    ∑ x : S, p.chance (fun w => dist (d w) x.val < ε) ≤ 1 := by
  classical
  unfold ProbDist.chance
  rw [← ProbDist.expect_sum, ← p.expect_const 1]
  apply p.expect_mono
  intro w
  by_cases h : ∃ x : S, dist (d w) x.val < ε
  · obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single x]
    · simp [hx]
    · intro y _ ne
      have he := e y x ne
      rw [dist_comm (d w) x.val] at hx
      have hu : ¬ dist (d w) y.val < ε := by
        linarith only [dist_triangle_left y.val x.val (d w), hx, he,
          dist_comm (d w) y.val, dist_comm (d w) x.val]
      simp [hu]
    · simp
  push Not at h
  simp [fun x => (h x).not_gt]

/-- The bound allows a different input distribution for each target,
a randomized encoder of the entire input and adaptation to past outputs. -/
theorem packing (p : S → ProbDist W ℝ) {g : W → ProbDist (Fin N → Y) ℝ}
    (h : ∀ w, Feedback K (g w)) (d : (Fin N → Y) → D)
    (e : ∀ x y : S, x ≠ y → 2 * ε < dist x.val y.val) :
    ∑ x : S, ((p x).bind g).chance (fun w => dist (d w) x.val < ε) ^ 2 ≤
      Real.exp (total K) := by
  refine le_trans (Finset.sum_le_sum fun x _ =>
    event_bound (p x) h (fun w => dist (d w) x.val < ε)) ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (disjoint_balls _ _ e)

end Rati.Learning.BinaryLink
