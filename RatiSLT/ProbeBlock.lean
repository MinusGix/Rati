/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeCrossing

/-! # Restricting bets to an interval of information

The decision to include a probe is made at the parent node.
Consequently the clock can overshoot a boundary by at most one,
even when each waiting time depends on the observed actions.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}

def block (H : ProbePlan) (l r : ℝ) : ProbePlan :=
  ⟨fun n a => if l ≤ H.clock n a ∧ H.clock n a < r then H.pick n a else 0⟩

theorem Bounded.block (hb : H.Bounded) (l r : ℝ) : (H.block l r).Bounded := by
  intro n a
  unfold ProbePlan.block
  dsimp only
  split
  · exact hb n a
  simp

theorem info_follow (H : ProbePlan) (a : Row n) (b : Bool) :
    H.info (n + 1) (follow a b) = H.info n a + H.pick n a ^ 2 := by
  have he := H.clock_follow a b
  unfold clock at he
  linarith only [he]

theorem block_pick (H : ProbePlan) (l r : ℝ) (a : Row n) :
    (H.block l r).pick n a =
      if l ≤ H.clock n a ∧ H.clock n a < r then H.pick n a else 0 := rfl

theorem Bounded.step (hb : H.Bounded) (a : Row n) : H.pick n a ^ 2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hb n a) 2

theorem Bounded.block_upper (hb : H.Bounded) (hl : l < r) (a : Row n) :
    (H.block l r).info n a ≤ r - l + 1 := by
  suffices (H.block l r).info n a ≤ max 0 (min (H.clock n a) (r + 1) - l) by
    exact this.trans (max_le (by linarith only [hl])
      (by linarith only [min_le_right (H.clock n a) (r + 1)]))
  induction n with
  | zero =>
    simpa only [info, strength, Finset.univ_eq_empty, Finset.sum_empty] using
      le_max_left (0 : ℝ) (min (H.clock 0 a) (r + 1) - l)
  | succ n ih =>
    obtain ⟨⟨b, a⟩, rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => Bool)).surjective a
    change (H.block l r).info (n + 1) (follow a b) ≤
      max 0 (min (H.clock (n + 1) (follow a b)) (r + 1) - l)
    rw [info_follow, block_pick, clock_follow]
    split
    · next h =>
      have hh := (ih a).trans (max_le (sub_nonneg.mpr h.1) (sub_le_sub
        (min_le_left _ _) le_rfl))
      rw [min_eq_left (by linarith only [h.2, hb.step a])]
      exact le_trans (by linarith only [hh]) (le_max_right 0
        (H.clock n a + H.pick n a ^ 2 - l))
    · rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      exact (ih a).trans (max_le_max le_rfl (sub_le_sub
        (min_le_min (le_add_of_nonneg_right (sq_nonneg _)) le_rfl) le_rfl))

/-- The first observation count at or beyond a specified clock value. -/
def Hit (t : ℕ → ℝ) (l : ℝ) (i : ℕ) := l ≤ t i ∧ ∀ m < i, t m < l

theorem exists_hit {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (l : ℝ) :
    ∃ i, Hit t l i := by
  have he := (ht.eventually (eventually_ge_atTop l)).exists
  exact ⟨Nat.find he, Nat.find_spec he, fun m hm => lt_of_not_ge (Nat.find_min he hm)⟩

theorem Hit.before {t : ℕ → ℝ} (hi : Hit t l i) (hm : Monotone t) (n : ℕ) :
    t n < l ↔ n < i :=
  ⟨fun h => lt_of_not_ge fun hn => h.not_ge (hi.1.trans (hm hn)), hi.2 n⟩

theorem Bounded.overshoot (hb : H.Bounded) (hl : 2 ≤ l)
    (hi : Hit (fun n => H.timePath X n ω) l i) : H.timePath X i ω ≤ l + 1 := by
  cases i with
  | zero =>
    simpa only [timePath, clock, info, strength, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero] using (show 2 ≤ l + 1 by linarith only [hl])
  | succ i =>
    rw [time_succ]
    exact add_le_add (hi.2 i (Nat.lt_succ_self _)).le (hb.step _)

private theorem clip {x y : ℕ → ℝ} (hij : i ≤ j) (hy : y 0 = 0)
    (hs : ∀ m, y (m + 1) = y m + if i ≤ m ∧ m < j then x (m + 1) - x m else 0)
    (n : ℕ) : y n = x (max i (min n j)) - x i := by
  suffices y n = x (min n j) - x (min n i) by
    rcases le_total n i with h | h
    · simpa only [min_eq_left (h.trans hij), min_eq_left h, max_eq_left h, sub_self] using this
    simpa only [max_eq_right (le_min h hij), min_eq_right h] using this
  induction n with
  | zero => simp only [hy, Nat.zero_min, sub_self]
  | succ m ih =>
    rw [hs, ih]
    rcases lt_or_ge m i with h | h
    · rw [ite_eq_right (fun h' => h.not_ge h'.1), add_zero, min_eq_left (h.le.trans hij),
        min_eq_left h.le, min_eq_left (Nat.le_trans h hij), min_eq_left h, sub_self, sub_self]
    rw [min_eq_right h, min_eq_right (Nat.le_succ_of_le h)]
    rcases lt_or_ge m j with h' | h'
    · rw [ite_eq_left ⟨h, h'⟩, min_eq_left h'.le, min_eq_left h']
      ring
    rw [ite_eq_right (fun h'' => h'.not_gt h''.2), min_eq_right h',
      min_eq_right (Nat.le_succ_of_le h'), add_zero]

/-- Prefix values before entry, during the block and after exit. -/
theorem block_prefix (hr : l < r) (hi : Hit (fun n => H.timePath X n ω) l i)
    (hj : Hit (fun n => H.timePath X n ω) r j) (n : ℕ) :
    let m := max i (min n j)
    (H.block l r).info n (history X n ω) = H.timePath X m ω - H.timePath X i ω ∧
    (H.block l r).scorePath 0 X n ω = H.scorePath 0 X m ω - H.scorePath 0 X i ω := by
  dsimp only
  have hm := H.time_mono X ω
  have hij : i ≤ j := le_of_not_gt fun h => (hi.2 j h).not_ge (hr.le.trans hj.1)
  have he (m) : (l ≤ H.clock m (history X m ω) ∧ H.clock m (history X m ω) < r) ↔
      i ≤ m ∧ m < j :=
    and_congr (not_lt.symm.trans ((hi.before hm m).not.trans not_lt)) (hj.before hm m)
  constructor
  · refine clip (x := fun m => H.timePath X m ω)
      (y := fun m => (H.block l r).info m (history X m ω)) hij ?_ ?_ n
    · simp [info, strength]
    intro m
    simp only [history_succ, info_follow, block_pick, he, time_succ]
    split <;> ring
  refine clip (x := fun m => H.scorePath 0 X m ω)
    (y := fun m => (H.block l r).scorePath 0 X m ω) hij ?_ ?_ n
  · simp [scorePath, residual, score]
  intro m
  simp only [score_succ, block_pick, he]
  split
  · ring
  simp [scoreTerm]

theorem block_values (hr : l < r) (hi : Hit (fun n => H.timePath X n ω) l i)
    (hj : Hit (fun n => H.timePath X n ω) r j) (hn : j ≤ n) :
    (H.block l r).info n (history X n ω) = H.timePath X j ω - H.timePath X i ω ∧
    (H.block l r).scorePath 0 X n ω = H.scorePath 0 X j ω - H.scorePath 0 X i ω := by
  have hij : i ≤ j := le_of_not_gt fun h => (hi.2 j h).not_ge (hr.le.trans hj.1)
  simpa only [min_eq_right hn, max_eq_right hij] using block_prefix hr hi hj n

end Rati.SLT.DiscountProbe.ProbePlan
