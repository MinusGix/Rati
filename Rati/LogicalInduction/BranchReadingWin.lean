/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchReading
import Rati.LogicalInduction.BranchScheduled

/-!
# Winning from intermittent one-sided readings

A meter need only reveal the appropriate side of the transaction price
on arbitrarily late dates. Select such dates at least three steps apart.
Each completed trade earns at least a twelfth in all remaining worlds,
with no bound at all on the intermediate readings.
-/

namespace Rati.LogicalInduction.Branching.Display.Reading

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {M : ℕ → R → R} {a : ℕ → ℕ}

omit [IsStrictOrderedRing R] in
/-- The weak lower bound in the sell case also covers a tie. -/
theorem openings (ha : StrictMono a) (read : ∀ k, Reads M (a k)) (P : Market Unit R) :
    Scheduled.Openings (fun _ => 1 / 2) a (tape M P) P := by
  intro k
  have h := read k (Scheduled.path a (tape M P)) (P (a k) ())
  rw [SideBound, Scheduled.opening ha, tape, one_div, inv_mul_eq_div]
  split at h
  · rwa [decide_eq_true ‹_›, ite_eq_left rfl]
  · rwa [decide_eq_false ‹_›, ite_eq_right Bool.false_ne_true]

private theorem half_gap (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (i : ℕ) : gap (fun _ => (1 / 2 : R)) i = 1 / 6 := by
  rw [gap, max_eq_right (by norm_num)]
  norm_num

theorem half_schedule (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] (apart : ∀ k, a k + 3 ≤ a (k + 1)) :
    Schedule (fun _ => (1 / 2 : R)) a := by
  refine ⟨strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro k
    have := apart k
    omega
  · intro k
    have := apart k
    have wait : 3 ≤ a (k + 1) - a k := by omega
    have le := pow_le_pow_of_le_one (by norm_num : (0 : R) ≤ 1 / 4) (by norm_num) wait
    rw [half_gap]
    linarith
  · intro B
    obtain ⟨k, hk⟩ := exists_nat_gt (6 * B)
    refine ⟨k, ?_⟩
    simp only [half_gap, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith

omit [IsStrictOrderedRing R] in
/-- Choose all opening dates independently of the realized tape. -/
theorem spaced (h : ∀ n, ∃ i ≥ n, Reads M i) :
    ∃ a : ℕ → ℕ, (∀ k, a k + 3 ≤ a (k + 1)) ∧ ∀ k, Reads M (a k) := by
  choose next ok using h
  let a : ℕ → ℕ := Nat.rec (next 0) (fun _ i => next (i + 3))
  refine ⟨a, fun k => (ok (a k + 3)).1, ?_⟩
  rintro (_ | k)
  · exact (ok 0).2
  · exact (ok (a k + 3)).2

/-- Sparse one-sided precision suffices for a causal exploit against
every underlying price sequence. -/
theorem wins_of_often [Archimedean R] (h : ∀ n, ∃ i ≥ n, Reads M i) : Wins M := by
  obtain ⟨a, apart, read⟩ := spaced h
  have ok := half_schedule R apart
  exact ⟨Scheduled.path a, Scheduled.orders a, Scheduled.path_causal a, Scheduled.orders_causal a,
    fun P => Scheduled.Openings.exploit ok (openings ok.1 read P)⟩

end Rati.LogicalInduction.Branching.Display.Reading
