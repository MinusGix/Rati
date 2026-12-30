/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalCoordinates

/-!
# A summable error schedule for a path's own revisions

A uniform variation bound over all unit positions has a simultaneous
certificate, one summable sequence of bounds on individual overnight
moves. A nearly maximizing position per day suffices, even when the
least possible bound lies outside the price field.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {f : ℕ → ℕ}

/-- Grouping consecutive charges, including empty and arbitrarily long
groups, preserves bounded totals. -/
theorem FiniteCost.blocks (cost : FiniteCost g) (mono : Monotone f) :
    FiniteCost (fun i => ∑ j ∈ Ico (f i) (f (i + 1)), g j) := by
  obtain ⟨nn, cap, total⟩ := cost
  refine ⟨fun i => sum_nonneg fun j _ => nn j, cap, fun n => ?_⟩
  have eq : (∑ i ∈ range n, ∑ j ∈ Ico (f i) (f (i + 1)), g j) =
      ∑ j ∈ Ico (f 0) (f n), g j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, sum_Ico_consecutive g
        (mono (Nat.zero_le _)) (mono (Nat.le_succ _))]
  rw [eq]
  exact (sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)
    (fun i _ _ => nn i)).trans (total (f n))

/-- Every overnight unit test is bounded by the corresponding charge. -/
theorem variation_of_steps (cost : FiniteCost g)
    (step : NearOn W eval P (fun i => P (i + 1)) m g) : FiniteVariation W eval P := by
  obtain ⟨nn, B, cap⟩ := cost
  refine ⟨m, B, fun n _ _ T width => le_trans (sum_le_sum (g := g) ?_) ?_⟩
  · intro i hi
    have lim := step i (mem_Ico.mp hi).1 _ _ zero_le_one (width i hi)
    rw [mul_one, abs_sub_comm] at lim
    exact lim
  exact (sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)
    (fun i _ _ => nn i)).trans (cap n)

/-- The overnight bounds add over a gap, measured against the spread
at the start of the gap. -/
theorem within_of_steps (step : NearOn W eval P (fun i => P (i + 1)) m g)
    (after : m ≤ i) (le : i ≤ n) :
    Within (W.atDay i) eval (P i) (P n) (∑ j ∈ Ico i n, g j) := by
  intro q d nn width
  rw [abs_sub_comm, ← sum_Ico_sub (fun j => value (P j) q) le, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
  exact (step j (after.trans (mem_Ico.mp hj).1)).symm q d nn
    (width.mono (W.anti (mem_Ico.mp hj).1))

variable [Archimedean R]

/-- A single sequence of overnight error bars suffices for all
portfolio schedules, including the zero-spread positions. -/
theorem FiniteVariation.steps (var : FiniteVariation W eval P)
    (live : ∀ i, (W.atDay i).Nonempty) :
    ∃ m g, FiniteCost g ∧ NearOn W eval P (fun i => P (i + 1)) m g := by
  obtain ⟨m, _, tail⟩ := var.small 0 zero_lt_one
  have coarse (i) (hi : m ≤ i) :
      Within (W.atDay i) eval (P i) (P (i + 1)) 1 := by
    intro q d nn width
    rw [abs_sub_comm, one_mul]
    simpa using (tail.later hi).distance_nonneg (Nat.le_succ i) (live _) nn width
  let e (i : ℕ) := (1 / 2 : R) ^ (i + 1)
  have pick (i : ℕ) : ∃ c q, 0 ≤ c ∧ Spread (W.atDay i) eval q 1 ∧
      (m ≤ i → Within (W.atDay i) eval (P i) (P (i + 1)) c) ∧
      c ≤ |tick P i q| + e i := by
    have pos : 0 < e i := by unfold e; positivity
    by_cases hi : m ≤ i
    · obtain ⟨c, q, nn, _, width, near, price⟩ := (coarse i hi).symm.witness pos
      exact ⟨c, q, nn, width, fun _ => near.symm, price⟩
    exact ⟨0, 0, le_rfl, fun _ _ _ _ => by simp, fun h => (hi h).elim,
      add_nonneg (abs_nonneg _) pos.le⟩
  choose g T nn width step paid using pick
  refine ⟨m, g, FiniteCost.of_tail (m := m) (d := 1 + 1) nn ?_, fun i hi => step i hi⟩
  intro n hn
  have charge : ∑ i ∈ Ico m n, e i ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (t := range (n + 1))
      (fun _ hi => mem_range.mpr ((mem_Ico.mp hi).2.trans (Nat.lt_succ_self _)))
      (fun _ _ _ => by unfold e; positivity)).trans ?_
    unfold e
    rw [Rati.Math.sum_half_pow_succ]
    exact sub_le_self _ (by positivity)
  exact (sum_le_sum (fun i _ => paid i)).trans (by
    rw [sum_add_distrib]
    exact add_le_add (tail n hn (live n) T (fun i _ => width i)) charge)

theorem finiteVariation_iff_steps (live : ∀ i, (W.atDay i).Nonempty) :
    FiniteVariation W eval P ↔ Close W eval P (fun i => P (i + 1)) := by
  refine ⟨fun h => h.steps live, ?_⟩
  rintro ⟨_, _, cost, step⟩
  exact variation_of_steps cost step

end Rati.LogicalInduction.Universal
