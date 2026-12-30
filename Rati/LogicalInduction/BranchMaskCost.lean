/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchMask

/-!
# When clipping costs little

A small gap can cost anything only if the following run starts with a
switch. A return toward the preceding bit by date `j` limits how far the
ideal quote can have drifted in the opposite direction. This forces
separation between active dates. Large gaps can be charged separately.
-/

namespace Rati.LogicalInduction.Branching.Display.Mask

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S T : ℕ → R} {D : Rule R} {F : (ℕ → R) → Path} {P : Market Unit R}
  {x y : Path} {L i j n : ℕ} {w : R} {δ : ℕ → R} {a : ℕ → ℕ} {s : Set ℕ}
  {r c g v e : R} {b : Bool}

private theorem shrink (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : Path) (le : i ≤ j) : radius R j ≤ radius R i :=
  by linarith [(abs_nonneg _).trans (centers R x le)]

/-- One move in the displayed direction by date `j` keeps the ideal
quote away from the opposite extreme by at least `2 rⱼ / 3`. -/
theorem distance (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {t : ℕ} (lo : i ≤ t) (hi : t ≤ j) (hit : x t = echo x i) :
    2/3 * (radius R j - radius R i) ≤ displacement R x i := by
  let h := i+(i+1)
  change _ ≤ orient (echo x i) (center R x h - center R x i)
  rcases le_or_gt h t with done | before
  · have far := shrink R x (done.trans hi)
    have a := abs_le.mp (centers R x (show i ≤ h by unfold h; omega))
    unfold orient
    split <;> linarith [a.1, a.2]
  have left := abs_le.mp (centers R x lo)
  have right := abs_le.mp (centers R x (show t+1 ≤ h from before))
  have step : center R x (t+1) =
      center R x t + if x t then radius R t / 2 else -(radius R t / 2) := rfl
  rw [radius_succ, step, hit] at right
  have far := shrink R x hi
  have pr := radius_pos R t
  have ph := radius_pos R h
  cases eq : echo x i <;> simp only [eq, orient, Bool.false_eq_true, ↓reduceIte] at right ⊢ <;>
    linarith [left.1, left.2, right.1, right.2]

/-- Active dates with gap below one third must be switches. -/
theorem switch (h : i ∈ active δ x) (low : gap δ i < 1 / 3) : x i ≠ echo x i := by
  intro eq
  have d := distance R le_rfl le_rfl eq
  change displacement R x i < (2 * gap δ i - 2/3) * radius R i at h
  linarith [mul_lt_mul_of_pos_right low (radius_pos R i)]

private theorem returned (lt : i < j) (changed : x j ≠ echo x j) :
    ∃ t, i ≤ t ∧ t ≤ j ∧ x t = echo x i := by
  cases j with
  | zero => omega
  | succ j =>
    by_cases h : x (j+1) = echo x i
    · exact ⟨_, lt.le, le_rfl, h⟩
    change x (j+1) ≠ x j at changed
    refine ⟨j, Nat.le_of_lt_succ lt, Nat.le_succ _, ?_⟩
    cases a : x (j+1) <;> cases b : x j <;> cases c : echo x i <;> simp_all

/-- Small corrections are separated by the very waiting time that would
be needed to profit from a discrepancy of the same size. -/
theorem separated_small (δ : ℕ → R) (x : Path) :
    Separated δ {i | i ∈ active δ x ∧ gap δ i < 1 / 3} := by
  rintro i ⟨start, _⟩ j ⟨stop, low⟩ lt
  obtain ⟨t, hit, endAt, eq⟩ := returned lt (switch stop low)
  have d := distance R hit endAt eq
  have eqr : radius R j = (1/4 : R)^(j-i) * radius R i := by
    unfold radius
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel lt.le]
  rw [eqr] at d
  change displacement R x i < (2 * gap δ i - 2/3) * radius R i at start
  apply lt_of_mul_lt_mul_right _ (radius_pos R i).le
  linarith

theorem separated_large (δ : ℕ → R) : Separated δ {i | 1/3 ≤ gap δ i} := by
  intro i hi j _ lt
  have h := pow_lt_one₀ (by norm_num : (0:R) ≤ 1/4) (by norm_num)
    (show j-i ≠ 0 by omega)
  exact lt_of_lt_of_le (by linarith : (1/3:R) * (1/4:R)^(j-i) < 1/3) hi

/-- Total relative perturbation is bounded if every separated selection
has bounded mass. -/
theorem cost (finite : FiniteGaps δ) (x : Path) :
    FiniteCost ((active δ x).indicator (gap δ)) := by
  classical
  obtain ⟨A, a⟩ := finite _ (separated_small δ x)
  obtain ⟨B, b⟩ := finite _ (separated_large δ)
  refine ⟨Set.indicator_nonneg (fun i _ => gap_nonneg δ i), A+B, fun n => ?_⟩
  apply le_trans _ (add_le_add (a n) (b n))
  rw [mass, mass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Set.indicator, Set.mem_ofPred_eq]
  split_ifs <;> first | linarith [gap_nonneg δ i] | grind

/-- The same online display, fixed before the response is known,
conceals a safe market along every path. -/
theorem hides [Archimedean R] (finite : FiniteGaps δ) (x : Path) :
    IsLogicalInductorStream (stream R x) payoff Set.univ (clipped δ x) :=
  (tree R x).safe_of_close (target_safe R x) (cost finite x) (difference δ x)

end Rati.LogicalInduction.Branching.Display.Mask
