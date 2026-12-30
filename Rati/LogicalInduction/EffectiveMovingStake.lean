/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMoving

/-!
# Preserving unbounded marks under causal reductions of the stake

A finite budget permits an allowance that grows arbitrarily large
while the cost of the allowances remains finite. Keep the same stake
until the previous marks exceed the new allowance. Then choose a smaller
positive stake which fits. If the resulting marks stayed bounded, the
allowance would eventually prevent all further reductions. The remaining
fixed positive stake would still witness unbounded marks.
-/

namespace Rati.LogicalInduction.Universal.Effective.Moving

open Finset

variable {World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Each selected tail adds one unit of allowance on all subsequent
dates at a cost of at most `2⁻ʲ` for the j-th tail. -/
theorem slow_growth [Archimedean R] {a : ℕ → R} (cost : FiniteCost a) :
    ∃ g : ℕ → R, (∀ n, 1 ≤ g n) ∧ (∀ B : R, ∃ m, ∀ n ≥ m, B ≤ g n) ∧
      FiniteCost (fun n => a n * g n) := by
  obtain ⟨nn, C, cap⟩ := cost
  choose start _ tail using fun j : ℕ =>
    quiet_tail nn cap 0 (show (0 : R) < (1 / 2) ^ j by positivity)
  let g (n : ℕ) := 1 + ∑ j ∈ range n, if start j ≤ n then (1 : R) else 0
  have nonneg (n j : ℕ) : 0 ≤ (if start j ≤ n then (1 : R) else 0) := by
    split <;> simp
  have one (n : ℕ) : 1 ≤ g n :=
    le_add_of_nonneg_right (sum_nonneg fun j _ => nonneg n j)
  refine ⟨g, one, ?_, fun n => mul_nonneg (nn n) (zero_le_one.trans (one n)), C + 2, ?_⟩
  · intro B
    obtain ⟨m, big⟩ := exists_nat_gt B
    refine ⟨max m ((range m).sup start), fun n hn => ?_⟩
    obtain ⟨mn, ready⟩ := max_le_iff.mp hn
    have first : (∑ j ∈ range m, if start j ≤ n then (1 : R) else 0) = m := by
      calc
        _ = ∑ _j ∈ range m, (1 : R) := sum_congr rfl fun _ hj =>
          ite_eq_left ((le_sup (f := start) hj).trans ready)
        _ = m := by simp
    refine big.le.trans (first.symm.trans_le ?_)
    exact (sum_le_sum_of_subset_of_nonneg (range_mono mn)
      fun j _ _ => nonneg n j).trans (le_add_of_nonneg_left zero_le_one)
  intro n
  have row (i : ℕ) (hi : i ∈ range n) :
      a i * g i ≤ a i + ∑ j ∈ range n, if start j ≤ i then a i else 0 := by
    simp only [g, mul_add, mul_one, mul_sum, mul_ite, mul_zero]
    refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
      (range_mono (mem_range.mp hi).le) fun _ _ _ => ?_)
    split
    · exact nn i
    exact le_rfl
  have column (j : ℕ) :
      (∑ i ∈ range n, if start j ≤ i then a i else 0) ≤ (1 / 2 : R) ^ j := by
    have eq : (range n).filter (fun i => start j ≤ i) = Ico (start j) n := by
      ext
      simp [and_comm]
    rw [← sum_filter, eq]
    rcases le_total (start j) n with le | le
    · exact tail j _ le_rfl n le
    rw [Ico_eq_empty_of_le le, sum_empty]
    positivity
  have geom (k : ℕ) : (∑ j ∈ range k, (1 / 2 : R) ^ j) ≤ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ']
      simp_rw [pow_succ, ← sum_mul]
      linarith
  apply (sum_le_sum row).trans
  rw [sum_add_distrib, sum_comm]
  exact add_le_add (cap n) ((sum_le_sum fun j _ => column j).trans (geom n))

/-- A strict reduction is needed only when the current stake breaches
the allowance. Leave the stake unchanged on unbounded input rows. -/
private theorem update (s : Set World) (p : R) (y : World → R) {u : R} (pos : 0 < u) :
    ∃ q : R, q ≤ p ∧ (0 < p → 0 < q) ∧
      ((∀ w ∈ s, p * (1 + y w) ≤ u) → q = p) ∧
      (0 < p → (∃ B, ∀ w ∈ s, y w ≤ B) → ∀ w ∈ s, q * (1 + y w) ≤ u) := by
  by_cases cut : 0 < p ∧ (∃ B, ∀ w ∈ s, y w ≤ B) ∧ ¬ (∀ w ∈ s, p * (1 + y w) ≤ u)
  · obtain ⟨hp, ⟨B, bound⟩, high⟩ := cut
    have den : 0 < 1 + |B| := by positivity
    let q := min p (u / (1 + |B|))
    have hq : 0 < q := lt_min hp (div_pos pos den)
    refine ⟨q, min_le_left .., fun _ => hq, fun ok => (high ok).elim, fun _ _ w hw => ?_⟩
    have le : 1 + y w ≤ 1 + |B| := add_le_add le_rfl ((bound w hw).trans (le_abs_self _))
    exact (mul_le_mul_of_nonneg_left le hq.le).trans ((le_div_iff₀ den).mp (min_le_right ..))
  exact ⟨p, le_rfl, id, fun _ => rfl,
    fun hp bounded => Classical.byContradiction fun bad => cut ⟨hp, bounded, bad⟩⟩

private theorem preserve {W : WorldStream World} {x : ℕ → World → R} {f g : ℕ → R}
    (unit : ∀ n, 0 < f n ∧ f n ≤ 1) (down : Antitone f)
    (grows : ∀ B : R, ∃ m, ∀ n ≥ m, B ≤ g n)
    (hold : ∀ n, (∀ w ∈ W.atDay n, f n * (1 + x n w) ≤ g (n + 1)) → f (n + 1) = f n)
    (big : ∀ B, ∃ n, ∃ w ∈ W.atDay n, B < x n w) :
    ∀ B, ∃ n, ∃ w ∈ W.atDay n, B < f n * x n w := by
  intro B
  by_contra! bound
  obtain ⟨m, late⟩ := grows (1 + B)
  have stable (n : ℕ) (hn : m ≤ n) : f (n + 1) = f n := by
    apply hold
    intro w hw
    rw [mul_add, mul_one]
    exact (add_le_add (unit n).2 (bound n w hw)).trans (late _ (Nat.le_succ_of_le hn))
  have floor (n : ℕ) : f m ≤ f n := by
    rcases le_total n m with le | le
    · exact down le
    induction n, le using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans_eq (stable n hn).symm
  obtain ⟨n, w, hw, gain⟩ := big (max 0 (B / f m))
  obtain ⟨positive, high⟩ := max_lt_iff.mp gain
  have hit := (div_lt_iff₀ (unit m).1).mp high
  rw [mul_comm] at hit
  exact (bound n w hw).not_gt (hit.trans_le (mul_le_mul_of_nonneg_right (floor n) positive.le))

/-- A single budget works uniformly over all inputs with each row
bounded above. The causal stake remains positive and preserves unbounded
gains even on the other inputs. -/
theorem stake_budget [Archimedean R] (W : WorldStream World) {a : ℕ → R}
    (cost : FiniteCost a) :
    ∃ d : ℕ → R, FiniteCost d ∧ ∃ F : (ℕ → World → R) → ℕ → R,
      (∀ x y n, (∀ i < n, x i = y i) → F x n = F y n) ∧
      ∀ x, (∀ n, 0 < F x n ∧ F x n ≤ 1) ∧ Antitone (F x) ∧
        ((∀ n, ∃ B, ∀ w ∈ W.atDay n, x n w ≤ B) →
          ∀ n w, w ∈ W.atDay n →
            a n * F x n * (1 + (if n = 0 then 0 else x (n - 1) w)) ≤ d n) ∧
        ((∀ B, ∃ n, ∃ w ∈ W.atDay n, B < x n w) →
          ∀ B, ∃ n, ∃ w ∈ W.atDay n, B < F x n * x n w) := by
  obtain ⟨g, one, grows, total⟩ := slow_growth cost
  choose step lower pos stay fit using fun n p y =>
    update (W.atDay n) p y (zero_lt_one.trans_le (one (n + 1)))
  let F (x : ℕ → World → R) : ℕ → R := Nat.rec 1 fun n p => step n p (x n)
  have succ (x : ℕ → World → R) (n : ℕ) : F x (n + 1) = step n (F x n) (x n) := rfl
  refine ⟨_, total, F, ?_, fun x => ?_⟩
  · intro x y n eq
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [succ, succ, ih (fun i hi => eq i (Nat.lt_succ_of_lt hi)), eq n (Nat.lt_succ_self n)]
  have down : Antitone (F x) := antitone_nat_of_succ_le fun n => lower n (F x n) (x n)
  have unit (n : ℕ) : 0 < F x n ∧ F x n ≤ 1 := by
    refine ⟨?_, down (Nat.zero_le n)⟩
    induction n with
    | zero => exact zero_lt_one
    | succ n ih => exact pos n (F x n) (x n) ih
  refine ⟨unit, down, ?_, preserve unit down grows (fun n => stay n (F x n) (x n))⟩
  intro bounded n w hw
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (cost.1 n)
  cases n with
  | zero =>
    simp only [ite_true, add_zero, mul_one]
    exact (unit 0).2.trans (one 0)
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact fit n (F x n) (x n) (unit n).1 (bounded n) w (W.anti (Nat.le_succ n) hw)

/-- Rational stakes depending only on the strictly preceding rows. -/
theorem stake_exists (W : WorldStream World) {a : ℕ → ℚ} (cost : FiniteCost a) :
    ∃ F : (ℕ → World → ℚ) → ℕ → ℚ,
      (∀ x y n, (∀ i < n, x i = y i) → F x n = F y n) ∧
      ∀ x, (∀ n, ∃ B, ∀ w ∈ W.atDay n, x n w ≤ B) →
        (∀ n, 0 < F x n ∧ F x n ≤ 1) ∧ Antitone (F x) ∧
        (∃ d : ℕ → ℚ, FiniteCost d ∧ ∀ n w, w ∈ W.atDay n →
          a n * F x n * (1 + (if n = 0 then 0 else x (n - 1) w)) ≤ d n) ∧
        ((∀ B, ∃ n, ∃ w ∈ W.atDay n, B < x n w) →
          ∀ B, ∃ n, ∃ w ∈ W.atDay n, B < F x n * x n w) := by
  obtain ⟨d, total, F, causal, spec⟩ := stake_budget W cost
  refine ⟨F, causal, fun x bounded => ?_⟩
  obtain ⟨unit, down, fit, big⟩ := spec x
  exact ⟨unit, down, ⟨d, total, fit bounded⟩, big⟩

end Rati.LogicalInduction.Universal.Effective.Moving
