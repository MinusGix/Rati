/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchEffective
import Rati.LogicalInduction.BranchWeights

/-!
# Selecting from countably many online price experts

Try pairs of an expert and a natural number budget in order. At date
`n + 1` the expert's new quote reveals its full score for the first
`n + 1` nights. Reject the pair if the budget is exceeded, advancing
by one before publishing the new quote.

On any path admitting a safe expert, the selector settles on the first
pair that passes every prefix. The final expert can depend on the path.
Neither feasibility nor an a priori bound on mistakes is required.
-/

namespace Rati.LogicalInduction.Branching.Selection

open Universal Universal.Interval Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {E F : ℕ → Rule (Unit → R)} {P Q : Market Unit R} {x y : Path} {j k n b : ℕ}

/-- The contribution of night `i` becomes observable on day `i + 1`. -/
def loss (x : Path) (P : Market Unit R) (i : ℕ) :=
  revision P i + |P i () - center R x i|

theorem loss_nonneg (x : Path) (P : Market Unit R) (i : ℕ) : 0 ≤ loss x P i :=
  add_nonneg (revision_nn _ _) (abs_nonneg _)

/-- Include the entire prefix, including dates before the expert was selected. -/
def spent (x : Path) (P : Market Unit R) (n : ℕ) := ∑ i ∈ range n, loss x P i

theorem spent_mono (x : Path) (P : Market Unit R) : Monotone (spent x P) :=
  fun _ _ le => sum_le_sum_of_subset_of_nonneg (range_mono le) fun i _ _ => loss_nonneg x P i

omit [IsStrictOrderedRing R] in
theorem spent_congr (same : Same x y n) (quotes : ∀ i ≤ n, P i = Q i) :
    spent x P n = spent y Q n := by
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [loss, loss, revision, revision, quotes _ lt, quotes _ lt.le,
    center_online R _ _ _ (same.mono lt.le)]

/-- Pair `k` tests expert `(Nat.unpair k).1` at budget `(Nat.unpair k).2`. -/
def index (E : ℕ → Rule (Unit → R)) (x : Path) : ℕ → ℕ :=
  Nat.rec 0 fun n k =>
    let t := Nat.unpair k
    if spent x (E t.1 x) (n + 1) ≤ t.2 then k else k + 1

def market (E : ℕ → Rule (Unit → R)) : Rule (Unit → R) :=
  fun x n => E (Nat.unpair (index E x n)).1 x n

omit [IsStrictOrderedRing R] in
theorem index_succ (E : ℕ → Rule (Unit → R)) (x : Path) (n : ℕ) :
    index E x (n + 1) =
      if spent x (E (Nat.unpair (index E x n)).1 x) (n + 1) ≤ (Nat.unpair (index E x n)).2
      then index E x n else index E x n + 1 := rfl

omit [IsStrictOrderedRing R] in
theorem index_mono (E : ℕ → Rule (Unit → R)) (x : Path) : Monotone (index E x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [index_succ]
  split <;> omega

omit [IsStrictOrderedRing R] in
theorem index_le_time (E : ℕ → Rule (Unit → R)) (x : Path) (n : ℕ) : index E x n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [index_succ]
    split <;> omega

omit [IsStrictOrderedRing R] in
theorem index_congr (same : Same x y n)
    (quotes : ∀ j ≤ n, ∀ i ≤ n, E j x i = F j y i) : index E x n = index F y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pre := ih (same.mono (Nat.le_succ n)) fun j hj i hi =>
      quotes j (Nat.le_succ_of_le hj) i (Nat.le_succ_of_le hi)
    have le := (Nat.unpair_left_le _).trans (index_le_time E x n)
    rw [index_succ, index_succ, ← pre,
      spent_congr same (quotes _ (Nat.le_succ_of_le le))]

omit [IsStrictOrderedRing R] in
/-- Even with a countable family, only quotes through today from experts
numbered at most `n` can affect the day `n` output. -/
theorem market_congr (same : Same x y n)
    (quotes : ∀ j ≤ n, ∀ i ≤ n, E j x i = F j y i) : market E x n = market F y n := by
  unfold market
  rw [← index_congr same quotes]
  exact quotes _ ((Nat.unpair_left_le _).trans (index_le_time E x n)) n le_rfl

omit [IsStrictOrderedRing R] in
theorem index_online (online : ∀ j, Online (E j)) : Online (index E) :=
  fun x y _ same => index_congr same fun j _ i hi => online j x y i (same.mono hi)

omit [IsStrictOrderedRing R] in
theorem market_online (online : ∀ j, Online (E j)) : Online (market E) :=
  fun x y _ same => market_congr same fun j _ i hi => online j x y i (same.mono hi)

/-- Execute the selector given a finite list in chronological order. -/
def program (E : ℕ → Rule (Unit → R)) (v : List Bool) : R :=
  market E (Effective.unpack v) v.length ()

omit [IsStrictOrderedRing R] in
theorem program_eq (online : ∀ j, Online (E j)) (x : Path) (n : ℕ) :
    program E (Effective.history x n) = market E x n () := by
  rw [program, Effective.length_history, market_online online _ _ _ (Effective.unpack_same x n)]

/-- A passing pair never exceeds its own budget. -/
def Passes (E : ℕ → Rule (Unit → R)) (x : Path) (k : ℕ) : Prop :=
  ∀ n, spent x (E (Nat.unpair k).1 x) n ≤ (Nat.unpair k).2

def Settles (E : ℕ → Rule (Unit → R)) (x : Path) (k : ℕ) : Prop :=
  ∃ m, ∀ n ≥ m, index E x n = k

omit [IsStrictOrderedRing R] in
theorem Passes.bound (h : Passes E x k) (n : ℕ) : index E x n ≤ k := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [index_succ]
    rcases ih.eq_or_lt with eq | lt
    · rw [eq, ite_eq_left (h _)]
    · split <;> omega

omit [IsStrictOrderedRing R] in
/-- The index counts rejected pairs. Any certified expert bounds the
number of rejections regardless of how late the rejections occur. -/
theorem index_le (cap : ∀ n, spent x (E j x) n ≤ (b : R)) (n : ℕ) :
    index E x n ≤ Nat.pair j b :=
  Passes.bound (by simpa [Passes] using cap) n

omit [IsStrictOrderedRing R] in
private theorem settles_of_bound (cap : ∀ n, index E x n ≤ k) : ∃ i, Settles E x i := by
  induction k with
  | zero => exact ⟨0, 0, fun n _ => Nat.eq_zero_of_le_zero (cap n)⟩
  | succ k ih =>
    by_cases hit : ∃ n, index E x n = k + 1
    · obtain ⟨m, eq⟩ := hit
      exact ⟨k + 1, m, fun n hn => le_antisymm (cap n) (eq.ge.trans (index_mono E x hn))⟩
    · exact ih fun n => Nat.le_of_lt_succ ((cap n).lt_of_ne fun eq => hit ⟨n, eq⟩)

theorem Settles.passes (h : Settles E x k) : Passes E x k := by
  obtain ⟨m, frozen⟩ := h
  intro n
  let i := max m n
  have late : m ≤ i := le_max_left ..
  have step := index_succ E x i
  rw [frozen i late, frozen _ (Nat.le_succ_of_le late)] at step
  refine (spent_mono _ _ ((le_max_right m n).trans (Nat.le_succ i))).trans ?_
  split at step
  · assumption
  · omega

/-- The final pair is exactly the least pair that passes every test. -/
theorem settles_iff : Settles E x k ↔ Passes E x k ∧ ∀ i < k, ¬ Passes E x i := by
  constructor
  · intro h
    refine ⟨h.passes, fun i lt earlier => ?_⟩
    obtain ⟨m, frozen⟩ := h
    exact lt.not_ge ((frozen m le_rfl).ge.trans (earlier.bound m))
  · rintro ⟨pass, first⟩
    obtain ⟨i, final⟩ := settles_of_bound pass.bound
    have low := le_of_not_gt fun lt => first i lt final.passes
    obtain ⟨m, frozen⟩ := final
    have hi := (frozen m le_rfl).ge.trans (pass.bound m)
    exact ⟨m, fun n hn => (frozen n hn).trans (le_antisymm hi low)⟩

omit [IsStrictOrderedRing R] in
theorem settles_of_cap (cap : ∀ n, spent x (E j x) n ≤ (b : R)) :
    ∃ k ≤ Nat.pair j b, Settles E x k := by
  obtain ⟨k, m, frozen⟩ := settles_of_bound (index_le cap)
  exact ⟨k, (frozen m le_rfl).ge.trans (index_le cap m), m, frozen⟩

omit [IsStrictOrderedRing R] in
theorem Settles.agrees (h : Settles E x k) :
    ∃ m, ∀ n ≥ m, market E x n = E (Nat.unpair k).1 x n := by
  obtain ⟨m, frozen⟩ := h
  exact ⟨m, fun n hn => by rw [market, frozen n hn]⟩

theorem Settles.cost (h : Settles E x k) :
    FiniteCost (loss x (E (Nat.unpair k).1 x)) :=
  ⟨loss_nonneg _ _, ((Nat.unpair k).2 : R), h.passes⟩

/-- Switching may create extra revision costs. After the last switch,
the two endpoints of each revision come from the same expert. -/
theorem Settles.market_cost (h : Settles E x k) : FiniteCost (loss x (market E x)) := by
  obtain ⟨m, eq⟩ := h.agrees
  apply h.cost.of_eventually_le (loss_nonneg _ _)
  refine ⟨m, fun i hi => ?_⟩
  rw [loss, loss, revision, revision, eq i hi, eq (i+1) (Nat.le_succ_of_le hi)]

variable [Archimedean R]

theorem Settles.safe (h : Settles E x k) :
    IsLogicalInductorStream (stream R x) payoff Set.univ (market E x) :=
  (next_quote_iff _ _).mpr h.market_cost

theorem Settles.expert_safe (h : Settles E x k) :
    IsLogicalInductorStream (stream R x) payoff Set.univ (E (Nat.unpair k).1 x) :=
  (next_quote_iff _ _).mpr h.cost

/-- Stabilization is equivalent to there being at least one safe expert
on the actual path. No uniform choice across paths is needed. -/
theorem stabilizes_iff :
    (∃ k, Settles E x k) ↔
      ∃ j, IsLogicalInductorStream (stream R x) payoff Set.univ (E j x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, h⟩
    exact ⟨_, h.expert_safe⟩
  · rintro ⟨j, good⟩
    obtain ⟨B, bound⟩ := ((next_quote_iff _ _).mp good).2
    obtain ⟨b, hb⟩ := exists_nat_gt B
    exact settles_of_bound (index_le (E := E) (j := j) (b := b) (x := x)
      fun n => (bound n).trans hb.le)

theorem safe_of_expert (good : IsLogicalInductorStream (stream R x) payoff Set.univ (E j x)) :
    IsLogicalInductorStream (stream R x) payoff Set.univ (market E x) := by
  obtain ⟨k, h⟩ := (stabilizes_iff (E := E) (x := x)).mpr ⟨j, good⟩
  exact h.safe

/-- One online rule handles the union of the safe path sets of the experts. -/
theorem selection (online : ∀ j, Online (E j)) :
    Online (market E) ∧ ∀ x, (∃ j, IsLogicalInductorStream (stream R x) payoff Set.univ (E j x)) →
      IsLogicalInductorStream (stream R x) payoff Set.univ (market E x) :=
  ⟨market_online online, fun _ ⟨_, good⟩ => safe_of_expert good⟩

end Rati.LogicalInduction.Branching.Selection
