/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Bridge.HistoryOrder
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Changing the resolution of a history

A shared subdivision of a constant segment, relabeling a claimant and
sampling fewer horizons make different demands on a comparison rule.
See `docs/TIME_GRANULARITY.md`.
-/

@[expose] public section

namespace Rati.Bridge.TimeGranularity

open Filter HistoryOrder

section Records

variable {X Y : Type*}

/-- Expand the run lengths to a common resolution. -/
def ticks (s : List (ℕ × X)) : List X :=
  s.flatMap fun p => List.replicate p.1 p.2

/-- A boundary may be inserted in any context. A zero-length entry is empty. -/
def CanSplit (observe : List (ℕ × X) → Y) : Prop :=
  (∀ l r a, observe (l ++ (0, a) :: r) = observe (l ++ r)) ∧
  ∀ l r a d e, observe (l ++ (d + e, a) :: r) = observe (l ++ (d, a) :: (e, a) :: r)

/-- Local checks characterize invariance under arbitrary resegmentation.
The observation can itself be the two directions of a comparison against
every alternative. No arithmetic on preference values is required. -/
theorem canSplit_iff (observe : List (ℕ × X) → Y) :
    CanSplit observe ↔ Function.FactorsThrough observe ticks := by
  constructor
  · rintro ⟨empty, split⟩
    let unit := fun x : X => ((1 : ℕ), x)
    have expand (n : ℕ) (x : X) (l r : List (ℕ × X)) :
        observe (l ++ (n, x) :: r) =
          observe (l ++ ((List.replicate n x).map unit ++ r)) := by
      induction n generalizing l with
      | zero => simpa using empty l r x
      | succ n ih =>
        rw [Nat.add_comm n 1, split l r x 1 n, Nat.add_comm 1 n]
        have step := ih (l ++ [(1, x)])
        rw [List.append_assoc, List.append_assoc l [(1, x)]] at step
        rw [List.replicate_succ, List.map_cons]
        exact step
    have normalize (s l : List (ℕ × X)) :
        observe (l ++ s) = observe (l ++ (ticks s).map unit) := by
      induction s generalizing l with
      | nil => rfl
      | cons p s ih =>
        rcases p with ⟨n, x⟩
        rw [expand]
        simpa [ticks] using ih (l ++ (List.replicate n x).map unit)
    intro s t same
    simpa only [List.nil_append] using
      (normalize s []).trans (by rw [same]; exact (normalize t []).symm)
  · intro h
    constructor
    · intro l r x
      apply h
      simp [ticks]
    · intro l r x d e
      apply h
      simp only [ticks, List.flatMap_append, List.flatMap_cons, List.replicate_add,
        List.append_assoc]

end Records

section Scores

variable {D X U : Type*} [Add D] [AddCommMonoid U] [PartialOrder U]

/-- Replace one interval on both sides of a comparison by two intervals.
The experience on each side is constant throughout the original interval.
The remaining scores can differ across the two histories. -/
def SharedSplit (F : D → X → U) : Prop :=
  ∀ d e a b u v,
    F (d + e) a + u ≤ F (d + e) b + v ↔
    F d a + F e a + u ≤ F d b + F e b + v

/-- Exactly the comparisons needed to test a split are ties formed by
exchanging two equal-duration experiences. No subtraction is needed. -/
theorem sharedSplit_iff [AddLeftMono U] [AddLeftReflectLE U] (F : D → X → U) :
    SharedSplit F ↔ ∀ d e a b,
      F (d + e) a + (F d b + F e b) = F (d + e) b + (F d a + F e a) := by
  constructor
  · intro h d e a b
    apply le_antisymm
    · exact (h d e a b _ _).mpr (add_comm _ _).le
    · exact (h d e b a _ _).mpr (add_comm _ _).le
  · intro h d e a b u v
    rw [← add_le_add_iff_left (F d b + F e b), ← add_assoc, ← add_assoc,
      add_comm (F d b + F e b) (F (d + e) a), h d e a b,
      add_comm (F d b + F e b) (F (d + e) b)]
    simp only [add_assoc, add_le_add_iff_left]

end Scores

section Differences

variable {X U : Type*} [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]

/-- It is the *difference* at fixed duration that must be additive. -/
theorem sharedSplit_iff_gap {D : Type*} [Add D] (F : D → X → U) :
    SharedSplit F ↔ ∀ d e a b,
      F (d + e) a - F (d + e) b = (F d a - F d b) + (F e a - F e b) := by
  simp only [sharedSplit_iff, sub_add_sub_comm, sub_eq_sub_iff_add_eq_add,
    add_comm (F _ _ + F _ _) (F _ _)]

/-- On natural durations, the common duration-only offset is unrestricted. -/
theorem sharedSplit_iff_rate (F : ℕ → X → U) :
    SharedSplit F ↔ ∀ n : ℕ, ∀ a b, F n a - F n b = n • (F 1 a - F 1 b) := by
  rw [sharedSplit_iff_gap]
  constructor
  · intro h n a b
    induction n with
    | zero =>
      have h0 := h 0 0 a b
      rw [zero_add, left_eq_add] at h0
      simpa using h0
    | succ n ih => rw [h n 1, ih, succ_nsmul]
  · intro h d e a b
    rw [h (d + e), h d, h e, add_nsmul]

end Differences

section Pooling

/-- Retaining the total of two equal-length periods loses no additive
score precisely for affine per-period values on natural inputs. -/
theorem pool_iff {U : Type*} [AddCommGroup U] (u : ℕ → U) :
    (∀ a b c d, a + b = c + d → u a + u b = u c + u d) ↔
    ∀ n, u n = u 0 + n • (u 1 - u 0) := by
  constructor
  · intro h n
    induction n with
    | zero => simp
    | succ n ih =>
      have eq := h n 1 (n + 1) 0 (by simp)
      rw [eq_sub_iff_add_eq.mpr eq.symm, ih, succ_nsmul, add_assoc, add_sub_assoc,
        add_sub_assoc]
  · intro h a b c d eq
    have pair (i j : ℕ) : u i + u j = u 0 + u 0 + (i + j) • (u 1 - u 0) := by
      rw [h i, h j, add_nsmul, add_add_add_comm]
    rw [pair, pair c d, eq]

end Pooling

section Weights

variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [Semiring R]

/-- A record j repeats the value of its parent f j. -/
theorem regroup (f : J → I) (v : J → R) (x : I → R) :
    ∑ j, v j * x (f j) = ∑ i, (∑ j with f j = i, v j) * x i := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun j => v j * x (f j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

/-- With both sets of weights normalized, preserving every pairwise ranking
is equivalent to preserving the mass of each parent. -/
theorem weights_iff [PartialOrder R] (f : J → I) (w : I → R) (v : J → R)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1) :
    (∀ x y : I → R, (∑ i, w i * x i) ≤ ∑ i, w i * y i ↔
      (∑ j, v j * x (f j)) ≤ ∑ j, v j * y (f j)) ↔
    ∀ i, (∑ j with f j = i, v j) = w i := by
  constructor
  · intro h i
    let x : I → R := fun k => if k = i then 1 else 0
    let y : I → R := fun _ => w i
    rw [Finset.sum_filter]
    apply le_antisymm
    · simpa [x, y, ← Finset.sum_mul, hw, hv] using h x y
    · simpa [x, y, ← Finset.sum_mul, hw, hv] using h y x
  · intro h x y
    simp only [regroup f v, h]

end Weights

section Dynamics

variable {X S : Type*}

/-- For stateful preferences a segment can update memory and accrued value
together. Exact invariance on all states is equivalent to repeated unit steps. -/
theorem split_state_iff (step : ℕ → X → S → S) (zero : ∀ x s, step 0 x s = s) :
    (∀ d e x s, step (d + e) x s = step e x (step d x s)) ↔
    ∀ n x, step n x = (step 1 x)^[n] := by
  constructor
  · intro split n x
    induction n with
    | zero => exact funext (zero x)
    | succ n ih =>
      funext s
      rw [split n 1, ih, Function.iterate_succ_apply']
  · intro h d e x s
    rw [h (d + e), h d, h e, Nat.add_comm, Function.iterate_add_apply]

end Dynamics

section Clocks

/-- A comparison can be sampled on an unbounded clock without changing its
verdict if validity at consecutive boundaries implies validity in between. -/
theorem sample_iff {c : ℕ → ℕ} (hc : Tendsto c atTop atTop)
    (P : ℕ → Prop) (inside : ∀ k t, c k ≤ t → t ≤ c (k + 1) →
      P (c k) → P (c (k + 1)) → P t) :
    (∀ᶠ k in atTop, P (c k)) ↔ ∀ᶠ t in atTop, P t := by
  refine ⟨?_, fun h => hc.eventually h⟩
  intro h
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨c a, fun t ht => ?_⟩
  obtain ⟨k, hk, hkt, htk⟩ := hc.exists_le_lt_succ ht
  exact inside k t hkt htk.le (ha k hk) (ha _ (Nat.le_succ_of_le hk))

/-- For a pair of cumulative profiles, it suffices that within each block
their gap is monotone. Its direction can vary between blocks. -/
theorem sample_cumulative_iff {U : Type*} [AddCommGroup U] [PartialOrder U]
    [IsOrderedAddMonoid U] {c : ℕ → ℕ} (hc : StrictMono c) (x y : ℕ → U)
    (blocks : ∀ k, let gap := fun t => total y t - total x t
      MonotoneOn gap (Set.Icc (c k) (c (k + 1))) ∨
      AntitoneOn gap (Set.Icc (c k) (c (k + 1)))) :
    (∀ᶠ k in atTop, total x (c k) ≤ total y (c k)) ↔
      cumulative atTop x ≤ cumulative atTop y := by
  apply sample_iff hc.tendsto_atTop (fun t => total x t ≤ total y t)
  intro k t hl hr left right
  apply sub_nonneg.mp
  rcases blocks k with h | h
  · exact (sub_nonneg.mpr left).trans (h ⟨le_rfl, hl.trans hr⟩ ⟨hl, hr⟩ hl)
  · exact (sub_nonneg.mpr right).trans (h ⟨hl, hr⟩ ⟨hl.trans hr, le_rfl⟩ hr)

/-- A clock with at least one retained boundary in every k consecutive ticks. -/
def BoundedGaps (k : ℕ) (keep : ℕ → Prop) : Prop :=
  ∀ n, ∃ t, n ≤ t ∧ t < n + k ∧ keep t

/-- A failed weak comparison remains impossible on every clock with gaps
at most k exactly when arbitrarily late runs of k consecutive tests fail. -/
theorem no_clock_iff (P : ℕ → Prop) {k : ℕ} (hk : 0 < k) :
    (¬ ∃ keep, BoundedGaps k keep ∧ (∀ᶠ t in atTop, keep t → P t)) ↔
      ∀ N, ∃ n ≥ N, ∀ t, n ≤ t → t < n + k → ¬ P t := by
  constructor
  · intro h N
    by_contra! bad
    apply h
    refine ⟨fun t => t < N ∨ P t, ?_, eventually_atTop.mpr ⟨N, ?_⟩⟩
    · intro n
      by_cases hn : n < N
      · exact ⟨n, le_rfl, by omega, Or.inl hn⟩
      obtain ⟨t, ht, ht', hp⟩ := bad n (by omega)
      exact ⟨t, ht, ht', Or.inr hp⟩
    · exact fun t ht hkeep => hkeep.resolve_left (by omega)
  · rintro runs ⟨keep, gaps, h⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    obtain ⟨n, hn, fail⟩ := runs N
    obtain ⟨t, ht, ht', kept⟩ := gaps n
    exact fail t ht ht' (hN t (hn.trans ht) kept)

end Clocks

end Rati.Bridge.TimeGranularity
