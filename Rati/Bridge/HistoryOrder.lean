/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Comparing histories before choosing a number system

Use the ordinary pointwise preorder on profiles. A view can concern a date,
a claimant, or a relation between events. Finite addition enters only for
cumulative comparisons. See `docs/HISTORY_ORDER.md`.
-/

@[expose] public section

namespace Rati.Bridge.HistoryOrder

open Filter

section Views

variable {I J : Type*} {V : I → Type*} [∀ i, Preorder (V i)]

/-- A common refinement may repeat a view arbitrarily many times.
Every original view must still be represented. -/
theorem refine_iff (f : J → I) (hf : Function.Surjective f) (x y : ∀ i, V i) :
    (fun j => x (f j)) ≤ (fun j => y (f j)) ↔ x ≤ y := by
  refine ⟨fun h i => ?_, fun h j => h (f j)⟩
  obtain ⟨j, rfl⟩ := hf i
  exact h j

theorem refine_strict_iff (f : J → I) (hf : Function.Surjective f) (x y : ∀ i, V i) :
    (fun j => x (f j)) < (fun j => y (f j)) ↔ x < y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, refine_iff f hf x y, refine_iff f hf y x]

/-- Pointwise agreement is exactly what survives every monotone yes/no test.
A single view supplies a counterexample to any unsupported comparison. -/
theorem all_tests_iff (x y : ∀ i, V i) :
    (∀ test : (∀ i, V i) → Prop, Monotone test → test x → test y) ↔ x ≤ y := by
  constructor
  · intro h i
    exact h (fun z => x i ≤ z i) (fun _ _ hz hx => hx.trans (hz i)) le_rfl
  · exact fun h _ mono => mono h

end Views

variable {U : Type*}

/-- The same local improvement everywhere, with no sums or clock. -/
theorem constant_better (I : Type*) [Nonempty I] [Preorder U] {a b : U} (h : a < b) :
    (fun _ : I => a) < (fun _ => b) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact Pi.lt_def.mpr ⟨fun _ => h.le, i, h⟩

/-- An alternating stream, starting with a. -/
def cycle (a b : U) (n : ℕ) : U := if n % 2 = 0 then a else b

theorem cycle_conflict [Preorder U] {a b : U} (h : a < b) :
    ¬ cycle a b ≤ cycle b a ∧ ¬ cycle b a ≤ cycle a b :=
  ⟨fun e => h.not_ge (e 1), fun e => h.not_ge (e 0)⟩

section Cumulative

variable [AddCommMonoid U]

/-- Value up to, but excluding, date n. -/
def total (x : ℕ → U) (n : ℕ) : U := ∑ i ∈ Finset.range n, x i

/-- An exact eventual comparison of cumulative values at the chosen horizons. -/
def cumulative (l : Filter ℕ) (x : ℕ → U) : Germ l U := (total x : Germ l U)

theorem total_mono [Preorder U] [AddLeftMono U] : Monotone (total (U := U)) :=
  fun _ _ h _ => Finset.sum_le_sum fun i _ => h i

/-- One strict gain persists at all sufficiently long horizons when addition
preserves strict inequalities. Saturating addition need not do that. -/
theorem cumulative_strict [Preorder U] [AddLeftMono U] [AddLeftStrictMono U] :
    StrictMono (cumulative (U := U) atTop) := by
  intro x y h
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp h
  refine lt_iff_le_not_ge.mpr ⟨Germ.coe_le.mpr (Eventually.of_forall (total_mono hle)), ?_⟩
  intro rev
  obtain ⟨n, hn, hrev⟩ := ((eventually_gt_atTop i).and (Germ.coe_le.mp rev)).exists
  have mem := Finset.mem_range.mpr hn
  apply (show total x n < total y n from ?_).not_ge hrev
  unfold total
  rw [← Finset.sum_erase_add _ x mem, ← Finset.sum_erase_add _ y mem]
  exact add_lt_add_of_le_of_lt (Finset.sum_le_sum fun j _ => hle j) hi

/-- Complete pairs tie, regardless of the order on values. -/
theorem complete_pairs (a b : U) (k : ℕ) :
    total (cycle a b) (2 * k) = total (cycle b a) (2 * k) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.mul_succ]
    unfold total at *
    simp only [Finset.sum_range_succ, ih]
    simp [cycle, add_right_comm]

/-- The high-first stream leads at every incomplete pair. -/
theorem incomplete_pairs [Preorder U] [AddLeftStrictMono U] {a b : U}
    (h : a < b) (k : ℕ) :
    total (cycle a b) (2 * k + 1) < total (cycle b a) (2 * k + 1) := by
  have he := complete_pairs a b k
  unfold total at *
  rw [Finset.sum_range_succ, Finset.sum_range_succ, he]
  simpa [cycle] using add_lt_add_right h (∑ i ∈ Finset.range (2 * k), cycle b a i)

/-- For any horizon convention, the low-first phase can catch up exactly
when the convention eventually sees only complete pairs. -/
theorem phase_iff [Preorder U] [AddLeftStrictMono U] {a b : U}
    (h : a < b) (l : Filter ℕ) :
    cumulative l (cycle a b) ≤ cumulative l (cycle b a) ∧
    (cumulative l (cycle b a) ≤ cumulative l (cycle a b) ↔ ∀ᶠ n in l, n % 2 = 0) := by
  have even (n : ℕ) (hn : n % 2 = 0) :
      total (cycle a b) n = total (cycle b a) n := by
    simpa only [show 2 * (n / 2) = n by omega] using complete_pairs a b (n / 2)
  have odd (n : ℕ) (hn : n % 2 ≠ 0) :
      total (cycle a b) n < total (cycle b a) n := by
    simpa only [show 2 * (n / 2) + 1 = n by omega] using incomplete_pairs h (n / 2)
  unfold cumulative
  rw [Germ.coe_le, Germ.coe_le]
  refine ⟨Eventually.of_forall fun n => ?_, ?_, ?_⟩
  · by_cases hn : n % 2 = 0
    · exact (even n hn).le
    · exact (odd n hn).le
  · exact fun rev => rev.mono fun n hn => by_contra fun ho => (odd n ho).not_ge hn
  · exact fun hs => hs.mono fun n hn => (even n hn).ge

theorem all_horizons [Preorder U] [AddLeftStrictMono U] {a b : U} (h : a < b) :
    cumulative atTop (cycle a b) < cumulative atTop (cycle b a) := by
  obtain ⟨weak, rev⟩ := phase_iff h atTop
  refine lt_iff_le_not_ge.mpr ⟨weak, fun he => ?_⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp (rev.mp he)
  have := hk (2 * k + 1) (by omega)
  omega

end Cumulative

section Continuations

variable {H A M : Type*}

/-- Equal memory states must reproduce the same weak comparisons of future plans.
The plans can themselves be infinite histories. -/
def Sufficient [LE U] (value : H → A → U) (memory : H → M) : Prop :=
  ∀ h k, memory h = memory k → ∀ a b, value h a ≤ value h b ↔ value k a ≤ value k b

/-- A common past can be discarded if adding it preserves and reflects order. -/
theorem separable [Add U] [LE U] [AddLeftMono U] [AddLeftReflectLE U]
    (past : H → U) (future : A → U) :
    Sufficient (fun h a => past h + future a) (fun _ => ()) := by
  intro h k _ a b
  simp only [add_le_add_iff_left]

/-- Prior preparation doubles the return from the first activity.
The second activity always returns its face value. -/
def payoff (ready : Bool) (plan : ℕ × ℕ) : ℕ :=
  (if ready then 2 else 1) * plan.1 + plan.2

/-- Even an arbitrary common past score can be forgotten, but the preparation
bit is necessary and sufficient. A single pair of plans witnesses necessity. -/
theorem preparation_iff (past : H → ℕ) (ready : H → Bool) (memory : H → M) :
    Sufficient (fun h a => past h + payoff (ready h) a) memory ↔
      Function.FactorsThrough ready memory := by
  constructor
  · intro h i j eq
    have test := h i j eq (2, 0) (0, 3)
    cases hi : ready i <;> cases hj : ready j <;> simp_all [payoff]
  · intro h i j eq a b
    simp only [add_le_add_iff_left, h eq]

end Continuations

end Rati.Bridge.HistoryOrder
