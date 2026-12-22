/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Patterns.Record
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Learning what moves with me

A rule is a list of yes or no answers, one for each question. I meet someone, compare answers to
some old questions `T`, and then we both face a new question `z`. They may be a copy: whatever
wrote my rule wrote theirs too. Or they may be a stranger who agrees with me so far. The copy
moves with me at `z` and the stranger does not. Someone who reads my rule may move with me too, so
the general statement `follow_iff` asks only how the others respond, not why.
-/

@[expose] public section

namespace Rati.Patterns
open Finset

variable {Q : Type*}

/-! ## What agreement can show -/

/-- A pair of rules, and whether one author wrote both. Then the second is a copy of the first. -/
structure Pair (Q : Type*) where
  shared : Bool
  mine : Q → Bool
  own : Q → Bool

/-- What the other one answers. -/
def Pair.theirs (s : Pair Q) : Q → Bool := if s.shared then s.mine else s.own

/-- One difference shows that there was no shared author. -/
theorem difference_refutes (s : Pair Q) {q : Q} (h : s.mine q ≠ s.theirs q) : s.shared = false := by
  by_contra c
  simp only [Bool.not_eq_false] at c
  simp [Pair.theirs, c] at h

/-- No agreement shows that there was one, even on every question there is. Behavior is not a
record of who wrote it, unless some coincidences are ruled out in advance. -/
theorem agreement_never_proves :
    ¬ Records Set.univ id (fun s : Pair Q => (s.mine, s.theirs)) (·.shared) := by
  intro h
  have := h ⟨true, fun _ => true, fun _ => true⟩ trivial ⟨false, fun _ => true, fun _ => true⟩
    trivial rfl
  exact Bool.false_ne_true this.symm

/-! ## What agreement is worth -/

/-- Helping costs me `g`, and being helped is worth `v`. -/
def help (v g : ℚ) (me you : Bool) : ℚ := (if you then v else 0) - if me then g else 0

/-- **Only following counts, wherever it comes from.** There are several kinds of others, each met
with some weight. Kind `i` helps with probability `helps i a` if my rule answers `a`. It may be a
copy, someone who reads me, or someone who ignores me. Helping is best exactly when what I gain
through their responses covers the cost. -/
theorem follow_iff {I : Type*} [Fintype I] (v g : ℚ) (weight : I → ℚ) (helps : I → Bool → ℚ) :
    ∑ i, weight i * (helps i false * help v g false true +
        (1 - helps i false) * help v g false false) ≤
      ∑ i, weight i * (helps i true * help v g true true +
        (1 - helps i true) * help v g true false) ↔
    g * ∑ i, weight i ≤ v * ∑ i, weight i * (helps i true - helps i false) := by
  rw [← sub_nonneg, ← sub_nonneg (b := g * _), ← sum_sub_distrib, mul_sum, mul_sum,
    ← sum_sub_distrib]
  refine iff_of_eq (congrArg (0 ≤ ·) (sum_congr rfl fun i _ => ?_))
  simp only [help, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- An imitator who agrees with me on every question but the real one can do so for at most one
choice of the real one. This holds for any rule `s`, even one written after studying mine. So if
the real question is drawn evenly from `S` and `s` cannot tell which it is, the imitator succeeds
at most once in `S.card` times. -/
theorem caught_but_once {A : Type*} [DecidableEq Q] [DecidableEq A] (r s : Q → A) (S : Finset Q) :
    (S.filter fun z => s z ≠ r z ∧ ∀ q ∈ S, q ≠ z → s q = r q).card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  simp only [mem_filter] at ha hb
  by_contra ne
  exact ha.2.1 (hb.2.2 a ha.1 ne)

variable [Fintype Q] [DecidableEq Q]

/-- How often a stranger drawn from `μ` answers the old questions as `r` does. -/
def chance (μ : (Q → Bool) → ℚ) (T : Finset Q) (r : Q → Bool) : ℚ :=
  ∑ s, if ∀ q ∈ T, s q = r q then μ s else 0

/-- Changing my answer to a new question does not change who passes the old ones. -/
theorem chance_update (μ : (Q → Bool) → ℚ) {T : Finset Q} {z : Q} (new : z ∉ T) (r : Q → Bool)
    (a : Bool) : chance μ T (Function.update r z a) = chance μ T r := by
  refine sum_congr rfl fun s _ => ?_
  have e : (∀ q ∈ T, s q = Function.update r z a q) ↔ ∀ q ∈ T, s q = r q :=
    forall₂_congr fun q hq => by
      rw [Function.update_of_ne (show q ≠ z from fun h => new (h ▸ hq))]
  simp only [e]

/-- The average result, judged from outside, of writing a rule that answers `a` at `z` to anyone who
passed the test, and does not help the others.

With weight `m` the other is a rough copy. It passes the test with probability `pass`, and at `z`
it does the opposite of my rule with probability `slip`. Otherwise it is a stranger from `μ`. A
copy that fails the test meets my refusal, and so refuses too, up to slips. -/
def worth (v g m pass slip : ℚ) (μ : (Q → Bool) → ℚ) (T : Finset Q) (z : Q) (r : Q → Bool)
    (a : Bool) : ℚ :=
  m * (pass * ((1 - slip) * help v g a a + slip * help v g a (!a)) +
    (1 - pass) * ((1 - slip) * help v g false false + slip * help v g false true)) +
  (1 - m) * ∑ s, μ s * if ∀ q ∈ T, s q = r q then help v g a (s z) else help v g false (s z)

/-- **When to trust a likeness.** Helping those who pass is best exactly when the gain through
those who really move with me covers the cost of helping everyone who passes. -/
theorem trust_iff (v g m pass slip : ℚ) (μ : (Q → Bool) → ℚ) (T : Finset Q) (z : Q)
    (r : Q → Bool) :
    worth v g m pass slip μ T z r false ≤ worth v g m pass slip μ T z r true ↔
      g * (m * pass + (1 - m) * chance μ T r) ≤ v * (1 - 2 * slip) * (m * pass) := by
  have strangers : (∑ s, μ s * if ∀ q ∈ T, s q = r q then help v g true (s z)
        else help v g false (s z)) =
      (∑ s, μ s * if ∀ q ∈ T, s q = r q then help v g false (s z)
        else help v g false (s z)) - g * chance μ T r := by
    rw [chance, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> simp only [help, Bool.false_eq_true, ite_true, ite_false] <;> ring
  rw [worth, worth, strangers, ← sub_nonneg, ← sub_nonneg (b := g * _)]
  refine iff_of_eq (congrArg (0 ≤ ·) ?_)
  simp only [help, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- A test helps by letting fewer strangers through. More questions never let through more. -/
theorem chance_anti {μ : (Q → Bool) → ℚ} (nonneg : ∀ s, 0 ≤ μ s) {T U : Finset Q} (h : T ⊆ U)
    (r : Q → Bool) : chance μ U r ≤ chance μ T r := by
  refine sum_le_sum fun s _ => ?_
  by_cases u : ∀ q ∈ U, s q = r q
  · rw [ite_eq_left u, ite_eq_left fun q hq => u q (h hq)]
  · rw [ite_eq_right u]
    split_ifs
    exacts [nonneg s, le_rfl]

/-- But no test lets through fewer than those who were written separately and came out the same.
In this model they do not look at my rule, so they do not move with me. -/
theorem chance_ge {μ : (Q → Bool) → ℚ} (nonneg : ∀ s, 0 ≤ μ s) (T : Finset Q) (r : Q → Bool) :
    μ r ≤ chance μ T r := by
  have := single_le_sum (f := fun s => if ∀ q ∈ T, s q = r q then μ s else 0)
    (fun s _ => by split_ifs; exacts [nonneg s, le_rfl]) (mem_univ r)
  simpa [chance] using this

/-- If strangers answer by tossing coins, each question lets through half as many. -/
theorem chance_coins (T : Finset Q) (r : Q → Bool) :
    chance (fun _ => 1 / 2 ^ Fintype.card Q) T r = 1 / 2 ^ T.card := by
  have count : (univ.filter fun s : Q → Bool => ∀ q ∈ T, s q = r q).card * 2 ^ T.card =
      2 ^ Fintype.card Q := by
    have e : (univ.filter fun s : Q → Bool => ∀ q ∈ T, s q = r q) =
        Fintype.piFinset fun q => if q ∈ T then {r q} else univ := by
      ext s
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      refine forall_congr' fun q => ?_
      by_cases h : q ∈ T <;> simp [h]
    have two : 2 ^ T.card = ∏ q : Q, if q ∈ T then 2 else 1 := by
      simp
    rw [e, Fintype.card_piFinset, two, ← prod_mul_distrib, prod_congr rfl (g := fun _ => 2)]
    · simp
    · intro q _
      by_cases h : q ∈ T <;> simp [h]
  rw [chance, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, div_eq_div_iff
    (by positivity) (by positivity), one_mul]
  exact_mod_cast count

/-- A Prisoner's Dilemma with exact copies, among strangers who toss coins. After agreeing on `n`
questions, helping is best exactly when `1 - m ≤ m * 2 ^ n`. -/
theorem trust_twins (m : ℚ) (T : Finset Q) (z : Q) (r : Q → Bool) :
    worth 2 1 m 1 0 (fun _ => 1 / 2 ^ Fintype.card Q) T z r false ≤
      worth 2 1 m 1 0 (fun _ => 1 / 2 ^ Fintype.card Q) T z r true ↔ 1 - m ≤ m * 2 ^ T.card := by
  rw [trust_iff, chance_coins, ← div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ T.card)]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- If copies slip too often, no evidence is enough. It does not help to be certain that the other
is a copy. -/
theorem too_rough {v g m pass slip : ℚ} {μ : (Q → Bool) → ℚ} (nonneg : ∀ s, 0 ≤ μ s)
    (hg : 0 ≤ g) (some : 0 < m * pass) (hm : m ≤ 1) (rough : v * (1 - 2 * slip) < g)
    (T : Finset Q) (z : Q) (r : Q → Bool) :
    worth v g m pass slip μ T z r true < worth v g m pass slip μ T z r false := by
  rw [← not_le, trust_iff, not_le]
  have : 0 ≤ (1 - m) * chance μ T r :=
    mul_nonneg (sub_nonneg.mpr hm) ((nonneg r).trans (chance_ge nonneg T r))
  calc _ < g * (m * pass) := mul_lt_mul_of_pos_right rough some
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right this) hg

end Rati.Patterns
