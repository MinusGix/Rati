/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.RightScale
import Mathlib.Algebra.Ring.Periodic

/-!
# Choosing What to Ask

So far the learner only watches. This file is about somebody who can set up a situation and see
what happens in it.

* **§1 Inquiries.** An `Inquiry` does not know the world. Each question may depend on the answers
  so far. `T` questions have at most `b ^ T` results (`results_le`), and errors in the answers add
  up at most (`noisy_answers`). Before anything surprising has happened, asking does not help
  (`needles_stay_hidden`).
* **§2 A surprise leads to its cause.** If something different happens in two situations that differ
  in `d` features, `log₂ d` questions find a feature that matters (`surprise_finds_cause`), in any
  world. This is best (`halving_is_best`).
* **§3 Few surprises.** If `k` features matter, in any way, somebody who asks for the cause of each
  surprise is surprised at most `k` times (`few_surprises`) and asks at most `k log₂ N` questions
  (`few_questions`). It does not matter how many features have to come together.
* **§4 Examples.** Sums of coins (`watching_and_asking`, `sum_needs`), and a prime beat, which one
  cannot find step by step by watching, and which long leaps find fast (`leaps_find_beat`).

## Background

Halving the difference between two cases is how `git bisect` finds the change that broke a program.
That `k` of `N` features can be found with about `k log₂ N` questions is known from learning with
many irrelevant attributes (Blum, Hellerstein and Littlestone 1995).

## What is not covered

In §2 and §3 the same situation always leads to the same outcome, one can set each feature alone,
and asking is free and changes nothing else. With noise `noisy_answers` helps only if errors are
rare, for example since one repeats each question.
-/

namespace Rati.Market

open Finset
open scoped BigOperators Matrix

/-! ## §1. Inquiries -/

/-- A way to ask questions. Somebody who does not know the world sets up a situation `x`, sees what
happens, and decides by this what to ask next, or stops with a result. -/
inductive Inquiry (X B R : Type*) where
  | stop (r : R) : Inquiry X B R
  | ask (x : X) (next : B → Inquiry X B R) : Inquiry X B R

namespace Inquiry

variable {X B R : Type*}

/-- What comes out in the world `f`, in which `f x` happens in the situation `x`. -/
def result (f : X → B) : Inquiry X B R → R
  | stop r => r
  | ask x next => (next (f x)).result f

/-- The questions that are asked in the world `f`. -/
def asked (f : X → B) : Inquiry X B R → List X
  | stop _ => []
  | ask x next => x :: (next (f x)).asked f

/-- Worlds that give the same answers are the same for an inquiry. -/
theorem same_answers {f g : X → B} : ∀ p : Inquiry X B R, (∀ x ∈ p.asked f, g x = f x) →
    p.result g = p.result f
  | stop _, _ => rfl
  | ask x next, h => by
    have h1 : g x = f x := h x (by simp [asked])
    rw [result, result, h1]
    exact (next (f x)).same_answers fun y hy => h y (by simp [asked, hy])

/-- **What One Can Find Out With `T` Questions**: an inquiry with at most `T` questions has at most
`b ^ T` results, if each question has `b` answers. -/
theorem results_le {ι : Type*} [Fintype B] [Nonempty B] [DecidableEq R] (F : ι → X → B)
    (p : Inquiry X B R) : ∀ {T : ℕ} {J : Finset ι}, (∀ j ∈ J, (p.asked (F j)).length ≤ T) →
      (J.image fun j => p.result (F j)).card ≤ Fintype.card B ^ T := by
  classical
  induction p with
  | stop r =>
    intro T J _
    refine (card_le_card (t := {r}) fun a ha => ?_).trans
      ((card_singleton r).trans_le (Nat.one_le_pow _ _ Fintype.card_pos))
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    exact mem_singleton_self r
  | ask x next ih =>
    intro T J h
    rcases J.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp
    obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := by
      have := h j hj
      simp only [asked, List.length_cons] at this
      exact ⟨T - 1, by lia⟩
    have h1 : (J.image fun j => (ask x next).result (F j)) ⊆
        univ.biUnion fun b => (J.filter fun j => F j x = b).image fun j =>
          (next b).result (F j) := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨F j x, mem_univ _, mem_image.mpr ⟨j, by simp [hj], rfl⟩⟩
    refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
    rw [pow_succ', ← smul_eq_mul, ← card_univ]
    refine sum_le_card_nsmul _ _ _ fun b _ => ih b fun j hj => ?_
    obtain ⟨h2, h3⟩ := mem_filter.mp hj
    have h4 := h j h2
    rw [asked, List.length_cons, h3] at h4
    exact Nat.le_of_succ_le_succ h4

/-- **Noisy Answers**: if each answer is wrong with a chance of at most `ε`, then an inquiry that
asks `T` questions goes wrong with a chance of at most `T ε`. The errors need not be independent. -/
theorem noisy_answers {Ω : Type*} [Fintype Ω] [DecidableEq B] [DecidableEq R] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) {f : X → B} {g : Ω → X → B} {ε : ℝ}
    (h : ∀ x, ∑ ω with g ω x ≠ f x, w ω ≤ ε) (p : Inquiry X B R) :
    ∑ ω with p.result (g ω) ≠ p.result f, w ω ≤ (p.asked f).length * ε := by
  classical
  have key : ∀ L : List X, ∑ ω with ∃ x ∈ L, g ω x ≠ f x, w ω ≤ L.length * ε := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      have h1 : (univ.filter fun ω => ∃ y ∈ x :: L, g ω y ≠ f y) ⊆
          (univ.filter fun ω => g ω x ≠ f x) ∪ univ.filter fun ω => ∃ y ∈ L, g ω y ≠ f y := by
        intro ω
        simp
      have h2 := sum_le_sum_of_subset_of_nonneg h1 fun ω _ _ => hw ω
      have h3 := sum_union_inter (s₁ := univ.filter fun ω => g ω x ≠ f x)
        (s₂ := univ.filter fun ω => ∃ y ∈ L, g ω y ≠ f y) (f := w)
      have h4 : 0 ≤ ∑ ω ∈ (univ.filter fun ω => g ω x ≠ f x) ∩
        univ.filter fun ω => ∃ y ∈ L, g ω y ≠ f y, w ω := sum_nonneg fun ω _ => hw ω
      have h5 := h x
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  refine (sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hw ω).trans
    (key (p.asked f))
  rw [mem_filter] at hω ⊢
  refine ⟨mem_univ ω, ?_⟩
  by_contra h1
  push Not at h1
  exact hω.2 (p.same_answers h1)

/-- **Needles Stay Hidden**: let nothing happen except in a single situation `z`. Then `T` questions
notice this for at most `T` of the situations `z`. Before the first surprise it does not help that
one may choose the questions. -/
theorem needles_stay_hidden [Fintype X] [DecidableEq X] [DecidableEq R] (p : Inquiry X Bool R) :
    (univ.filter fun z : X => p.result (fun x => decide (x = z)) ≠ p.result fun _ => false).card ≤
      (p.asked fun _ => false).length := by
  refine (card_le_card (t := (p.asked fun _ => false).toFinset) fun z hz => ?_).trans
    (List.toFinset_card_le _)
  by_contra h1
  refine (mem_filter.mp hz).2 (p.same_answers fun x hx => decide_eq_false ?_)
  rintro rfl
  exact h1 (List.mem_toFinset.mpr hx)

end Inquiry

/-! ## §2. A surprise leads to its cause -/

section Cause

variable {I A B : Type*} [DecidableEq I]

/-- It can matter for what happens whether one changes the feature `i` alone. -/
def Relevant (f : (I → A) → B) (i : I) : Prop := ∃ x a, f (Function.update x i a) ≠ f x

/-- The situation `z`, but with the features in `L` as in `x'`. -/
def patched (x' : I → A) (L : List I) (z : I → A) (i : I) : A := if i ∈ L then x' i else z i

variable [DecidableEq B]

/-- One changes one half of the features in `L`. If this makes the difference, the cause is there,
and otherwise it is in the other half. -/
def halve (x' : I → A) (b : B) : ℕ → List I → (I → A) → Inquiry (I → A) B (Option I)
  | 0, L, _ => .stop L.head?
  | n + 1, L, z => .ask (patched x' (L.take (2 ^ n)) z) fun a =>
      if a = b then halve x' b n (L.drop (2 ^ n)) (patched x' (L.take (2 ^ n)) z)
      else halve x' b n (L.take (2 ^ n)) z

theorem halve_asks (f : (I → A) → B) (x' : I → A) (b : B) :
    ∀ n L z, ((halve x' b n L z).asked f).length = n
  | 0, _, _ => rfl
  | n + 1, L, z => by
    rw [halve, Inquiry.asked, List.length_cons]
    split_ifs <;> rw [halve_asks f x' b n]

theorem halve_finds {f : (I → A) → B} {x' : I → A} {b : B} :
    ∀ n L z, L.length ≤ 2 ^ n → f z = b → f (patched x' L z) ≠ b →
      ∃ i ∈ L, (halve x' b n L z).result f = some i ∧ Relevant f i
  | 0, [], z, _, h1, h2 => by
    have h3 : patched x' [] z = z := by funext i; simp [patched]
    exact absurd h1 (h3 ▸ h2)
  | 0, [i], z, _, h1, h2 => by
    refine ⟨i, by simp, rfl, z, x' i, ?_⟩
    have h3 : Function.update z i (x' i) = patched x' [i] z := by
      funext j
      by_cases h : j = i
      · subst h; simp [patched]
      · simp [patched, h]
    rwa [h3, h1]
  | 0, _ :: _ :: _, _, h, _, _ => by simp at h
  | n + 1, L, z, h, h1, h2 => by
    rw [pow_succ] at h
    simp only [halve, Inquiry.result]
    split_ifs with h3
    · have h4 : patched x' (L.drop (2 ^ n)) (patched x' (L.take (2 ^ n)) z) = patched x' L z := by
        funext i
        have h5 : i ∈ L ↔ i ∈ L.take (2 ^ n) ∨ i ∈ L.drop (2 ^ n) := by
          rw [← List.mem_append, List.take_append_drop]
        simp only [patched, h5]
        by_cases h6 : i ∈ L.drop (2 ^ n) <;> by_cases h7 : i ∈ L.take (2 ^ n) <;> simp [h6, h7]
      obtain ⟨i, hi, h5⟩ := halve_finds n (L.drop (2 ^ n)) _ (by rw [List.length_drop]; lia) h3
        (by rwa [h4])
      exact ⟨i, List.mem_of_mem_drop hi, h5⟩
    · obtain ⟨i, hi, h5⟩ := halve_finds n (L.take (2 ^ n)) z (by rw [List.length_take]; lia) h1 h3
      exact ⟨i, List.mem_of_mem_take hi, h5⟩

variable [Fintype I] [DecidableEq A]

/-- The features in which two situations differ. -/
def differ (x x' : I → A) : Finset I := univ.filter fun i => x i ≠ x' i

/-- The inquiry into why `b` has happened in `x`, and something else in `x'`. -/
noncomputable def findCause (x x' : I → A) (b : B) : Inquiry (I → A) B (Option I) :=
  halve x' b (Nat.clog 2 (differ x x').card) (differ x x').toList x

theorem findCause_asks (f : (I → A) → B) (x x' : I → A) (b : B) :
    ((findCause x x' b).asked f).length = Nat.clog 2 (differ x x').card := halve_asks f _ _ _ _ _

/-- **A Surprise Leads to Its Cause**: take any world, and two situations in which something
different happens. If they differ in `d` features, then `log₂ d` questions, rounded up, find one of
these features that matters, whatever the world is like. -/
theorem surprise_finds_cause {f : (I → A) → B} {x x' : I → A} (h : f x ≠ f x') :
    ∃ i, (findCause x x' (f x)).result f = some i ∧ x i ≠ x' i ∧ Relevant f i := by
  have h1 : patched x' (differ x x').toList x = x' := by
    funext i
    by_cases h2 : x i = x' i <;> simp [patched, differ, h2]
  obtain ⟨i, hi, h2, h3⟩ := halve_finds (f := f) (x' := x') (b := f x)
    (Nat.clog 2 (differ x x').card) (differ x x').toList x
    (by rw [length_toList]; exact Nat.le_pow_clog one_lt_two _) rfl (by rw [h1]; exact h.symm)
  exact ⟨i, h2, by simpa [differ] using hi, h3⟩

omit [DecidableEq B] [Fintype I] [DecidableEq A] in
/-- **If Only One Thing Has Changed, a Surprise Names Its Cause** without any question. So
somebody who only watches can learn as well, if the world changes one thing at a time. -/
theorem one_thing_changed {f : (I → A) → B} {x x' : I → A} {i : I} (h : f x ≠ f x')
    (hi : ∀ j, j ≠ i → x j = x' j) : Relevant f i := by
  refine ⟨x, x' i, fun h1 => h ?_⟩
  rw [← h1]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, hi j hj]

/-- **Halving Is Best**: whoever finds the cause in every world asks at least `log₂ d` questions in
some world. -/
theorem halving_is_best {x x' : I → A} {T : ℕ} (p : Inquiry (I → A) Bool (Option I))
    (h : ∀ f : (I → A) → Bool, f x ≠ f x' → (p.asked f).length ≤ T ∧
      ∃ i, p.result f = some i ∧ x i ≠ x' i ∧ Relevant f i) :
    Nat.clog 2 (differ x x').card ≤ T := by
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  let F : I → (I → A) → Bool := fun i y => decide (y i = x i)
  have h1 : ∀ i ∈ differ x x', F i x ≠ F i x' := fun i hi => by
    have h2 : x' i ≠ x i := fun h2 => (mem_filter.mp hi).2 h2.symm
    simp [F, h2]
  have h2 := Inquiry.results_le F p (T := T) (J := differ x x') fun i hi => (h _ (h1 i hi)).1
  have h3 : ∀ i ∈ differ x x', p.result (F i) = some i := fun i hi => by
    obtain ⟨_, j, hj, _, y, a, h3⟩ := h _ (h1 i hi)
    rw [hj]
    by_contra h4
    have h5 : i ≠ j := fun h5 => h4 (by rw [h5])
    exact h3 (by simp [F, h5])
  rwa [card_image_of_injOn fun i hi j hj hij => by
    have hij : p.result (F i) = p.result (F j) := hij
    rw [h3 i hi, h3 j hj] at hij
    exact Option.some_injective _ hij, Fintype.card_bool] at h2

end Cause

/-! ## §3. Few surprises -/

section Learner

variable {I A B : Type*} [Fintype I] [DecidableEq I] [DecidableEq A] [DecidableEq B]
  {f : (I → A) → B} {xs : ℕ → I → A}

/-- Two situations look the same to somebody who looks only at the features in `S`. -/
def Alike (S : Finset I) (x x' : I → A) : Prop := ∀ i ∈ S, x i = x' i

/-- At the time `t` something else happens than in an earlier situation that looked the same. -/
def Surprise (f : (I → A) → B) (xs : ℕ → I → A) (S : Finset I) (t : ℕ) : Prop :=
  ∃ s < t, Alike S (xs s) (xs t) ∧ f (xs s) ≠ f (xs t)

open Classical in
/-- Whoever is surprised asks for the cause. -/
noncomputable def inquire (f : (I → A) → B) (xs : ℕ → I → A) (S : Finset I) (t : ℕ) :
    Inquiry (I → A) B (Option I) :=
  if h : Surprise f xs S t then findCause (xs h.choose) (xs t) (f (xs h.choose)) else .stop none

/-- The features that one looks at after `t` situations. One begins with none, and adds a feature
only after a surprise, namely the one that the inquiry has found. -/
noncomputable def learnt (f : (I → A) → B) (xs : ℕ → I → A) : ℕ → Finset I
  | 0 => ∅
  | t + 1 => learnt f xs t ∪ ((inquire f xs (learnt f xs t) t).result f).toFinset

private theorem learnt_succ (t : ℕ) (h : Surprise f xs (learnt f xs t) t) :
    ∃ i, i ∉ learnt f xs t ∧ Relevant f i ∧ learnt f xs (t + 1) = insert i (learnt f xs t) := by
  obtain ⟨_, h1, h2⟩ := h.choose_spec
  obtain ⟨i, h3, h4, h5⟩ := surprise_finds_cause h2
  refine ⟨i, fun hi => h4 (h1 i hi), h5, ?_⟩
  rw [learnt, inquire, dite_eq_left h, h3, Option.toFinset_some, union_comm, ← insert_eq]

private theorem learnt_same (t : ℕ) (h : ¬Surprise f xs (learnt f xs t) t) :
    learnt f xs (t + 1) = learnt f xs t := by
  rw [learnt, inquire, dite_eq_right h, Inquiry.result, Option.toFinset_none, union_empty]

/-- One looks only at what matters. -/
theorem learnt_relevant : ∀ t, ∀ i ∈ learnt f xs t, Relevant f i
  | 0, i, hi => by simp [learnt] at hi
  | t + 1, i, hi => by
    by_cases h : Surprise f xs (learnt f xs t) t
    · obtain ⟨j, _, h2, h3⟩ := learnt_succ t h
      rw [h3] at hi
      rcases mem_insert.mp hi with rfl | hi
      · exact h2
      · exact learnt_relevant t i hi
    · rw [learnt_same t h] at hi
      exact learnt_relevant t i hi

open Classical in
/-- **Few Surprises**: let what happens depend on the features in `K`, in any way, and let
situations come in any order. Then somebody who asks for the cause of each surprise is surprised at
most once for each feature in `K`, for ever. At all other times what happens is what has happened in
all earlier situations that look the same. -/
theorem few_surprises {K : Finset I} (hK : ∀ i, Relevant f i → i ∈ K) (T : ℕ) :
    ((range T).filter fun t => Surprise f xs (learnt f xs t) t).card ≤ K.card := by
  refine le_trans ?_ (card_le_card fun i hi => hK i (learnt_relevant (f := f) (xs := xs) T i hi))
  induction T with
  | zero => simp
  | succ T ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · obtain ⟨i, h1, _, h3⟩ := learnt_succ T h
      rw [h3, card_insert_of_notMem h1, card_insert_of_notMem (by simp)]
      exact Nat.add_le_add_right ih 1
    · rwa [learnt_same T h]

/-- **Few Questions**: in total they ask at most `k log₂ N` questions. -/
theorem few_questions {K : Finset I} (hK : ∀ i, Relevant f i → i ∈ K) (T : ℕ) :
    ∑ t ∈ range T, ((inquire f xs (learnt f xs t) t).asked f).length ≤
      K.card * Nat.clog 2 (Fintype.card I) := by
  classical
  refine le_trans ?_ (Nat.mul_le_mul_right _ (few_surprises (xs := xs) hK T))
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun t _ => ?_
  rw [inquire]
  split_ifs with h
  · rw [findCause_asks]
    exact Nat.clog_mono_right 2 (card_le_univ _)
  · simp [Inquiry.asked]

private theorem learnt_mono {s t : ℕ} (h : s ≤ t) : learnt f xs s ⊆ learnt f xs t :=
  monotone_nat_of_le_succ (f := learnt f xs) (fun t => by rw [learnt]; exact subset_union_left) h

open Classical in
/-- **Few New Cases**: at most `1 + a + … + a ^ k` times there is no earlier situation that looks
the same, if each feature has `a` values. -/
theorem few_new_cases [Fintype A] {K : Finset I} (hK : ∀ i, Relevant f i → i ∈ K) (T : ℕ) :
    ((range T).filter fun t => ∀ s < t, ¬Alike (learnt f xs t) (xs s) (xs t)).card ≤
      ∑ j ∈ range (K.card + 1), Fintype.card A ^ j := by
  rw [card_eq_sum_card_fiberwise (f := fun t => (learnt f xs t).card) (t := range (K.card + 1))
    fun t _ => mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le
      (card_le_card fun i hi => hK i (learnt_relevant t i hi))))]
  refine sum_le_sum fun j _ => ?_
  rcases Finset.eq_empty_or_nonempty (((range T).filter fun t =>
    ∀ s < t, ¬Alike (learnt f xs t) (xs s) (xs t)).filter fun t => (learnt f xs t).card = j)
    with h | ⟨t₀, h0⟩
  · rw [h]; simp
  have hj : (learnt f xs t₀).card = j := (mem_filter.mp h0).2
  have h1 : ∀ t, (learnt f xs t).card = j → learnt f xs t = learnt f xs t₀ := fun t ht => by
    rcases le_total t t₀ with h | h
    · exact eq_of_subset_of_card_le (learnt_mono h) (by rw [ht, hj])
    · exact (eq_of_subset_of_card_le (learnt_mono h) (by rw [ht, hj])).symm
  have h2 : Fintype.card (learnt f xs t₀ → A) = Fintype.card A ^ j := by
    rw [Fintype.card_fun, Fintype.card_coe, hj]
  rw [← h2, ← card_univ]
  refine card_le_card_of_injOn (fun t i => xs t i.1) (fun _ _ => mem_coe.mpr (mem_univ _))
    fun t ht t' ht' h => ?_
  have h3 := mem_filter.mp (mem_coe.mp ht)
  have h4 := mem_filter.mp (mem_coe.mp ht')
  have h5 : ∀ i ∈ learnt f xs t₀, xs t i = xs t' i := fun i hi => congrFun h ⟨i, hi⟩
  rcases lt_trichotomy t t' with h6 | h6 | h6
  · exact absurd (by rw [Alike, h1 t' h4.2]; exact h5) ((mem_filter.mp h4.1).2 t h6)
  · exact h6
  · exact absurd (by rw [Alike, h1 t h3.2]; exact fun i hi => (h5 i hi).symm)
      ((mem_filter.mp h3.1).2 t' h6)

end Learner

/-! ## §4. Examples -/

section Examples

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- For a sum of coins exactly the coins in the sum matter. -/
theorem relevant_sum {v : F → ZMod 2} {i : F} : Relevant (fun x => v ⬝ᵥ x) i ↔ v i ≠ 0 := by
  constructor
  · rintro ⟨x, a, h⟩ h1
    refine h (sum_congr rfl fun j _ => ?_)
    by_cases hj : j = i
    · subst hj; simp [h1]
    · simp [hj]
  · intro h
    refine ⟨0, 1, ?_⟩
    have h1 : Function.update (0 : F → ZMod 2) i 1 = Pi.single i 1 := rfl
    simpa [h1] using h

/-- **Watching and Asking**: let the coin `i` be a part of the sum, and let somebody look at any
coins except this one. Watching then tells them nothing at all. But if they turn over the coin `i`
and nothing else, the sum changes each time. For watching averages over everything else, and asking
holds it fixed. -/
theorem watching_and_asking {v : F → ZMod 2} {i : F} (hi : v i ≠ 0) {S : Finset F} (hS : i ∉ S) :
    tells (coins F) (odd v) (fun x => glance S fun j => (Pi.single j 1 : F → ZMod 2) ⬝ᵥ x) = 0 ∧
      ∀ x, v ⬝ᵥ Function.update x i (x i + 1) ≠ v ⬝ᵥ x := by
  constructor
  · rw [look_at_sums (fun j => (Pi.single j 1 : F → ZMod 2)), ite_eq_right]
    intro h
    have h1 : Submodule.span (ZMod 2) ((fun j => (Pi.single j 1 : F → ZMod 2)) '' S) ≤
        LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : F => ZMod 2) i) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      have h2 : i ≠ j := fun h2 => hS (h2 ▸ hj)
      simp [h2]
    exact hi (by simpa using h1 h)
  · intro x h
    have h1 : Function.update x i (x i + 1) = x + Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [h1, dotProduct_add, dotProduct_single, mul_one] at h
    exact hi (by simpa using h)

omit [DecidableEq F] in
/-- **Nobody Needs Much Less**: whoever finds out by questions which `k` of `N` coins are in a sum
needs `T` questions in some case, where `N choose k ≤ 2 ^ T`. -/
theorem sum_needs {k T : ℕ} (p : Inquiry (F → ZMod 2) (ZMod 2) (Finset F))
    (h : ∀ K : Finset F, K.card = k → p.result (fun x => ∑ i ∈ K, x i) = K ∧
      (p.asked fun x => ∑ i ∈ K, x i).length ≤ T) : (Fintype.card F).choose k ≤ 2 ^ T := by
  classical
  have h1 := Inquiry.results_le (fun (K : Finset F) (x : F → ZMod 2) => ∑ i ∈ K, x i) p
    (J := univ.powersetCard k) fun K hK => (h K (mem_powersetCard.mp hK).2).2
  rwa [card_image_of_injOn fun K hK K' hK' hKK => by
    have hKK : p.result (fun x => ∑ i ∈ K, x i) = p.result (fun x => ∑ i ∈ K', x i) := hKK
    rwa [(h K (mem_powersetCard.mp hK).2).1, (h K' (mem_powersetCard.mp hK').2).1] at hKK,
    card_powersetCard, card_univ, ZMod.card] at h1

/-- Let a world have a prime beat `p`, and let something change in it at all. Then it is as before
after `h` steps, at all times, just if `p` divides `h`. -/
theorem returns_iff {Y : Type*} {g : ℕ → Y} {p h : ℕ} (hp : p.Prime) (hg : Function.Periodic g p)
    (h0 : ∃ t, g t ≠ g 0) : Function.Periodic g h ↔ p ∣ h := by
  constructor
  · intro h1
    by_contra h2
    obtain ⟨t, ht⟩ := h0
    have h3 := (Nat.Prime.coprime_iff_not_dvd hp).mpr h2
    obtain ⟨z, hz1, hz2⟩ := Nat.chineseRemainder h3 t 0
    have h4 : g z = g t := by rw [← hg.map_mod_nat z, hz1, hg.map_mod_nat]
    have h5 : g z = g 0 := by rw [← h1.map_mod_nat z, hz2, h1.map_mod_nat]
    exact ht (h4.symm.trans h5)
  · rintro ⟨m, rfl⟩
    rw [mul_comm]
    exact hg.nat_mul m

/-- The same inquiry, if one puts each question in another way. -/
def Inquiry.reword {X X' B R : Type*} (φ : X → X') : Inquiry X B R → Inquiry X' B R
  | .stop r => .stop r
  | .ask x next => .ask (φ x) fun b => (next b).reword φ

theorem Inquiry.reword_spec {X X' B R : Type*} (φ : X → X') (f : X' → B) :
    ∀ p : Inquiry X B R, (p.reword φ).result f = p.result (fun x => f (φ x)) ∧
      ((p.reword φ).asked f).length = (p.asked fun x => f (φ x)).length
  | .stop _ => ⟨rfl, rfl⟩
  | .ask x next => by
    obtain ⟨h1, h2⟩ := (next (f (φ x))).reword_spec φ f
    exact ⟨h1, by simp only [reword, asked, List.length_cons, h2]⟩

/-- **Long Leaps Find a Prime Beat**: somebody who can ask whether the world is as before after `h`
steps, for any `h`, finds out which of `n` primes is its beat with `log₂ n` questions. They leap by
a product of half of the candidates. -/
theorem leaps_find_beat (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    ∃ inquiry : Inquiry ℕ Bool (Option Q), ∀ p : Q,
      inquiry.result (fun h => decide (p.1 ∣ h)) = some p ∧
      (inquiry.asked fun h => decide (p.1 ∣ h)).length = Nat.clog 2 Q.card := by
  let leap : (Q → Bool) → ℕ := fun x => ∏ q ∈ univ.filter fun q => x q = true, q.1
  have h1 : ∀ (p : Q) (x : Q → Bool), decide (p.1 ∣ leap x) = x p := fun p x => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨q, hq, h2⟩ := (Prime.dvd_finsetProd_iff (hQ p p.2).prime _).mp h
      have h3 : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hQ p p.2) (hQ q q.2)).mp h2)
      rw [h3]
      exact (mem_filter.mp hq).2
    · exact fun h => dvd_prod_of_mem (fun q : Q => q.1) (mem_filter.mpr ⟨mem_univ p, h⟩)
  refine ⟨(findCause (fun _ => false) (fun _ => true) false).reword leap, fun p => ?_⟩
  obtain ⟨h2, h3⟩ := Inquiry.reword_spec leap (fun h => decide (p.1 ∣ h))
    (findCause (fun _ : Q => false) (fun _ => true) false)
  simp only [h1] at h2 h3
  rw [h2, h3, findCause_asks]
  constructor
  · obtain ⟨i, h4, _, x, a, h5⟩ := surprise_finds_cause (f := fun x : Q → Bool => x p)
      (x := fun _ => false) (x' := fun _ => true) (by simp)
    rw [h4]
    by_contra h6
    have h7 : p ≠ i := fun h7 => h6 (by rw [h7])
    exact h5 (by simp [h7])
  · simp [differ]

end Examples

end Rati.Market
