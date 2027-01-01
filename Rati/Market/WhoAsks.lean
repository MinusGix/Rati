/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Concepts
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Who Asks the Easier Questions?

By `Concepts.lean` good features are answers to easier questions. This file asks where such
questions come from if there is no teacher.

* **§1 Any world.** Let `z` be something hidden, and let there be any list of questions. A few of
  the answers, at most `unclear z / g`, serve as well as `z` itself, up to `g` for each of the
  other questions (`few_answers_stand_in`). Whoever keeps all answers is in total at most
  `unclear z` more surprised than somebody who sees `z` (`memory_makes_up`). So few questions are
  hard (`count_your_mysteries`). Nothing is assumed about the world. It may be noisy.
* **§2 Sums.** If the questions share `d` hidden concepts of any size, then at most `d` questions
  are hard (`few_hard_questions`). Two open questions that share a missing concept explain each
  other, which one can see before either has been solved (`linked_mysteries`).
* **§3 Worlds made of small steps.** The height of a question is the number of hidden steps before
  it (`hidden_steps`, `hidden_steps_sharp`). If the world shows its steps, then somebody who tries
  to predict all of them finds out how each is made (`curiosity`).
* **§4 How often one looks.** A world can be easy for somebody who sees every eighth frame, and much
  harder for somebody who sees every seventh (`time_scales`, `good_times`, `bad_times`).

The counts of looks in §3 say how many candidates there are. They are not about the time that one
needs to check a candidate, and `Settles` is exact: §3 and §4 have no noise.
-/

namespace Rati.Market

open Finset
open scoped BigOperators Matrix

/-! ## §1. Few answers stand in for a hidden concept -/

section StandIn

variable {X A B C D Z : Type*} [Fintype X] [Fintype A] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] [Fintype Z] [DecidableEq Z] {μ : X → ℝ}

/-- How surprising it still is, on average, what `y` shows, for somebody who sees what `f` shows. -/
noncomputable def unclear (μ : X → ℝ) (y : X → A) (f : X → C) : ℝ :=
  leftover (fun x a => if y x = a then μ x else 0) f

/-- How surprising it is on average what `f` shows. -/
noncomputable def novelty (μ : X → ℝ) (f : X → C) : ℝ :=
  ∑ x, μ x * Real.log (1 / ∑ x' with f x' = f x, μ x')

theorem shown_law (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (y : X → A) :
    IsLaw fun x a => if y x = a then μ x else 0 where
  nonneg x a := by split_ifs <;> simp [h0]
  sum_one := by simp [h1]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
/-- It matters only which situations a look can tell apart. -/
theorem novelty_congr {f : X → C} {g : X → D} (h : ∀ x x', f x' = f x ↔ g x' = g x) :
    novelty μ f = novelty μ g := by
  simp only [novelty, h]

/-- **First One Thing, Then the Other**: what is unclear about `y` for somebody who sees `f` is the
difference between seeing both and seeing only `f`. -/
theorem unclear_eq (h0 : ∀ x, 0 ≤ μ x) (y : X → A) (f : X → C) :
    unclear μ y f = novelty μ (fun x => (f x, y x)) - novelty μ f := by
  rw [unclear, leftover, novelty, novelty, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (y x) (fun a _ ha => by simp [ha.symm]) (by simp), ite_eq_left rfl]
  rcases (h0 x).eq_or_lt with h | h
  · simp [← h]
  have h2 : shows (fun x a => if y x = a then μ x else 0) f (f x) (y x) =
      ∑ x' with (f x', y x') = (f x, y x), μ x' := by
    rw [shows, ← sum_filter, filter_filter]
    simp only [Prod.mk.injEq]
  have h3 : ∑ a, shows (fun x a => if y x = a then μ x else 0) f (f x) a =
      ∑ x' with f x' = f x, μ x' := by
    simp only [shows]
    rw [sum_comm]
    simp
  have h4 : 0 < ∑ x' with f x' = f x, μ x' := sum_pos' (fun x _ => h0 x) ⟨x, by simp, h⟩
  have h5 : 0 < ∑ x' with (f x', y x') = (f x, y x), μ x' :=
    sum_pos' (fun x _ => h0 x) ⟨x, by simp, h⟩
  rw [expects, h2, h3, one_div_div, one_div, one_div, Real.log_div h4.ne' h5.ne', Real.log_inv,
    Real.log_inv]
  ring

/-- **Each Side Tells the Other Equally Much**: what `z` tells about `y` is what `y` tells about
`z`. -/
theorem telling_symm (h0 : ∀ x, 0 ≤ μ x) (y : X → A) (z : X → Z) (f : X → C) :
    unclear μ y f - unclear μ y (fun x => (f x, z x)) =
      unclear μ z f - unclear μ z fun x => (f x, y x) := by
  rw [unclear_eq h0, unclear_eq h0, unclear_eq h0, unclear_eq h0,
    novelty_congr (f := fun x => ((f x, z x), y x)) (g := fun x => ((f x, y x), z x))
      fun x x' => by simp only [Prod.mk.injEq]; tauto]
  ring

variable {J : Type*} [Fintype J] [DecidableEq J] {y : J → X → A} {b : X → B} {z : X → Z}

/-- One sees what everybody sees, `b`, and also the answers in `S`. -/
def noted (b : X → B) (y : J → X → A) (S : Finset J) (x : X) : B × (J → Option A) :=
  (b x, glance S fun j => y j x)

/-- What one more answer takes away from what is unclear about `z`. -/
private theorem one_more_answer (h0 : ∀ x, 0 ≤ μ x) (S : Finset J) (j : J) :
    unclear μ (y j) (noted b y S) - unclear μ (y j) (fun x => (noted b y S x, z x)) =
      unclear μ z (noted b y S) - unclear μ z (noted b y (insert j S)) := by
  have h1 : ∀ x x', (noted b y S x', y j x') = (noted b y S x, y j x) ↔
      noted b y (insert j S) x' = noted b y (insert j S) x := fun x x' => by
    simp only [noted, Prod.mk.injEq, funext_iff, glance, mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun i => ?_⟩
      by_cases h4 : i = j
      · simp [h4, h3]
      · simpa [h4] using h2 i
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun i => ?_⟩, by simpa using h2 j⟩
      by_cases h4 : i ∈ S
      · simpa [h4] using h2 i
      · simp [h4]
  rw [telling_symm h0, unclear_eq h0 z, unclear_eq h0 z, unclear_eq h0 z, novelty_congr h1,
    novelty_congr (f := fun x => ((noted b y S x, y j x), z x))
      (g := fun x => (noted b y (insert j S) x, z x)) fun x x' => by
        rw [Prod.mk.injEq, h1, ← Prod.mk.injEq]]

omit [Fintype A] in
private theorem nothing_noted (h0 : ∀ x, 0 ≤ μ x) :
    unclear μ z (noted b y ∅) = unclear μ z b := by
  have h1 : ∀ x x', noted b y ∅ x' = noted b y ∅ x ↔ b x' = b x := fun x x' => by
    simp only [noted, Prod.mk.injEq, and_iff_left_iff_imp]
    exact fun _ => funext fun i => by simp [glance]
  rw [unclear_eq h0, unclear_eq h0, novelty_congr h1,
    novelty_congr (f := fun x => (noted b y ∅ x, z x)) (g := fun x => (b x, z x)) fun x x' => by
      rw [Prod.mk.injEq, h1, ← Prod.mk.injEq]]

variable [Finite B]

/-- **Few Answers Stand in for a Hidden Concept**: let `z` be anything that one does not see, in any
world, and let `y` be any list of questions. Then there are at most `unclear z / g` of them whose
answers serve as well as `z` itself: whoever knows these answers is at most `g` more surprised by
each of the others than somebody who sees `z`. So nobody has to find the concept itself. -/
theorem few_answers_stand_in (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (b : X → B)
    (y : J → X → A) (z : X → Z) {g : ℝ} (hg : 0 < g) :
    ∃ S : Finset J, S.card * g ≤ unclear μ z b ∧
      ∀ j, unclear μ (y j) (noted b y S) ≤ unclear μ (y j) (fun x => (b x, z x)) + g := by
  have h2 := nothing_noted (y := y) (b := b) (z := z) h0
  obtain ⟨S, -, hS⟩ := exists_min_image (univ : Finset (Finset J))
    (fun S => unclear μ z (noted b y S) + S.card * g) ⟨∅, mem_univ _⟩
  refine ⟨S, ?_, fun j => ?_⟩
  · have h3 := hS ∅ (mem_univ _)
    have h4 := leftover_nonneg (shown_law h0 h1 z) (noted b y S)
    rw [card_empty, Nat.cast_zero, zero_mul, add_zero, h2] at h3
    change 0 ≤ unclear μ z (noted b y S) at h4
    linarith
  · have h3 := hS (insert j S) (mem_univ _)
    have h4 : ((insert j S).card : ℝ) ≤ S.card + 1 := by exact_mod_cast card_insert_le j S
    have h5 := one_more_answer (y := y) (b := b) (z := z) h0 S j
    have h6 : unclear μ (y j) (fun x => (noted b y S x, z x)) ≤
        unclear μ (y j) fun x => (b x, z x) :=
      leftover_mono (shown_law h0 h1 (y j)) (fun x => (noted b y S x, z x))
        fun c : (B × (J → Option A)) × Z => (c.1.1, c.2)
    nlinarith

omit [Finite B] in
private theorem gains_le (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (b : X → B) {n : ℕ}
    (y : Fin n → X → A) (z : X → Z) :
    ∑ i, (unclear μ (y i) (noted b y (Iio i)) -
      unclear μ (y i) fun x => (noted b y (Iio i) x, z x)) ≤ unclear μ z b := by
  let T : ℕ → Finset (Fin n) := fun k => univ.filter fun i => i.1 < k
  have h2 : ∀ i : Fin n, unclear μ (y i) (noted b y (Iio i)) -
      unclear μ (y i) (fun x => (noted b y (Iio i) x, z x)) =
        unclear μ z (noted b y (T i)) - unclear μ z (noted b y (T (i + 1))) := fun i => by
    have h3 : T i = Iio i := by ext j; simp [T]
    have h4 : T (i + 1) = insert i (Iio i) := by
      ext j
      simp only [T, mem_filter, mem_univ, true_and, mem_insert, mem_Iio, Fin.ext_iff, Fin.lt_def]
      lia
    rw [h3, h4]
    exact one_more_answer h0 (Iio i) i
  have h3 : T 0 = ∅ := by simp [T]
  have h4 : 0 ≤ unclear μ z (noted b y (T n)) := leftover_nonneg (shown_law h0 h1 z) _
  simp only [h2]
  rw [Fin.sum_univ_eq_sum_range (fun k => unclear μ z (noted b y (T k)) -
    unclear μ z (noted b y (T (k + 1)))), sum_range_sub', h3, nothing_noted h0]
  linarith

/-- **Memory Makes Up for a Missing Concept**: let questions come one after the other, in any order,
and remember all answers. Then one is in total at most `unclear z` more surprised than somebody who
sees the hidden `z` from the start. This holds for every `z`, and for as many questions as one
likes. -/
theorem memory_makes_up (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (b : X → B) {n : ℕ}
    (y : Fin n → X → A) (z : X → Z) :
    ∑ i, unclear μ (y i) (noted b y (Iio i)) ≤
      ∑ i, unclear μ (y i) (fun x => (b x, z x)) + unclear μ z b := by
  have h2 := gains_le h0 h1 b y z
  have h3 := sum_le_sum fun i (_ : i ∈ univ) =>
    leftover_mono (shown_law h0 h1 (y i)) (fun x => (noted b y (Iio i) x, z x))
      fun c : (B × (Fin n → Option A)) × Z => (c.1.1, c.2)
  rw [sum_sub_distrib] at h2
  change ∑ i, unclear μ (y i) (fun x => (noted b y (Iio i) x, z x)) ≤
    ∑ i, unclear μ (y i) (fun x => (b x, z x)) at h3
  linarith

/-- **Count Your Mysteries**: call a question hard if the hidden `z` would tell at least `g` about
it that no earlier answer tells. Then at most `unclear z / g` questions are hard. So `n` hard
questions show that at least `n g` is hidden. -/
theorem count_your_mysteries (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (b : X → B) {n : ℕ}
    (y : Fin n → X → A) (z : X → Z) (g : ℝ) [DecidablePred fun i : Fin n =>
      unclear μ (y i) (fun x => (noted b y (Iio i) x, z x)) + g ≤
        unclear μ (y i) (noted b y (Iio i))] :
    (univ.filter fun i : Fin n => unclear μ (y i) (fun x => (noted b y (Iio i) x, z x)) + g ≤
      unclear μ (y i) (noted b y (Iio i))).card * g ≤ unclear μ z b := by
  refine le_trans ?_ (gains_le h0 h1 b y z)
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun i _ _ => sub_nonneg.mpr (leftover_mono (shown_law h0 h1 (y i))
      (fun x => (noted b y (Iio i) x, z x)) Prod.fst))
  have := (mem_filter.mp hi).2
  linarith

/-- What is unclear about a concept is at most the logarithm of the number of its values. -/
theorem unclear_le_log (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (z : X → Z) (b : X → B) :
    unclear μ z b ≤ Real.log (Fintype.card Z) := leftover_le_log (shown_law h0 h1 z) b

end StandIn

/-! ## §2. Hard questions come from few concepts -/

section Sums

variable {F G : Type*} [Fintype F] [DecidableEq F] [DecidableEq G]

omit [Fintype F] in
private theorem sum_of_coins {L : G → F → ZMod 2} {e : F → G} (he : ∀ i, L (e i) = Pi.single i 1)
    [Fintype F] (u : F → ZMod 2) :
    u ∈ Submodule.span (ZMod 2) (L '' (univ.filter fun i => u i ≠ 0).image e) := by
  have h1 : u = ∑ i ∈ univ.filter fun i => u i ≠ 0, u i • (Pi.single i 1 : F → ZMod 2) := by
    rw [sum_filter_of_ne (p := fun i => u i ≠ 0) fun i _ h h0 => h (by rw [h0, zero_smul])]
    funext i
    simp [Pi.single_apply]
  rw [h1]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨e i, by simpa using ⟨i, by simpa [Pi.single_apply] using hi, rfl⟩, he i⟩

/-- **Hard Questions Come From Few Concepts**: let each question ask for a sum of hidden concepts,
which may have any size, and of up to `a` coins that are peculiar to it. If there are `d`
independent concepts, then at most `d` of the questions are hard for somebody who keeps the
answers. This holds for every order of the questions, and for as many of them as one likes. -/
theorem few_hard_questions {C : Submodule (ZMod 2) (F → ZMod 2)} {a : ℕ} {v : ℕ → F → ZMod 2}
    (hv : ∀ i, ∃ u : F → ZMod 2, (univ.filter fun j => u j ≠ 0).card ≤ a ∧ v i - u ∈ C) (n : ℕ)
    [DecidablePred fun i => ¬Within (Module.finrank (ZMod 2) C +
      (Module.finrank (ZMod 2) C + 1) * a) (learned v i) (v i)] :
    ((range n).filter fun i => ¬Within (Module.finrank (ZMod 2) C +
      (Module.finrank (ZMod 2) C + 1) * a) (learned v i) (v i)).card ≤
        Module.finrank (ZMod 2) C := by
  classical
  set d := Module.finrank (ZMod 2) C
  choose u hu hc using hv
  let H : ℕ → Finset ℕ := fun n =>
    (range n).filter fun i => ¬Within (d + (d + 1) * a) (learned v i) (v i)
  let W : ℕ → Submodule (ZMod 2) (F → ZMod 2) := fun n =>
    Submodule.span (ZMod 2) ((fun i => v i - u i) '' H n)
  have hW : ∀ n, W n ≤ C := fun n => Submodule.span_le.mpr (by
    rintro _ ⟨i, _, rfl⟩
    exact hc i)
  have hd : ∀ n, Module.finrank (ZMod 2) (W n) ≤ d := fun n => Submodule.finrank_mono (hW n)
  suffices key : ∀ n, (H n).card ≤ Module.finrank (ZMod 2) (W n) by
    convert (key n).trans (hd n)
  intro n
  induction n with
  | zero => simp [H]
  | succ n ih =>
    by_cases hn : Within (d + (d + 1) * a) (learned v n) (v n)
    · have h1 : H (n + 1) = H n := by simp [H, range_add_one, filter_insert, hn]
      have h2 : W (n + 1) = W n := by simp only [W, h1]
      rw [h1, h2]
      exact ih
    have h1 : H (n + 1) = insert n (H n) := by simp [H, range_add_one, filter_insert, hn]
    have h2 : v n - u n ∉ W n := fun h2 => hn (by
      -- All hard answers so far, their peculiar coins and those of the new question are enough.
      let K : Finset (Fin n) := univ.filter fun i => i.1 ∈ H n
      let P : ℕ → Finset F := fun i => univ.filter fun j => u i j ≠ 0
      let S : Finset (F ⊕ Fin n) := K.image Sum.inr ∪
        ((insert n (H n)).biUnion P).image Sum.inl
      have hK : K.card ≤ (H n).card :=
        card_le_card_of_injOn (fun i => i.1) (fun i hi => (mem_filter.mp hi).2)
          fun i _ j _ h => Fin.ext h
      have hH : (H n).card ≤ d := ih.trans (hd n)
      have hS : S.card ≤ d + (d + 1) * a := by
        refine (card_union_le _ _).trans (add_le_add (card_image_le.trans (hK.trans hH)) ?_)
        refine card_image_le.trans ((card_biUnion_le_card_mul _ _ a fun i _ => hu i).trans ?_)
        exact Nat.mul_le_mul_right a ((card_insert_le _ _).trans (Nat.add_le_add_right hH 1))
      have hP : ∀ i ∈ insert n (H n), u i ∈ Submodule.span (ZMod 2) (learned v n '' S) :=
        fun i hi => by
          refine Submodule.span_mono (Set.image_mono ?_)
            (sum_of_coins (L := learned v n) (e := Sum.inl) (fun _ => rfl) (u i))
          exact_mod_cast (image_subset_image (subset_biUnion_of_mem P hi)).trans subset_union_right
      have hV : W n ≤ Submodule.span (ZMod 2) (learned v n '' S) := Submodule.span_le.mpr (by
        rintro _ ⟨i, hi, rfl⟩
        have h3 : i < n := mem_range.mp (mem_filter.mp hi).1
        refine Submodule.sub_mem _ (Submodule.subset_span ⟨Sum.inr ⟨i, h3⟩, ?_, rfl⟩)
          (hP i (mem_insert_of_mem hi))
        have h4 : (⟨i, h3⟩ : Fin n) ∈ K := by simpa [K] using hi
        simp [S, h4])
      refine ⟨S, hS, ?_⟩
      have h5 := Submodule.add_mem _ (hV h2) (hP n (mem_insert_self _ _))
      rwa [sub_add_cancel] at h5)
    have h3 : W (n + 1) = W n ⊔ Submodule.span (ZMod 2) {v n - u n} := by
      simp only [W, h1, coe_insert, Set.image_insert_eq]
      rw [Submodule.span_insert, sup_comm]
    rw [h1, card_insert_of_notMem (by simp [H]), h3, Submodule.finrank_sup_span_singleton h2]
    exact Nat.add_le_add_right ih 1

omit [Fintype F] [DecidableEq F] in
/-- **Two Mysteries That Explain Each Other**: suppose that one cannot answer `v` from what one
knows, but that it takes only the features in `S` if one also knows the answer `L i` to another
question. Then the two questions are the same one up to what is in `S`. So whatever makes one of
them hard makes the other one hard, and one can notice this before one has solved either. -/
theorem linked_mysteries {L : G → F → ZMod 2} {S : Finset G} {i : G} {v : F → ZMod 2}
    (h1 : v ∉ Submodule.span (ZMod 2) (L '' S))
    (h2 : v ∈ Submodule.span (ZMod 2) (L '' (insert i S : Finset G))) :
    v - L i ∈ Submodule.span (ZMod 2) (L '' S) := by
  rw [coe_insert, Set.image_insert_eq] at h2
  obtain ⟨a, w, hw, rfl⟩ := Submodule.mem_span_insert.mp h2
  have h3 : a = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    refine this a fun h3 => h1 ?_
    rwa [h3, zero_smul, zero_add]
  rw [h3, one_smul, add_sub_cancel_left]
  exact hw

end Sums

/-! ## §3. The world asks by showing its steps -/

section Steps

variable {X A T : Type*}

/-- Whoever knows the things in `S` knows `y`. -/
def Settles (thing : T → X → A) (S : Finset T) (y : X → A) : Prop :=
  ∀ x x', (∀ i ∈ S, thing i x = thing i x') → y x = y x'

/-- Going back from the thing `n` to what it was made from, and so on, one meets something visible
after at most `h` steps. -/
def Behind (visible : Set T) (parts : T → Finset T) : ℕ → T → Prop
  | 0, n => n ∈ visible
  | h + 1, n => n ∈ visible ∨ ∀ m ∈ parts n, Behind visible parts h m

variable {l : ℕ}

/-- **The Height of a Question Is What Is Hidden Before It**: in a world that makes each thing from
at most `l` others, by any rule, let at most `h` hidden steps come one after the other before the
thing `n`. Then up to `l ^ (h + 1)` visible things are enough to know it. So if the world shows all
its steps, `l` are enough. -/
theorem hidden_steps {thing : T → X → A} {parts : T → Finset T} {visible : Set T}
    (hp : ∀ n, Settles thing (parts n) (thing n))
    (hl : ∀ n, (parts n).card ≤ l) (h1 : 1 ≤ l) {h : ℕ} {n : T}
    (hn : ∀ m ∈ parts n, Behind visible parts h m) :
    ∃ S : Finset T, ↑S ⊆ visible ∧ S.card ≤ l ^ (h + 1) ∧ Settles thing S (thing n) := by
  classical
  have join : ∀ {k : ℕ} {n : T}, (∀ m ∈ parts n, ∃ S : Finset T, ↑S ⊆ visible ∧ S.card ≤ k ∧
      Settles thing S (thing m)) → ∃ S : Finset T, ↑S ⊆ visible ∧ S.card ≤ l * k ∧
        Settles thing S (thing n) := by
    intro k n hm
    choose! S hS hk hs using hm
    refine ⟨(parts n).biUnion S, ?_, (card_biUnion_le_card_mul _ _ k hk).trans
      (Nat.mul_le_mul_right k (hl n)), fun x x' hx => hp n x x' fun m hm => hs m hm x x' fun i hi =>
        hx i (mem_biUnion.mpr ⟨m, hm, hi⟩)⟩
    intro i hi
    obtain ⟨m, hm, h2⟩ := mem_biUnion.mp (mem_coe.mp hi)
    exact hS m hm h2
  have key : ∀ h m, Behind visible parts h m → ∃ S : Finset T, ↑S ⊆ visible ∧ S.card ≤ l ^ h ∧
      Settles thing S (thing m) := by
    have base : ∀ h m, m ∈ visible → ∃ S : Finset T, ↑S ⊆ visible ∧ S.card ≤ l ^ h ∧
        Settles thing S (thing m) := fun h m hm =>
      ⟨{m}, by simpa using hm, by simpa using Nat.one_le_pow h l h1, fun x x' hx => hx m (by simp)⟩
    intro h
    induction h with
    | zero => exact base 0
    | succ h ih =>
      rintro m (hm | hm)
      · exact base _ m hm
      · rw [pow_succ']
        exact join fun m' hm' => ih m' (hm m' hm')
  rw [pow_succ']
  exact join fun m hm => key h m (hn m hm)

/-- The sum of `l ^ k` cells, namely of the block number `i`. -/
private def block (l : ℕ) (t : ℕ × ℕ) (x : ℕ → ZMod 2) : ZMod 2 :=
  ∑ j ∈ range (l ^ t.1), x (t.2 * l ^ t.1 + j)

private theorem sum_blocks (f : ℕ → ZMod 2) (c : ℕ) : ∀ m, ∑ j ∈ range (m * c), f j =
    ∑ r ∈ range m, ∑ j ∈ range c, f (r * c + j)
  | 0 => by simp
  | m + 1 => by rw [Nat.succ_mul, sum_range_add, sum_range_succ, sum_blocks f c m]

/-- **Hidden Steps Can Cost That Much**: there are worlds in which one needs all `l ^ (h + 1)`
visible things to know a thing behind `h` hidden steps. -/
theorem hidden_steps_sharp (h1 : 1 ≤ l) (h : ℕ) :
    ∃ (thing : ℕ × ℕ → (ℕ → ZMod 2) → ZMod 2) (parts : ℕ × ℕ → Finset (ℕ × ℕ))
      (visible : Set (ℕ × ℕ)) (n : ℕ × ℕ), (∀ n, Settles thing (parts n) (thing n)) ∧
      (∀ n, (parts n).card ≤ l) ∧ (∀ m ∈ parts n, Behind visible parts h m) ∧
      ∀ S : Finset (ℕ × ℕ), ↑S ⊆ visible → Settles thing S (thing n) → l ^ (h + 1) ≤ S.card := by
  let parts : ℕ × ℕ → Finset (ℕ × ℕ) := fun t => match t with
    | (0, i) => {(0, i)}
    | (k + 1, i) => (range l).image fun r => (k, i * l + r)
  refine ⟨block l, parts, {t | t.1 = 0}, (h + 1, 0), ?_, ?_, ?_, fun S hS hn => ?_⟩
  · rintro ⟨_ | k, i⟩ x x' hx
    · exact hx (0, i) (by simp [parts])
    · have h2 : ∀ x, block l (k + 1, i) x = ∑ r ∈ range l, block l (k, i * l + r) x := fun x => by
        simp only [block]
        rw [pow_succ', sum_blocks]
        refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => congrArg x ?_
        ring
      rw [h2, h2]
      exact sum_congr rfl fun r hr => hx _ (mem_image_of_mem _ hr)
  · rintro ⟨_ | k, i⟩
    · simpa [parts] using h1
    · exact card_image_le.trans (card_range l).le
  · have key : ∀ k i, Behind {t : ℕ × ℕ | t.1 = 0} parts k (k, i) := by
      intro k
      induction k with
      | zero => exact fun i => rfl
      | succ k ih =>
        refine fun i => Or.inr fun m hm => ?_
        obtain ⟨r, _, rfl⟩ := mem_image.mp hm
        exact ih _
    intro m hm
    obtain ⟨r, _, rfl⟩ := mem_image.mp hm
    exact key _ _
  · have h2 : (range (l ^ (h + 1))).image (fun j => (0, j)) ⊆ S := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
      by_contra h3
      have h4 := hn 0 (Pi.single j 1) fun t ht => by
        obtain ⟨k, i⟩ := t
        obtain rfl : k = 0 := hS ht
        have h5 : i ≠ j := fun h5 => h3 (h5 ▸ ht)
        simp [block, h5]
      simp [block, Pi.single_apply, mem_range.mp hj] at h4
    have h3 := card_le_card h2
    rwa [card_image_of_injective _ fun a b h => (Prod.mk.inj h).2, card_range] at h3

/-- **Curiosity Supplies the Ladder**: in a world that makes each thing from at most `l` earlier
ones, and shows all of them, let somebody try to predict everything they see. To find out how each
of the first `n` things is made, they have at most `n ^ (l + 1)` candidates to check in total. -/
theorem curiosity {thing : ℕ → X → A} {parts : ℕ → Finset ℕ}
    (hp : ∀ n, Settles thing (parts n) (thing n)) (hl : ∀ n, (parts n).card ≤ l)
    (he : ∀ n, parts n ⊆ range n) (n : ℕ) :
    ∃ 𝒮 : ℕ → Finset (Finset ℕ), (∀ i < n, ∃ S ∈ 𝒮 i, Settles thing S (thing i)) ∧
      ∑ i ∈ range n, (𝒮 i).card ≤ n ^ (l + 1) := by
  classical
  refine ⟨fun i => (range i).powerset.filter fun S => S.card ≤ l, fun i _ =>
    ⟨parts i, by simpa using ⟨he i, hl i⟩, hp i⟩, ?_⟩
  rw [pow_succ']
  refine (sum_le_card_nsmul _ _ (n ^ l) fun i hi => ?_).trans (by simp)
  have h1 : ((range i).powerset.filter fun S => S.card ≤ l).card ≤
      (univ.filter fun T : Finset (Fin i) => T.card ≤ l).card := by
    refine card_le_card_of_injOn (fun S => univ.filter fun j : Fin i => j.1 ∈ S)
      (fun S hS => ?_) fun S hS S' hS' h => ?_
    · have h2 := (mem_filter.mp hS).2
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact (card_le_card_of_injOn (fun j : Fin i => j.1) (fun j hj => (mem_filter.mp hj).2)
        fun a _ b _ h => Fin.ext h).trans h2
    · have h2 := mem_powerset.mp (mem_filter.mp hS).1
      have h3 := mem_powerset.mp (mem_filter.mp hS').1
      ext j
      constructor
      · intro hj
        have h4 := mem_range.mp (h2 hj)
        have h5 : (⟨j, h4⟩ : Fin i) ∈ univ.filter fun j : Fin i => j.1 ∈ S := by simpa using hj
        have h6 : (⟨j, h4⟩ : Fin i) ∈ univ.filter fun j : Fin i => j.1 ∈ S' := by
          simpa only [h] using h5
        simpa using h6
      · intro hj
        have h4 := mem_range.mp (h3 hj)
        have h5 : (⟨j, h4⟩ : Fin i) ∈ univ.filter fun j : Fin i => j.1 ∈ S' := by simpa using hj
        have h6 : (⟨j, h4⟩ : Fin i) ∈ univ.filter fun j : Fin i => j.1 ∈ S := by
          simpa only [h] using h5
        simpa using h6
  refine (h1.trans (card_looks_le l)).trans (Nat.pow_le_pow_left ?_ l)
  simpa using mem_range.mp hi

end Steps

/-! ## §4. How often one looks -/

section Frames

/-- A world of cells. In each step a cell becomes the sum of itself and its right neighbour. This is
what the cells show after `h` steps if they show `x` now. -/
def later : ℕ → (ℕ → ZMod 2) → ℕ → ZMod 2
  | 0, x => x
  | h + 1, x => fun i => later h x i + later h x (i + 1)

/-- Somebody who sees only every `h`-th frame meets the same question again and again. -/
theorem later_add (h : ℕ) (x : ℕ → ZMod 2) : ∀ k, later (k + h) x = later k (later h x)
  | 0 => by rw [zero_add, later]
  | k + 1 => by
    funext i
    rw [Nat.add_right_comm]
    simp only [later, later_add h x k]

theorem later_eq (x : ℕ → ZMod 2) : ∀ h i,
    later h x i = ∑ j ∈ range (h + 1), (h.choose j : ZMod 2) * x (i + j)
  | 0, i => by simp [later]
  | h + 1, i => by
    have h1 : ∑ j ∈ range (h + 1), (h.choose j : ZMod 2) * x (i + j) =
        ∑ j ∈ range (h + 1), (h.choose (j + 1) : ZMod 2) * x (i + (j + 1)) + x i := by
      have h2 := sum_range_succ (fun j => (h.choose j : ZMod 2) * x (i + j)) (h + 1)
      rw [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, sum_range_succ'] at h2
      simpa using h2.symm
    change later h x i + later h x (i + 1) = _
    rw [later_eq x h i, later_eq x h (i + 1), h1, sum_range_succ' _ (h + 1)]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right,
      Nat.cast_one, one_mul, add_zero]
    have h3 : ∀ j, i + 1 + j = i + (j + 1) := fun j => by ring
    simp only [h3]
    ring

/-- The cells on which a cell depends after `h` steps, counted from this cell. -/
def origins (h : ℕ) : Finset ℕ := (range (h + 1)).filter fun j => (h.choose j : ZMod 2) ≠ 0

theorem mem_origins {h j : ℕ} : j ∈ origins h ↔ (h.choose j : ZMod 2) ≠ 0 := by
  rw [origins, mem_filter, mem_range, and_iff_right_iff_imp]
  intro h1
  by_contra h2
  exact h1 (by rw [Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero])

/-- There are `2 ^ s` of these cells if `h` has `s` ones in binary. This is Glaisher's count of the
odd numbers in a row of Pascal's triangle. -/
theorem card_origins (h : ℕ) : (origins h).card = 2 ^ (Nat.digits 2 h).sum := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · decide
    have h1 : origins h = (origins (h / 2) ×ˢ range (h % 2 + 1)).image fun t => 2 * t.1 + t.2 := by
      have h2 : ∀ k, k ∈ origins h ↔ k / 2 ∈ origins (h / 2) ∧ k % 2 ≤ h % 2 := fun k => by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have h3 := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
          (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := h) (k := k) (p := 2))
        rw [mem_origins, mem_origins, h3, Nat.cast_mul]
        rcases Nat.mod_two_eq_zero_or_one h with h4 | h4 <;>
          rcases Nat.mod_two_eq_zero_or_one k with h5 | h5 <;> simp [h4, h5]
      ext k
      simp only [h2, mem_image, mem_product, mem_range, Prod.exists]
      constructor
      · rintro ⟨h3, h4⟩
        exact ⟨k / 2, k % 2, ⟨h3, by lia⟩, by lia⟩
      · rintro ⟨a, b, ⟨h3, h4⟩, rfl⟩
        have h5 : (2 * a + b) / 2 = a := by lia
        exact ⟨by rwa [h5], by lia⟩
    rw [h1, card_image_of_injOn, card_product, card_range, ih _ (by lia),
      Nat.digits_def' one_lt_two h0, List.sum_cons, pow_add, mul_comm]
    · rcases Nat.mod_two_eq_zero_or_one h with h4 | h4 <;> simp [h4]
    · rintro ⟨a, b⟩ h2 ⟨c, d⟩ h3 h4
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at h2 h3 h4
      have := Nat.mod_lt h two_pos
      exact Prod.ext (by simp only; lia) (by simp only; lia)

/-- **How Often One Looks Decides How Hard It Is**: somebody who sees every `h`-th frame of this
world can predict a cell from `l` cells of the last frame just if `l` is at least `2 ^ s`, where `s`
is the number of ones of `h` in binary. -/
theorem time_scales {l : ℕ} (h i : ℕ) : (∃ S : Finset ℕ, S.card ≤ l ∧
    Settles (fun j (x : ℕ → ZMod 2) => x j) S fun x => later h x i) ↔
      2 ^ (Nat.digits 2 h).sum ≤ l := by
  have h1 : ((origins h).image fun j => i + j).card = 2 ^ (Nat.digits 2 h).sum := by
    rw [card_image_of_injective _ (add_right_injective i), card_origins]
  have h2 : ∀ x, later h x i = ∑ j ∈ origins h, (h.choose j : ZMod 2) * x (i + j) := fun x => by
    rw [later_eq, origins]
    exact (sum_filter_of_ne (p := fun j => (h.choose j : ZMod 2) ≠ 0) fun j _ h3 h4 =>
      h3 (by rw [h4, zero_mul])).symm
  constructor
  · rintro ⟨S, hS, h3⟩
    rw [← h1]
    refine (card_le_card fun k hk => ?_).trans hS
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    by_contra h4
    have h5 := h3 0 (Pi.single (i + j) 1) fun k hk => by
      have h6 : k ≠ i + j := fun h6 => h4 (h6 ▸ hk)
      simp [h6]
    simp only [h2, Pi.zero_apply, mul_zero, sum_const_zero] at h5
    rw [sum_eq_single j (fun k _ hk => by simp [hk]) fun h6 => absurd hj h6] at h5
    exact mem_origins.mp hj (by simpa using h5.symm)
  · intro h3
    refine ⟨(origins h).image fun j => i + j, h1.trans_le h3, fun x x' hx => ?_⟩
    simp only [h2]
    exact sum_congr rfl fun j hj => congrArg _ (hx _ (mem_image_of_mem _ hj))

/-- **Every Eighth Frame Is as Easy as Every Frame**: for a power of two, two cells are enough. -/
theorem good_times {l : ℕ} (k i : ℕ) : (∃ S : Finset ℕ, S.card ≤ l ∧
    Settles (fun j (x : ℕ → ZMod 2) => x j) S fun x => later (2 ^ k) x i) ↔ 2 ≤ l := by
  have h1 : ∀ k, (Nat.digits 2 (2 ^ k)).sum = 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.digits_def' one_lt_two (by positivity), pow_succ', Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ two_pos, List.sum_cons, ih]
  rw [time_scales, h1, pow_one]

/-- **Every Seventh Frame Is Much Harder**: for one step less, one needs `2 ^ k` cells at once. -/
theorem bad_times {l : ℕ} (k i : ℕ) : (∃ S : Finset ℕ, S.card ≤ l ∧
    Settles (fun j (x : ℕ → ZMod 2) => x j) S fun x => later (2 ^ k - 1) x i) ↔ 2 ^ k ≤ l := by
  have h1 : ∀ k, (Nat.digits 2 (2 ^ k - 1)).sum = k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := Nat.one_le_two_pow (n := k)
      have h3 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ']; lia
      rw [h3, Nat.digits_def' one_lt_two (by lia)]
      have h4 : (2 * (2 ^ k - 1) + 1) % 2 = 1 := by lia
      have h5 : (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 := by lia
      rw [h4, h5, List.sum_cons, ih, add_comm]
  rw [time_scales, h1]

end Frames

end Rati.Market
