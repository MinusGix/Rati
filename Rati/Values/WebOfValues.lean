/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Rati.Values.MadeOrFound

/-!
# A Web of Values

In `MadeOrFound` a value stays open if it returns to something that stays. But to what? A natural
answer is: to the other values of the same person. This file asks whether values can hold each
other.

There are several values, and each leans on others: after every answer it moves to an average of
them. One may ask about any of them, in any order, which may depend on the answers.

* **§1 What is anchored.** However values lean on each other, there is a weighted sum of them that
  nothing brings back (`no_web_holds_itself`). A value is anchored if and only if it leads to
  something that does not lead back to it (`unprotected_iff`).
* **§2 Holding together is inertia, and no anchor.** An answer moves this sum by the weight of the
  value that one asks about (`whole_uses_up`). So it does not matter whether one asks about one
  value or about all in turn. The person closes in the end (`web_closes`, `mutual_web_closes`), but
  with `k` equal values this takes `k ^ 2` times as many questions (`web_is_slow`). So it is
  gentler to ask about the parts of something than about the whole (`parts_are_gentler`).
* **§3 What looks anchored, and what is.** Each value stays near the others (`each_stays_near`),
  and so each of them looks anchored while all of them move together. Something that does not lean
  back holds the values that lean on it for ever (`ground_holds`), and the more inertia there is,
  the weaker it may be (`weak_ground_holds`).

## Background

Without the questions this is the model of DeGroot for people who listen to each other, and §1 is
the distinction between recurrent and transient states of a Markov chain. Networks of values that
are moved by their own answers are known as interacting reinforced stochastic processes (Aletti,
Crimaldi and Ghiglietti, 2017).

## What is not covered

Values pull each other to the same level. If they hold each other at different levels, the sum is
kept as long as no value comes to `0` or `1`, and everything that only needs `KeepsSum` still
applies. The ties do not change, and an answer moves only the value that one asks about before the
others follow.
-/

namespace Rati.Values.WebOfValues

open Finset Matrix MadeOrFound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## §1. Values that lean on each other -/

/-- The value `i` is asked about, and the answer `b` moves it by the fraction `s`. -/
def answered (s : ℝ) (v : ι → ℝ) (i : ι) (b : Bool) : ι → ℝ :=
  Function.update v i (nudge s (v i) b)

/-- The values of a person after the answers `h`. The question after the answers `h` is `q h`. After
each answer every value `i` moves to an average of all values, with the weight `W i j` on the value
`j`. So `W i j` says how much `i` leans on `j`. -/
def web (W : Matrix ι ι ℝ) (s : ℝ) (q : List Bool → ι) (v₀ : ι → ℝ) : List Bool → ι → ℝ
  | [] => v₀
  | b :: h => W *ᵥ answered s (web W s q v₀ h) (q h) b

/-- Weights that the web keeps: leaning on each other does not change the weighted sum. -/
structure Kept (W : Matrix ι ι ℝ) (w : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  sum_one : ∑ i, w i = 1
  keeps : w ᵥ* W = w

/-- One value leads to another one if it leans on it, or on something that leads to it. -/
def Leads (W : Matrix ι ι ℝ) : ι → ι → Prop := Relation.ReflTransGen fun i j => 0 < W i j

section Weights

variable {W : Matrix ι ι ℝ} {w : ι → ℝ}

/-- **No Web Holds Itself**: however values lean on each other, there is a weighted sum of them that
this leaves alone. So nothing brings it back. -/
theorem no_web_holds_itself [Nonempty ι] (hW : W ∈ rowStochastic ℝ ι) : ∃ w, Kept W w := by
  have h1 : (W - 1).det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    exact ⟨1, one_ne_zero, by rw [sub_mulVec, hW.2, one_mulVec, sub_self]⟩
  obtain ⟨x, hx, h2⟩ := exists_vecMul_eq_zero_iff.mpr h1
  rw [vecMul_sub, vecMul_one, sub_eq_zero] at h2
  have h3 : ∀ j, |x j| ≤ ∑ i, |x i| * W i j := fun j => by
    conv_lhs => rw [← h2]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hW.1 i j)]
  have h4 : ∑ j, |x j| = ∑ j, ∑ i, |x i| * W i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← mul_sum, sum_row_of_mem_rowStochastic hW, mul_one]
  have h5 := (sum_eq_sum_iff_of_le fun j _ => h3 j).mp h4
  have h6 : 0 < ∑ i, |x i| := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact sum_pos' (fun i _ => abs_nonneg _) ⟨i, mem_univ i, abs_pos.mpr hi⟩
  refine ⟨fun i => |x i| / ∑ i, |x i|, fun i => by positivity, ?_, funext fun j => ?_⟩
  · rw [← sum_div, div_self h6.ne']
  · simp only [vecMul, dotProduct]
    rw [h5 j (mem_univ j), sum_div]
    exact sum_congr rfl fun i _ => by ring

theorem Kept.spreads (hw : Kept W w) (hW : W ∈ rowStochastic ℝ ι) {i j : ι} (hi : 0 < w i)
    (h : 0 < W i j) : 0 < w j := by
  rw [← hw.keeps]
  exact sum_pos' (fun a _ => mul_nonneg (hw.nonneg a) (hW.1 a j)) ⟨i, mem_univ i, mul_pos hi h⟩

theorem Kept.leads (hw : Kept W w) (hW : W ∈ rowStochastic ℝ ι) {i j : ι} (hi : 0 < w i)
    (h : Leads W i j) : 0 < w j := by
  induction h with
  | refl => exact hi
  | tail _ h1 ih => exact hw.spreads hW ih h1

/-- Nothing flows into a group of values that leans only on itself. -/
private theorem no_inflow (hw : Kept W w) (hW : W ∈ rowStochastic ℝ ι) (R : Finset ι)
    (hR : ∀ a ∈ R, ∀ b, 0 < W a b → b ∈ R) {a b : ι} (ha : a ∉ R) (hb : b ∈ R) :
    w a * W a b = 0 := by
  have h1 : ∀ a ∈ R, ∑ b ∈ R, W a b = 1 := fun a ha => by
    rw [← sum_row_of_mem_rowStochastic hW a]
    refine sum_subset (subset_univ R) fun b _ hb => ?_
    by_contra h
    exact hb (hR a ha b (lt_of_le_of_ne (hW.1 a b) (Ne.symm h)))
  have h2 : ∑ b ∈ R, w b = ∑ a, w a * ∑ b ∈ R, W a b := by
    have h3 : ∀ b, w b = ∑ a, w a * W a b := fun b => by
      conv_lhs => rw [← hw.keeps]
      rfl
    conv_lhs => rw [sum_congr rfl fun b _ => h3 b]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => by rw [mul_sum]
  have h6 : ∑ a ∈ R, w a * ∑ b ∈ R, W a b = ∑ a ∈ R, w a :=
    sum_congr rfl fun a ha => by rw [h1 a ha, mul_one]
  rw [← sum_add_sum_compl R, h6] at h2
  have h3 : ∑ a ∈ Rᶜ, w a * ∑ b ∈ R, W a b = 0 := by linarith
  have h4 : ∀ a b, 0 ≤ w a * W a b := fun a b => mul_nonneg (hw.nonneg a) (hW.1 a b)
  have h5 := (sum_eq_zero_iff_of_nonneg fun a _ => by
    rw [mul_sum]; exact sum_nonneg fun b _ => h4 a b).mp h3 a (mem_compl.mpr ha)
  rw [mul_sum] at h5
  exact (sum_eq_zero_iff_of_nonneg fun b _ => h4 a b).mp h5 b hb

/-- **What Is Anchored**: a value has a part in a sum that nothing brings back, if and only if all
that it leads to leads back to it. So it is anchored if and only if it leads to something that does
not lead back. -/
theorem unprotected_iff (hW : W ∈ rowStochastic ℝ ι) (i : ι) :
    (∃ w, Kept W w ∧ 0 < w i) ↔ ∀ j, Leads W i j → Leads W j i := by
  classical
  constructor
  · rintro ⟨w, hw, hi⟩ j hj
    by_contra hji
    let R : Finset ι := univ.filter fun a => Leads W j a
    have hR : ∀ a ∈ R, ∀ b, 0 < W a b → b ∈ R := fun a ha b hab =>
      mem_filter.mpr ⟨mem_univ b, (mem_filter.mp ha).2.tail hab⟩
    have h1 : ∀ a, Leads W i a → a ∉ R := fun a ha => by
      induction ha with
      | refl => exact fun h => hji (mem_filter.mp h).2
      | @tail a b h2 h3 ih =>
        intro hb
        have h4 := no_inflow hw hW R hR ih hb
        exact (mul_pos (hw.leads hW hi h2) h3).ne' h4
    exact h1 j hj (mem_filter.mpr ⟨mem_univ j, Relation.ReflTransGen.refl⟩)
  · intro h
    let S := {a // Leads W i a}
    have : Nonempty S := ⟨⟨i, Relation.ReflTransGen.refl⟩⟩
    have h0 : ∀ a, Leads W i a → ∀ b, ¬Leads W i b → W a b = 0 := fun a ha b hb => by
      by_contra h1
      exact hb (ha.tail (lt_of_le_of_ne (hW.1 a b) (Ne.symm h1)))
    have h1 : ∀ f : ι → ℝ, (∀ a, ¬Leads W i a → f a = 0) → ∑ a : S, f a.1 = ∑ a, f a :=
      fun f hf => by
        rw [← sum_subtype (univ.filter fun a => Leads W i a) (fun a => by simp) f]
        exact sum_subset (subset_univ _) fun a _ ha => hf a (by simpa using ha)
    have h2 : (W.submatrix Subtype.val Subtype.val : Matrix S S ℝ) ∈ rowStochastic ℝ S := by
      refine mem_rowStochastic_iff_sum.mpr ⟨fun a b => hW.1 _ _, fun a => ?_⟩
      simp only [submatrix_apply]
      rw [h1 (fun b => W a.1 b) (h0 a.1 a.2)]
      exact sum_row_of_mem_rowStochastic hW a.1
    obtain ⟨w, hw⟩ := no_web_holds_itself h2
    let w' : ι → ℝ := fun a => if ha : Leads W i a then w ⟨a, ha⟩ else 0
    have e : ∀ a : S, w' a.1 = w a := fun a => by simp [w', a.2]
    have e0 : ∀ a, ¬Leads W i a → w' a = 0 := fun a ha => by simp [w', ha]
    have hk : Kept W w' := by
      refine ⟨fun a => ?_, ?_, funext fun b => ?_⟩
      · by_cases ha : Leads W i a
        · rw [e ⟨a, ha⟩]; exact hw.nonneg _
        · rw [e0 a ha]
      · rw [← h1 w' e0, ← hw.sum_one]
        exact sum_congr rfl fun a _ => e a
      · simp only [vecMul, dotProduct]
        rw [← h1 (fun a => w' a * W a b) fun a ha => by rw [e0 a ha, zero_mul]]
        by_cases hb : Leads W i b
        · rw [e ⟨b, hb⟩, ← congrFun hw.keeps ⟨b, hb⟩]
          simp only [vecMul, dotProduct, submatrix_apply]
          exact sum_congr rfl fun a _ => by rw [e a]
        · rw [e0 b hb]
          exact sum_eq_zero fun a _ => by rw [h0 a.1 a.2 b hb, mul_zero]
    refine ⟨w', hk, ?_⟩
    obtain ⟨a, -, ha⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : S => (0 : ℝ)) (g := w)
      (by simp [hw.sum_one])
    exact hk.leads hW (by rw [e a]; exact ha) (h a.1 a.2)

end Weights

/-! ## §2. Holding together is inertia -/

/-- Whatever the values do among themselves after an answer, it does not change their sum with the
weights `w`. -/
def KeepsSum (w : ι → ℝ) (s : ℝ) (q : List Bool → ι) (v : List Bool → ι → ℝ) : Prop :=
  ∀ h b, w ⬝ᵥ v (b :: h) = w ⬝ᵥ answered s (v h) (q h) b

theorem dot_answered (w : ι → ℝ) (s : ℝ) (v : ι → ℝ) (i : ι) (b : Bool) :
    w ⬝ᵥ answered s v i b = w ⬝ᵥ v + w i * s * ((if b then 1 else 0) - v i) := by
  have h1 : answered s v i b = v + Pi.single i (s * ((if b then 1 else 0) - v i)) := by
    funext j
    by_cases h : j = i
    · subst h; simp [answered, nudge]
    · simp [answered, h]
  rw [h1, dotProduct_add, dotProduct_single]
  ring

theorem Kept.keepsSum {W : Matrix ι ι ℝ} {w : ι → ℝ} (hw : Kept W w) (s : ℝ) (q : List Bool → ι)
    (v₀ : ι → ℝ) : KeepsSum w s q (web W s q v₀) := fun h b => by
  rw [web, dotProduct_mulVec, hw.keeps]

/-- **Openness Is Used Up, in General**: somebody answers yes with the chance `p`, and this moves a
quantity `M`, but not on average. Then what the answers do to `M` and the openness of `M` that is
left add up to the openness in the beginning. -/
theorem quantity_uses_up {p M : List Bool → ℝ}
    (hM : ∀ h, p h * M (true :: h) + (1 - p h) * M (false :: h) = M h) : ∀ n,
    ∑ t ∈ range n, mean p t (fun h => influence M h ^ 2 * openness (p h)) +
      mean p n (fun h => openness (M h)) = openness (M [])
  | 0 => by simp [mean, total]
  | n + 1 => by
    rw [← quantity_uses_up hM n, sum_range_succ, add_assoc]
    congr 1
    rw [mean_succ]
    simp only [mean]
    rw [← total_add]
    congr 1; funext h
    have h1 := hM h
    have h2 : M (true :: h) = M h + (1 - p h) * influence M h := by unfold influence; linarith
    have h3 : M (false :: h) = M h - p h * influence M h := by unfold influence; linarith
    rw [h2, h3]
    simp only [openness]
    ring

section Dynamics

variable {w : ι → ℝ} {s : ℝ} {q : List Bool → ι} {v : List Bool → ι → ℝ}

/-- **What an Answer Costs the Whole Person**: an answer about the value `i` moves the sum that the
web keeps by `w i * s`. So it counts how much others lean on `i`, and nothing else. In particular it
does not help to ask about one value only, or about all of them in turn. -/
theorem whole_uses_up (hv : KeepsSum w s q v) (n : ℕ) :
    ∑ t ∈ range n, mean (fun h => v h (q h)) t
        (fun h => (w (q h) * s) ^ 2 * openness (v h (q h))) +
      mean (fun h => v h (q h)) n (fun h => openness (w ⬝ᵥ v h)) = openness (w ⬝ᵥ v []) := by
  have h1 := quantity_uses_up (p := fun h => v h (q h)) (M := fun h => w ⬝ᵥ v h) (fun h => by
    simp only [hv h, dot_answered, ite_true, Bool.false_eq_true, ite_false]; ring) n
  have h2 : ∀ h, influence (fun h => w ⬝ᵥ v h) h = w (q h) * s := fun h => by
    simp only [influence, hv h, dot_answered, ite_true, Bool.false_eq_true, ite_false]; ring
  simpa only [h2] using h1

private theorem reply_nonneg {p : List Bool → ℝ} (hp : ∀ h, 0 ≤ p h ∧ p h ≤ 1) (h : List Bool)
    (b : Bool) : 0 ≤ reply (p h) b := by
  cases b
  · simpa [reply] using (hp h).2
  · simpa [reply] using (hp h).1

private theorem openness_le (x : ℝ) : openness x ≤ 1 / 4 := by
  unfold openness
  linarith [sq_nonneg (x - 1 / 2)]

/-- **A Web Closes Too**: if each value that one asks about has at least the weight `l`, then the
openness of all answers, added up over all time, is limited. So the person ends up certain of
everything that one asks about, however the values hold each other. -/
theorem web_closes (hv : KeepsSum w s q v) (hv01 : ∀ h i, 0 ≤ v h i ∧ v h i ≤ 1)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {l : ℝ} (hl : 0 ≤ l) (hs : 0 ≤ s)
    (hq : ∀ h, l ≤ w (q h)) (n : ℕ) :
    (l * s) ^ 2 * ∑ t ∈ range n, mean (fun h => v h (q h)) t (fun h => openness (v h (q h))) ≤
      openness (w ⬝ᵥ v []) := by
  have h0 : ∀ h i, 0 ≤ openness (v h i) := fun h i =>
    mul_nonneg (hv01 h i).1 (sub_nonneg.mpr (hv01 h i).2)
  have h1 : ∀ h, 0 ≤ openness (w ⬝ᵥ v h) := fun h => by
    have h2 : w ⬝ᵥ v h ≤ 1 := by
      rw [← hw1]
      exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw0 i) (hv01 h i).2
    exact mul_nonneg (sum_nonneg fun i _ => mul_nonneg (hw0 i) (hv01 h i).1) (sub_nonneg.mpr h2)
  rw [← whole_uses_up hv n, mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun t _ => ?_) ?_
  · simp only [mean]
    rw [← total_mul]
    refine total_mono (reply_nonneg fun h => hv01 h (q h)) t fun h _ =>
      mul_le_mul_of_nonneg_right ?_ (h0 h _)
    exact pow_le_pow_left₀ (mul_nonneg hl hs) (mul_le_mul_of_nonneg_right (hq h) hs) 2
  · rw [← mean_const (val := fun h => v h (q h)) 0 n]
    exact total_mono (reply_nonneg fun h => hv01 h (q h)) n fun h _ => h1 h

/-- **But It Is Slow**: if no value that one asks about has more than the weight `l`, then `n`
questions take at most `n (l s) ^ 2 / 4` from the openness of the whole. With `k` values of equal
weight this takes `k ^ 2` times as many questions as with one value that stands alone. -/
theorem web_is_slow (hv : KeepsSum w s q v) (hv01 : ∀ h i, 0 ≤ v h i ∧ v h i ≤ 1)
    (hw0 : ∀ i, 0 ≤ w i) {l : ℝ} (hs : 0 ≤ s) (hq : ∀ h, w (q h) ≤ l) (n : ℕ) :
    openness (w ⬝ᵥ v []) - n * ((l * s) ^ 2 / 4) ≤
      mean (fun h => v h (q h)) n fun h => openness (w ⬝ᵥ v h) := by
  have h1 : ∑ t ∈ range n, mean (fun h => v h (q h)) t
      (fun h => (w (q h) * s) ^ 2 * openness (v h (q h))) ≤ ∑ _t ∈ range n, (l * s) ^ 2 / 4 :=
    sum_le_sum fun t _ => by
      rw [← mean_const (val := fun h => v h (q h)) ((l * s) ^ 2 / 4) t]
      refine total_mono (reply_nonneg fun h => hv01 h (q h)) t fun h _ => ?_
      have h2 := pow_le_pow_left₀ (mul_nonneg (hw0 (q h)) hs)
        (mul_le_mul_of_nonneg_right (hq h) hs) 2
      have h3 := mul_le_mul h2 (openness_le (v h (q h)))
        (mul_nonneg (hv01 h _).1 (sub_nonneg.mpr (hv01 h _).2)) (sq_nonneg _)
      linarith
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  linarith [whole_uses_up hv n]

/-- **Ask About the Parts**: somebody splits a question into `k` parts of equal weight and asks `n`
questions about each. The parts may hold each other in any way that keeps their average. Then these
`n k` questions take at most `n s ^ 2 / (4 k)` from the openness of the whole. -/
theorem parts_are_gentler {k : ℕ} [NeZero k] {q : List Bool → Fin k}
    {v : List Bool → Fin k → ℝ} (hv : KeepsSum (fun _ => 1 / (k : ℝ)) s q v)
    (hv01 : ∀ h i, 0 ≤ v h i ∧ v h i ≤ 1) (hs : 0 ≤ s) (n : ℕ) :
    openness ((fun _ => 1 / (k : ℝ)) ⬝ᵥ v []) - n * s ^ 2 / (4 * k) ≤
      mean (fun h => v h (q h)) (n * k) fun h => openness ((fun _ => 1 / (k : ℝ)) ⬝ᵥ v h) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  refine le_trans (le_of_eq ?_) (web_is_slow hv hv01 (fun _ => by positivity) hs
    (fun _ => le_refl (1 / (k : ℝ))) (n * k))
  push_cast
  field_simp

end Dynamics

/-- The values stay between `0` and `1`. -/
theorem web_mem {W : Matrix ι ι ℝ} (hW : W ∈ rowStochastic ℝ ι) {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1)
    (q : List Bool → ι) {v₀ : ι → ℝ} (h0 : ∀ i, 0 ≤ v₀ i ∧ v₀ i ≤ 1) :
    ∀ h i, 0 ≤ web W s q v₀ h i ∧ web W s q v₀ h i ≤ 1
  | [], i => h0 i
  | b :: h, i => by
    have h1 : ∀ j, 0 ≤ answered s (web W s q v₀ h) (q h) b j ∧
        answered s (web W s q v₀ h) (q h) b j ≤ 1 := fun j => by
      have h2 := web_mem hW hs q h0 h
      by_cases hj : j = q h
      · subst hj
        simp only [answered, Function.update_self]
        exact made_mem (s := fun _ => s) (fun _ => hs) (h2 _) [b]
      · simp only [answered, Function.update_of_ne hj]
        exact h2 j
    rw [web]
    refine ⟨sum_nonneg fun j _ => mul_nonneg (hW.1 i j) (h1 j).1, ?_⟩
    rw [← sum_row_of_mem_rowStochastic hW i]
    exact sum_le_sum fun j _ => mul_le_of_le_one_right (hW.1 i j) (h1 j).2

/-- **Who Leans on Each Other Closes**: if all that a value leads to leads back to it, then asking
about it for ever leaves only a limited amount of openness, added up over all time. -/
theorem mutual_web_closes {W : Matrix ι ι ℝ} (hW : W ∈ rowStochastic ℝ ι) {s : ℝ}
    (hs : 0 < s ∧ s ≤ 1) {i : ι} (hi : ∀ j, Leads W i j → Leads W j i) {v₀ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ v₀ i ∧ v₀ i ≤ 1) : ∃ C, ∀ n, ∑ t ∈ range n,
      mean (fun h => web W s (fun _ => i) v₀ h i) t
        (fun h => openness (web W s (fun _ => i) v₀ h i)) ≤ C := by
  obtain ⟨w, hw, hwi⟩ := (unprotected_iff hW i).mpr hi
  have h1 := mul_pos hwi hs.1
  refine ⟨openness (w ⬝ᵥ v₀) / (w i * s) ^ 2, fun n => ?_⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact web_closes (hw.keepsSum s (fun _ => i) v₀) (web_mem hW ⟨hs.1.le, hs.2⟩ _ h0) hw.nonneg
    hw.sum_one hwi.le hs.1.le (fun _ => le_rfl) n

/-! ## §3. What looks anchored, and what is -/

private theorem returns {p d a : List Bool → ℝ} {c A : ℝ} (hp : ∀ h, 0 ≤ p h ∧ p h ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hA : 0 ≤ A) (ha : ∀ h, a h ^ 2 ≤ A)
    (hd : ∀ h b, d (b :: h) = (1 - c) * (d h + a h * ((if b then 1 else 0) - p h))) : ∀ n,
    (2 * c - c ^ 2) * mean p n (fun h => d h ^ 2) ≤ (2 * c - c ^ 2) * d [] ^ 2 + A / 4
  | 0 => by simp only [mean, total]; linarith
  | n + 1 => by
    have h1 := returns hp hc hA ha hd n
    have hK : 0 ≤ 2 * c - c ^ 2 := by
      have := mul_nonneg hc.1 (by linarith [hc.2] : 0 ≤ 2 - c)
      linarith
    have h2 : mean p (n + 1) (fun h => d h ^ 2) ≤
        (1 - c) ^ 2 * (mean p n (fun h => d h ^ 2) + A / 4) := by
      rw [← mean_const (val := p) (A / 4) n, mean_succ]
      simp only [mean]
      rw [← total_add, ← total_mul]
      refine total_mono (reply_nonneg hp) n fun h _ => ?_
      have h3 := mul_le_mul (ha h) (openness_le (p h))
        (mul_nonneg (hp h).1 (sub_nonneg.mpr (hp h).2)) hA
      have h4 : p h * d (true :: h) ^ 2 + (1 - p h) * d (false :: h) ^ 2 =
          (1 - c) ^ 2 * (d h ^ 2 + a h ^ 2 * openness (p h)) := by
        simp only [hd, ite_true, Bool.false_eq_true, ite_false, openness]
        ring
      rw [h4]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h2 hK
    have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - c))
    have h5 := mul_nonneg (mul_nonneg hK hK) (sq_nonneg (d []))
    have h6 := mul_nonneg (mul_nonneg hK hK) hA
    have h7 : (1 - c) ^ 2 = 1 - (2 * c - c ^ 2) := by ring
    rw [h7] at h3 h4
    linarith

/-- A web in which each value leans with the share `c` on all others together, and on each of them
in proportion to its weight. -/
def lean (c : ℝ) (w : ι → ℝ) : Matrix ι ι ℝ :=
  (1 - c) • (1 : Matrix ι ι ℝ) + c • Matrix.of fun _ j => w j

theorem lean_mulVec (c : ℝ) (w x : ι → ℝ) (i : ι) :
    (lean c w *ᵥ x) i = (1 - c) * x i + c * (w ⬝ᵥ x) := by
  rw [lean, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  simp [mulVec, dotProduct]

section Lean

variable {c : ℝ} {w : ι → ℝ}

theorem lean_stochastic (hc : 0 ≤ c ∧ c ≤ 1) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    lean c w ∈ rowStochastic ℝ ι := by
  refine ⟨fun i j => ?_, funext fun i => ?_⟩
  · have h1 : lean c w i j = (1 - c) * (1 : Matrix ι ι ℝ) i j + c * w j := by simp [lean]
    rw [h1, Matrix.one_apply]
    have h2 := sub_nonneg.mpr hc.2
    have h3 := mul_nonneg hc.1 (hw0 j)
    split_ifs <;> linarith
  · rw [lean_mulVec]
    simp [dotProduct, hw1]

theorem lean_kept (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : Kept (lean c w) w := by
  refine ⟨hw0, hw1, ?_⟩
  rw [lean, vecMul_add, vecMul_smul, vecMul_smul, vecMul_one]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, of_apply]
  rw [← sum_mul, hw1]
  ring

/-- **Each Value Looks Anchored**: whatever one asks about, and for how long, each value stays near
the whole. So each one, if it is moved, comes back to the others. Only the whole does not come back
(`whole_uses_up`). -/
theorem each_stays_near (hc : 0 ≤ c ∧ c ≤ 1) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {s : ℝ}
    (hs : 0 ≤ s ∧ s ≤ 1) (q : List Bool → ι) {v₀ : ι → ℝ} (h0 : ∀ i, 0 ≤ v₀ i ∧ v₀ i ≤ 1) (i : ι)
    (n : ℕ) : (2 * c - c ^ 2) * mean (fun h => web (lean c w) s q v₀ h (q h)) n
        (fun h => (web (lean c w) s q v₀ h i - w ⬝ᵥ web (lean c w) s q v₀ h) ^ 2) ≤
      (2 * c - c ^ 2) * (v₀ i - w ⬝ᵥ v₀) ^ 2 + s ^ 2 / 4 := by
  have hk := (lean_kept (c := c) hw0 hw1).keepsSum s q v₀
  have hle : ∀ i, w i ≤ 1 := fun i => by
    rw [← hw1]; exact single_le_sum (fun i _ => hw0 i) (mem_univ i)
  refine returns (a := fun h => s * ((if i = q h then 1 else 0) - w (q h)))
    (fun h => web_mem (lean_stochastic hc hw0 hw1) hs q h0 h (q h)) hc (sq_nonneg s)
    (fun h => ?_) (fun h b => ?_) n
  · rw [mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg s) ?_
    have h1 := hw0 (q h)
    have h2 := hle (q h)
    rw [sq_le_one_iff_abs_le_one, abs_le]
    split_ifs <;> constructor <;> linarith
  · rw [hk h b, web, lean_mulVec, dot_answered]
    have h1 : answered s (web (lean c w) s q v₀ h) (q h) b i = web (lean c w) s q v₀ h i +
        (if i = q h then 1 else 0) * s *
          ((if b then 1 else 0) - web (lean c w) s q v₀ h (q h)) := by
      by_cases hi : i = q h
      · subst hi; simp [answered, nudge]
      · simp [answered, hi]
    rw [h1]
    ring

/-- **Something That Does Not Lean Back**: let all values lean on `a`, and `a` on nothing. As long
as nobody asks about `a`, it stays where it is, and every other value stays near it for ever,
whatever one asks. -/
theorem ground_holds (hc : 0 ≤ c ∧ c ≤ 1) {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) {a : ι}
    {q : List Bool → ι} (hq : ∀ h, q h ≠ a) {v₀ : ι → ℝ} (h0 : ∀ i, 0 ≤ v₀ i ∧ v₀ i ≤ 1) :
    (∀ h, web (lean c (Pi.single a 1)) s q v₀ h a = v₀ a) ∧ ∀ i n, (2 * c - c ^ 2) *
      mean (fun h => web (lean c (Pi.single a 1)) s q v₀ h (q h)) n
        (fun h => (web (lean c (Pi.single a 1)) s q v₀ h i - v₀ a) ^ 2) ≤
      (2 * c - c ^ 2) * (v₀ i - v₀ a) ^ 2 + s ^ 2 / 4 := by
  have hw0 : ∀ i, 0 ≤ (Pi.single a 1 : ι → ℝ) i := fun i => by
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  have hw1 : ∑ i, (Pi.single a 1 : ι → ℝ) i = 1 := by simp
  have hk := (lean_kept (c := c) hw0 hw1).keepsSum s q v₀
  have h1 : ∀ x : ι → ℝ, Pi.single a 1 ⬝ᵥ x = x a := fun x => by simp
  have h2 : ∀ h, web (lean c (Pi.single a 1)) s q v₀ h a = v₀ a := fun h => by
    induction h with
    | nil => rfl
    | cons b h ih =>
      have h3 := hk h b
      rw [h1, h1, answered, Function.update_of_ne (hq h).symm, ih] at h3
      exact h3
  refine ⟨h2, fun i n => ?_⟩
  have h3 := each_stays_near hc hw0 hw1 hs q h0 i n
  simpa only [h1, h2] using h3

/-- **With Inertia a Very Weak Anchor Is Enough**: let the whole return by the fraction `c` to `u`
after each answer, and let no value that one asks about have more than the weight `l`. Then the
whole stays near `u` as if an answer moved it by `l s` only. So with `k` values of equal weight, `k
^ 2` times less is enough. -/
theorem weak_ground_holds {s l u : ℝ} {q : List Bool → ι} {v : List Bool → ι → ℝ}
    (hc : 0 ≤ c ∧ c ≤ 1) (hv01 : ∀ h i, 0 ≤ v h i ∧ v h i ≤ 1) (hw0 : ∀ i, 0 ≤ w i) (hs : 0 ≤ s)
    (hq : ∀ h, w (q h) ≤ l)
    (hv : ∀ h b, w ⬝ᵥ v (b :: h) = (1 - c) * (w ⬝ᵥ answered s (v h) (q h) b) + c * u) (n : ℕ) :
    (2 * c - c ^ 2) * mean (fun h => v h (q h)) n (fun h => (w ⬝ᵥ v h - u) ^ 2) ≤
      (2 * c - c ^ 2) * (w ⬝ᵥ v [] - u) ^ 2 + (l * s) ^ 2 / 4 :=
  returns (a := fun h => w (q h) * s) (fun h => hv01 h (q h)) hc (sq_nonneg _)
    (fun h => pow_le_pow_left₀ (mul_nonneg (hw0 _) hs) (mul_le_mul_of_nonneg_right (hq h) hs) 2)
    (fun h b => by rw [hv, dot_answered]; ring) n

end Lean

end Rati.Values.WebOfValues
