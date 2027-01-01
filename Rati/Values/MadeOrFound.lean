/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Made or Found

The theorems on learning values from answers (`RunningAverage`, `DriftingValues`, `TrackerMarket`)
measure the error against the value as it is now, and this value may move because one asks. So a
small error can mean that one has found a value, or that one has made it. This file is about
telling the two apart.

Somebody is asked the same yes/no question again and again. Each answer moves their value a little
towards what they have just said. Nobody pushes: on average the value stays where it is.

* **§1 Influence uses up openness** (`influence_uses_up`). Under any influence without a direction,
  what the answers do to a value and the openness `v (1 - v)` that is left always add up to the
  same number. If the influence does not fade, the value closes (`asking_closes`), and on average
  over many people one sees nothing (`fair_mean`).
* **§2 One knows what it is, and not what it was.** If each answer moves the value by the fraction
  `s`, one soon knows exactly what it is (`knows_what_it_is`). But no method ever finds out what it
  was, up to an error of about `√(s v (1 - v))` (`never_knows_what_it_was`). The average
  of the first `1 / s` answers comes that close (`average_answer_error`).
* **§3 What can pass for found** (`looks_found_iff`). If `1 / s` grows by exactly `1` with every
  answer, then the answers look to everybody as if there had been a fixed value all along. For any
  other schedule the order of three answers gives it away. An answer that was chosen by a coin
  always shows the influence (`made_influence`).
* **§4 A weak anchor is enough** (`held_strays`). If the value returns to something by the fraction
  `c` between two questions, it stays open as long as `c` is large compared with `s ^ 2 / 2`.

## Background

That an urn of Pólya looks like a coin with an unknown bias has long been known. Here it is one
half of `looks_found_iff`. Sequences like the ones in §1, in which the next answer has the same
chance as all later ones, are called conditionally identically distributed (Berti, Pratelli and
Rigo, 2004).

## What is not covered

There is one person and one question, and an answer moves the value in a straight line. §3 is about
influences that depend only on the number of answers so far. What a value returns to in §4 is
assumed to stay where it is.
-/

namespace Rati.Values.MadeOrFound

open Finset

/-! ## §1. Being asked -/

/-- The chance of the answer `b`, if the value is `v`. -/
def reply (v : ℝ) (b : Bool) : ℝ := if b then v else 1 - v

/-- The sum of `F` over all histories of `n` answers, the last answer first. The weight of a history
is the product of the weights `w` of its answers. -/
def total (w : List Bool → Bool → ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F => total w n fun h => w h true * F (true :: h) + w h false * F (false :: h)

/-- Somebody is asked the same yes/no question again and again. After the answers `h` they say yes
with the chance `val h`. This is the mean of `F` after `n` answers. -/
def mean (val : List Bool → ℝ) (n : ℕ) (F : List Bool → ℝ) : ℝ :=
  total (fun h b => reply (val h) b) n F

section Sums

variable {w w' : List Bool → Bool → ℝ}

theorem total_add : ∀ (n : ℕ) (F G : List Bool → ℝ),
    total w n (fun h => F h + G h) = total w n F + total w n G
  | 0, _, _ => rfl
  | n + 1, F, G => by
    simp only [total]
    rw [← total_add n]
    congr 1; funext h; ring

theorem total_mul : ∀ (n : ℕ) (c : ℝ) (F : List Bool → ℝ),
    total w n (fun h => c * F h) = c * total w n F
  | 0, _, _ => rfl
  | n + 1, c, F => by
    simp only [total]
    rw [← total_mul n]
    congr 1; funext h; ring

theorem total_le (hw : ∀ h b, 0 ≤ w h b) (hw' : ∀ h b, w h b ≤ w' h b) :
    ∀ (n : ℕ) {F G : List Bool → ℝ}, (∀ h, h.length = n → F h ≤ G h) →
      (∀ h, h.length = n → 0 ≤ G h) → total w n F ≤ total w' n G
  | 0, _, _, h, _ => h [] rfl
  | n + 1, F, G, h, h0 => by
    have h1 : ∀ l b, l.length = n → w l b * F (b :: l) ≤ w' l b * G (b :: l) := fun l b hl =>
      (mul_le_mul_of_nonneg_left (h _ (by simp [hl])) (hw l b)).trans
        (mul_le_mul_of_nonneg_right (hw' l b) (h0 _ (by simp [hl])))
    exact total_le hw hw' n (fun l hl => add_le_add (h1 l _ hl) (h1 l _ hl)) fun l hl =>
      add_nonneg (mul_nonneg ((hw l _).trans (hw' l _)) (h0 _ (by simp [hl])))
        (mul_nonneg ((hw l _).trans (hw' l _)) (h0 _ (by simp [hl])))

theorem total_mono (hw : ∀ h b, 0 ≤ w h b) : ∀ (n : ℕ) {F G : List Bool → ℝ},
    (∀ h, h.length = n → F h ≤ G h) → total w n F ≤ total w n G
  | 0, _, _, h => h [] rfl
  | n + 1, _, _, h => total_mono hw n fun l hl =>
      add_le_add (mul_le_mul_of_nonneg_left (h _ (by simp [hl])) (hw l _))
        (mul_le_mul_of_nonneg_left (h _ (by simp [hl])) (hw l _))

end Sums

section Mean

variable {val : List Bool → ℝ}

theorem mean_succ (n : ℕ) (F : List Bool → ℝ) : mean val (n + 1) F =
    mean val n fun h => val h * F (true :: h) + (1 - val h) * F (false :: h) := by
  simp [mean, total, reply]

theorem mean_const (c : ℝ) : ∀ n, mean val n (fun _ => c) = c
  | 0 => rfl
  | n + 1 => by
    refine (mean_succ n _).trans (Eq.trans ?_ (mean_const c n))
    congr 1; funext h; ring

/-- Nobody pushes: on average an answer leaves the value where it is. It may have any influence, and
this may depend on everything that has happened so far, for example on how one is asked. -/
def Fair (val : List Bool → ℝ) : Prop :=
  ∀ h, val h * val (true :: h) + (1 - val h) * val (false :: h) = val h

/-- How much the next answer matters for the value. -/
def influence (val : List Bool → ℝ) (h : List Bool) : ℝ := val (true :: h) - val (false :: h)

/-- How open the value is: `0` if the answer is certain, and `1 / 4` if it is a fair coin. -/
def openness (v : ℝ) : ℝ := v * (1 - v)

/-- **Nobody Is Seen to Push**: on average over many people, the value never moves. -/
theorem fair_mean (hv : Fair val) : ∀ n, mean val n val = val []
  | 0 => rfl
  | n + 1 => by
    rw [mean_succ, ← fair_mean hv n]
    congr 1; funext h; exact hv h

/-- **Influence Uses Up Openness**: what all answers have done to the value, and the openness that
is left, always add up to the openness in the beginning. So no value stays open under an influence
that does not fade, although nobody pushes. -/
theorem influence_uses_up (hv : Fair val) : ∀ n,
    ∑ t ∈ range n, mean val t (fun h => influence val h ^ 2 * openness (val h)) +
      mean val n (fun h => openness (val h)) = openness (val [])
  | 0 => by simp [mean, total]
  | n + 1 => by
    rw [← influence_uses_up hv n, sum_range_succ, add_assoc]
    congr 1
    rw [mean_succ]
    simp only [mean]
    rw [← total_add]
    congr 1; funext h
    have h1 := hv h
    have h2 : val (true :: h) = val h + (1 - val h) * influence val h := by
      unfold influence; linarith
    have h3 : val (false :: h) = val h - val h * influence val h := by
      unfold influence; linarith
    rw [h2, h3]
    simp only [openness]
    ring

end Mean

/-! ## §2. One knows what it is, and not what it was -/

/-- A value becomes a little more like the answer `b`: it moves by the fraction `s` towards it. -/
def nudge (s v : ℝ) (b : Bool) : ℝ := v + s * ((if b then 1 else 0) - v)

theorem nudge_true (s v : ℝ) : nudge s v true = v + s * (1 - v) := by simp [nudge]

theorem nudge_false (s v : ℝ) : nudge s v false = v - s * v := by simp [nudge]; ring

/-- The value after the answers `h`, if it was `v` in the beginning and the influence of the answer
number `t` is `s t`. -/
def made (s : ℕ → ℝ) (v : ℝ) : List Bool → ℝ
  | [] => v
  | b :: h => nudge (s h.length) (made s v h) b

section Made

variable {s : ℕ → ℝ} {v : ℝ}

/-- **Only a Planted Answer Shows It**: whoever can choose the answer by a coin sees the influence.
-/
theorem made_influence (h : List Bool) : influence (made s v) h = s h.length := by
  simp only [influence, made, nudge_true, nudge_false]; ring

theorem made_fair : Fair (made s v) := fun h => by
  simp only [made, nudge_true, nudge_false]; ring

/-- **Asking Closes a Value**: with each answer it loses the share `s t ^ 2` of its openness. -/
theorem asking_closes : ∀ n, mean (made s v) n (fun h => openness (made s v h)) =
    (∏ t ∈ range n, (1 - s t ^ 2)) * openness v
  | 0 => by simp [mean, total, made]
  | n + 1 => by
    rw [prod_range_succ, mul_right_comm, ← asking_closes n, mean_succ, mul_comm]
    have h1 : ∀ (m : ℕ) (F G : List Bool → ℝ), (∀ h, h.length = m → F h = G h) →
        mean (made s v) m F = mean (made s v) m G := by
      intro m
      induction m with
      | zero => exact fun F G h => h [] rfl
      | succ m ih =>
        intro F G h
        rw [mean_succ, mean_succ]
        exact ih _ _ fun l hl => by rw [h _ (by simp [hl]), h _ (by simp [hl])]
    have h2 := total_mul (w := fun h b => reply (made s v h) b) n (1 - s n ^ 2)
      fun h => openness (made s v h)
    refine Eq.trans ?_ h2
    refine h1 n _ _ fun h hl => ?_
    simp only [made, nudge_true, nudge_false, openness, hl]
    ring

theorem made_mem (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    ∀ h, 0 ≤ made s v h ∧ made s v h ≤ 1
  | [] => hv
  | true :: h => by
    have h1 := made_mem hs hv h
    have h2 := hs h.length
    have h3 := mul_nonneg h2.1 (sub_nonneg.mpr h1.2)
    have h4 := mul_nonneg (sub_nonneg.mpr h2.2) (sub_nonneg.mpr h1.2)
    rw [made, nudge_true]
    exact ⟨by linarith, by linarith⟩
  | false :: h => by
    have h1 := made_mem hs hv h
    have h2 := hs h.length
    have h3 := mul_nonneg h2.1 h1.1
    have h4 := mul_nonneg (sub_nonneg.mpr h2.2) h1.1
    rw [made, nudge_false]
    exact ⟨by linarith, by linarith⟩

theorem made_pos (hs : ∀ t, 0 < s t ∧ s t < 1) (hv : 0 < v ∧ v < 1) :
    ∀ h, 0 < made s v h ∧ made s v h < 1
  | [] => hv
  | true :: h => by
    have h1 := made_pos hs hv h
    have h2 := hs h.length
    have h3 := mul_pos h2.1 (sub_pos.mpr h1.2)
    have h4 := mul_pos (sub_pos.mpr h2.2) (sub_pos.mpr h1.2)
    rw [made, nudge_true]
    exact ⟨by linarith, by linarith⟩
  | false :: h => by
    have h1 := made_pos hs hv h
    have h2 := hs h.length
    have h3 := mul_pos h2.1 h1.1
    have h4 := mul_pos (sub_pos.mpr h2.2) h1.1
    rw [made, nudge_false]
    exact ⟨by linarith, by linarith⟩

end Made

section Before

/-- The value after the answers `h`, if each of them moves it by the same fraction `s`. -/
abbrev steady (s v : ℝ) : List Bool → ℝ := made (fun _ => s) v

/-- **One Knows What It Is**: the same answers pull every value to the same place. So whoever heard
them knows the value up to `(1 - s) ^ n`, wherever it was in the beginning. -/
theorem knows_what_it_is (s v w : ℝ) :
    ∀ h, steady s w h - steady s v h = (1 - s) ^ h.length * (w - v)
  | [] => by simp [steady, made]
  | b :: h => by
    have h1 := knows_what_it_is s v w h
    simp only [steady, made, nudge, List.length_cons, pow_succ] at h1 ⊢
    linear_combination (1 - s) * h1

private theorem cauchy {w w' : List Bool → Bool → ℝ} (hw : ∀ h b, 0 ≤ w h b)
    (hw' : ∀ h b, 0 ≤ w' h b) : ∀ (n : ℕ) {f g : List Bool → ℝ}, (∀ h, 0 ≤ f h) → (∀ h, 0 ≤ g h) →
      total (fun h b => √(w h b) * √(w' h b)) n (fun h => f h * g h) ≤
        √(total w n fun h => f h ^ 2) * √(total w' n fun h => g h ^ 2)
  | 0, f, g, hf, hg => by simp [total, Real.sqrt_sq (hf _), Real.sqrt_sq (hg _)]
  | n + 1, f, g, hf, hg => by
    have h1 : ∀ (u : List Bool → Bool → ℝ) (k : List Bool → ℝ), (∀ h b, 0 ≤ u h b) → ∀ h,
        0 ≤ u h true * k (true :: h) ^ 2 + u h false * k (false :: h) ^ 2 := fun u k hu h =>
      add_nonneg (mul_nonneg (hu _ _) (sq_nonneg _)) (mul_nonneg (hu _ _) (sq_nonneg _))
    have h2 := cauchy hw hw' n
      (f := fun h => √(w h true * f (true :: h) ^ 2 + w h false * f (false :: h) ^ 2))
      (g := fun h => √(w' h true * g (true :: h) ^ 2 + w' h false * g (false :: h) ^ 2))
      (fun _ => Real.sqrt_nonneg _) fun _ => Real.sqrt_nonneg _
    simp only [Real.sq_sqrt (h1 w f hw _), Real.sq_sqrt (h1 w' g hw' _)] at h2
    refine le_trans ?_ h2
    refine total_le (fun h b => by positivity) (fun h b => le_rfl) n (fun h _ => ?_)
      fun h _ => by positivity
    rw [← Real.sqrt_mul (h1 w f hw h)]
    refine Real.le_sqrt_of_sq_le ?_
    set a := √(w h true) with ha
    set a' := √(w' h true) with ha'
    set b := √(w h false) with hb
    set b' := √(w' h false) with hb'
    have e1 : w h true = a ^ 2 := (Real.sq_sqrt (hw _ _)).symm
    have e2 : w' h true = a' ^ 2 := (Real.sq_sqrt (hw' _ _)).symm
    have e3 : w h false = b ^ 2 := (Real.sq_sqrt (hw _ _)).symm
    have e4 : w' h false = b' ^ 2 := (Real.sq_sqrt (hw' _ _)).symm
    rw [e1, e2, e3, e4]
    have h3 := sq_nonneg (a * f (true :: h) * (b' * g (false :: h)) -
      b * f (false :: h) * (a' * g (true :: h)))
    linarith

/-- How surprising answers are, if the value is `x`. -/
private noncomputable def rare (x : ℝ) : ℝ := 1 / x + 1 / (1 - x)

private theorem rare_step {s x : ℝ} (hs : 0 < s ∧ s < 1) (hx : 0 < x ∧ x < 1) :
    (1 - s) * (x * rare (nudge s x true) + (1 - x) * rare (nudge s x false)) ≤ rare x := by
  have h1 : 0 < 1 - s := sub_pos.mpr hs.2
  have h2 : 0 < 1 - x := sub_pos.mpr hx.2
  have h3 := mul_pos hs.1 h2
  have h4 := mul_pos hs.1 hx.1
  have h5 := hx.1
  have e1 : 1 - nudge s x true = (1 - s) * (1 - x) := by rw [nudge_true]; ring
  have e2 : nudge s x false = (1 - s) * x := by rw [nudge_false]; ring
  have h6 : x * (1 / nudge s x true) ≤ 1 := by
    rw [mul_one_div, div_le_one (by rw [nudge_true]; linarith), nudge_true]
    linarith
  have h7 : (1 - x) * (1 / (1 - nudge s x false)) ≤ 1 := by
    have h8 : 1 - nudge s x false = 1 - x + s * x := by rw [nudge_false]; ring
    rw [mul_one_div, h8, div_le_one (by linarith)]
    linarith
  have h8 : (1 - s) * (x * (1 / ((1 - s) * (1 - x))) + (1 - x) * (1 / ((1 - s) * x))) =
      rare x - 2 := by
    unfold rare
    field_simp
    ring
  have h9 : (1 - s) * (x * (1 / nudge s x true) + (1 - x) * (1 / (1 - nudge s x false))) ≤ 2 := by
    have h10 : 0 ≤ x * (1 / nudge s x true) + (1 - x) * (1 / (1 - nudge s x false)) := by
      have h11 : 0 < nudge s x true := by rw [nudge_true]; linarith
      have h12 : 0 < 1 - nudge s x false := by rw [nudge_false]; linarith
      positivity
    exact (mul_le_of_le_one_left h10 (by linarith [hs.1])).trans (by linarith)
  have h10 : (1 - s) * (x * rare (nudge s x true) + (1 - x) * rare (nudge s x false)) =
      (1 - s) * (x * (1 / ((1 - s) * (1 - x))) + (1 - x) * (1 / ((1 - s) * x))) +
        (1 - s) * (x * (1 / nudge s x true) + (1 - x) * (1 / (1 - nudge s x false))) := by
    unfold rare
    rw [e1, e2]
    ring
  rw [h10, h8]
  linarith

private theorem rare_mean {s x : ℝ} (hs : 0 < s ∧ s < 1) (hx : 0 < x ∧ x < 1) : ∀ n,
    (1 - s) ^ n * mean (steady s x) n (fun h => rare (steady s x h)) ≤ rare x
  | 0 => by simp [mean, total, steady, made]
  | n + 1 => by
    refine le_trans ?_ (rare_mean hs hx n)
    have h1 : 0 < 1 - s := sub_pos.mpr hs.2
    have hp := made_pos (s := fun _ => s) (fun _ => hs) hx
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos h1 n).le
    rw [mean_succ, mean, ← total_mul]
    refine total_le (fun h b => ?_) (fun _ _ => le_rfl) n (fun h _ => rare_step hs (hp h))
      fun h _ => ?_
    · cases b
      · simpa [reply] using (hp h).2.le
      · simpa [reply] using (hp h).1.le
    · have h2 := hp h
      have h3 := sub_pos.mpr h2.2
      have h4 := h2.1
      unfold rare
      positivity

/-- How well the answers fit two values at once. -/
private noncomputable def both (v w : List Bool → ℝ) (h : List Bool) (b : Bool) : ℝ :=
  √(reply (v h) b) * √(reply (w h) b)

private theorem root_ge {x δ : ℝ} (hx : 0 < x) (h : |δ| ≤ x) :
    x - δ ^ 2 * (1 / x) ≤ √(x - δ) * √(x + δ) := by
  have h1 := abs_le.mp h
  have h0 : δ ^ 2 ≤ x ^ 2 := sq_le_sq' h1.1 h1.2
  rw [← Real.sqrt_mul (by linarith)]
  refine Real.le_sqrt_of_sq_le ?_
  have h2 : (x - δ ^ 2 * (1 / x)) ^ 2 = x ^ 2 - 2 * δ ^ 2 + δ ^ 2 * (δ ^ 2 / x ^ 2) := by
    field_simp
    ring
  have h3 : δ ^ 2 * (δ ^ 2 / x ^ 2) ≤ δ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (by positivity)).mpr h0)
  rw [h2]
  linarith

private theorem both_ge {s x d : ℝ} (hs : 0 < s ∧ s < 1) (hx : 0 < x ∧ x < 1) (h0 : |d| ≤ x)
    (h1 : |d| ≤ 1 - x) : ∀ n, 1 - d ^ 2 * rare x * ∑ k ∈ range n, (1 - s) ^ k ≤
      total (both (steady s (x - d)) (steady s (x + d))) n fun _ => 1
  | 0 => by simp [total]
  | n + 1 => by
    have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
    have hp := made_pos (s := fun _ => s) (fun _ => hs) hx
    have hd := abs_le.mp h0
    have hd1 := abs_le.mp h1
    have hv := made_mem (s := fun _ => s) (v := x - d) (fun _ => ⟨hs.1.le, hs.2.le⟩)
      ⟨by linarith, by linarith⟩
    have hw := made_mem (s := fun _ => s) (v := x + d) (fun _ => ⟨hs.1.le, hs.2.le⟩)
      ⟨by linarith, by linarith⟩
    have e1 : ∀ h, steady s (x - d) h = steady s x h - (1 - s) ^ h.length * d := fun h => by
      linear_combination knows_what_it_is s x (x - d) h
    have e2 : ∀ h, steady s (x + d) h = steady s x h + (1 - s) ^ h.length * d := fun h => by
      linear_combination knows_what_it_is s x (x + d) h
    have hb : ∀ h b, 0 ≤ both (steady s (x - d)) (steady s (x + d)) h b := fun h b => by
      unfold both; positivity
    have h2 : ∀ h : List Bool, h.length = n →
        1 + -((1 - s) ^ n * d) ^ 2 * rare (steady s x h) ≤
          both (steady s (x - d)) (steady s (x + d)) h true * 1 +
            both (steady s (x - d)) (steady s (x + d)) h false * 1 := fun h hl => by
      have h3 := hp h
      have h4 := (hv h).1
      have h5 := (hw h).1
      have h6 := (hv h).2
      have h7 := (hw h).2
      simp only [steady] at e1 e2
      rw [e1, hl] at h4 h6
      rw [e2, hl] at h5 h7
      have h8 := root_ge (δ := (1 - s) ^ n * d) h3.1 (abs_le.mpr ⟨by linarith, by linarith⟩)
      have h9 := root_ge (δ := -((1 - s) ^ n * d)) (sub_pos.mpr h3.2)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
      simp only [both, reply, steady, ite_true, Bool.false_eq_true, ite_false, mul_one]
      rw [e1, e2, hl]
      have e3 : 1 - made (fun _ => s) x h - -((1 - s) ^ n * d) =
          1 - (made (fun _ => s) x h - (1 - s) ^ n * d) := by ring
      have e4 : 1 - made (fun _ => s) x h + -((1 - s) ^ n * d) =
          1 - (made (fun _ => s) x h + (1 - s) ^ n * d) := by ring
      rw [e3, e4] at h9
      unfold rare
      linarith
    have h3 : ∀ h b, both (steady s (x - d)) (steady s (x + d)) h b ≤ reply (steady s x h) b := by
      intro h b
      unfold both
      rw [← Real.sqrt_mul (by cases b <;> simp [reply, (hv h).1, (hv h).2])]
      refine (Real.sqrt_le_left (by cases b <;> simp [reply, (hp h).1.le, (hp h).2.le])).mpr ?_
      cases b
      · simp only [reply, Bool.false_eq_true, ite_false]
        rw [e1, e2]
        linarith [sq_nonneg ((1 - s) ^ h.length * d)]
      · simp only [reply, ite_true]
        rw [e1, e2]
        linarith [sq_nonneg ((1 - s) ^ h.length * d)]
    have hr : ∀ h, 0 ≤ rare (steady s x h) := fun h => by
      have h2 := hp h
      have h3 := sub_pos.mpr h2.2
      have h4 := h2.1
      unfold rare
      positivity
    have h4 : total (both (steady s (x - d)) (steady s (x + d))) n
        (fun h => rare (steady s x h)) ≤ mean (steady s x) n fun h => rare (steady s x h) :=
      total_le hb h3 n (fun _ _ => le_rfl) fun h _ => hr h
    have h5 := rare_mean hs hx n
    have h6 : total (both (steady s (x - d)) (steady s (x + d))) n
        (fun h => 1 + -((1 - s) ^ n * d) ^ 2 * rare (steady s x h)) ≤
          total (both (steady s (x - d)) (steady s (x + d))) (n + 1) fun _ => 1 := by
      have h7 := total_mono hb n h2
      exact h7
    have h7 := both_ge hs hx h0 h1 n
    have h8 : total (both (steady s (x - d)) (steady s (x + d))) n
        (fun h => 1 + -((1 - s) ^ n * d) ^ 2 * rare (steady s x h)) =
          total (both (steady s (x - d)) (steady s (x + d))) n (fun _ => 1) -
            ((1 - s) ^ n * d) ^ 2 * total (both (steady s (x - d)) (steady s (x + d))) n
              (fun h => rare (steady s x h)) := by
      rw [total_add, total_mul]; ring
    have h9 : ((1 - s) ^ n * d) ^ 2 * total (both (steady s (x - d)) (steady s (x + d))) n
        (fun h => rare (steady s x h)) ≤ d ^ 2 * rare x * (1 - s) ^ n := by
      have h10 := mul_le_mul_of_nonneg_left h4 (pow_pos hs1 n).le
      have h11 := mul_le_mul_of_nonneg_left (h10.trans h5)
        (mul_nonneg (sq_nonneg d) (pow_pos hs1 n).le)
      linarith
    rw [sum_range_succ, mul_add]
    linarith

/-- **One Never Knows What It Was**: let each answer move a value by the fraction `s`. Take two
values around `x` that are `√(s x (1 - x))` apart. However many questions one asks, and however one
guesses from the answers, the errors (root mean square) for the two add up to at least three
quarters of that. -/
theorem never_knows_what_it_was {s x : ℝ} (hs : 0 < s) (h0 : s ≤ x) (h1 : s ≤ 1 - x) :
    ∃ v w : ℝ, (0 ≤ v ∧ v ≤ 1) ∧ (0 ≤ w ∧ w ≤ 1) ∧ w - v = √(s * openness x) ∧
      (v + w) / 2 = x ∧ ∀ (n : ℕ) (guess : List Bool → ℝ), 3 / 4 * √(s * openness x) ≤
        √(mean (steady s v) n fun h => (guess h - v) ^ 2) +
          √(mean (steady s w) n fun h => (guess h - w) ^ 2) := by
  have hx : 0 < x ∧ x < 1 := ⟨by linarith, by linarith⟩
  have hs1 : s < 1 := by linarith
  have ho : 0 < openness x := mul_pos hx.1 (sub_pos.mpr hx.2)
  set r := √(s * openness x) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (mul_pos hs ho)
  have hr2 : r ^ 2 = s * openness x := Real.sq_sqrt (mul_pos hs ho).le
  have hd0 : r / 2 ≤ x := by
    have h2 : r ≤ x := Real.sqrt_le_iff.mpr ⟨hx.1.le, by
      have := mul_le_mul_of_nonneg_right h0 ho.le
      have h3 : openness x ≤ x := mul_le_of_le_one_right hx.1.le (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 hx.1.le
      linarith [sq x]⟩
    linarith
  have hd1 : r / 2 ≤ 1 - x := by
    have h2 : r ≤ 1 - x := Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr hx.2).le, by
      have h5 := sub_pos.mpr hx.2
      have := mul_le_mul_of_nonneg_right h1 ho.le
      have h3 : openness x ≤ 1 - x := mul_le_of_le_one_left h5.le hx.2.le
      have h4 := mul_le_mul_of_nonneg_left h3 h5.le
      linarith [sq (1 - x)]⟩
    linarith
  have ha : |r / 2| = r / 2 := abs_of_pos (by linarith)
  have hv : 0 ≤ x - r / 2 ∧ x - r / 2 ≤ 1 := ⟨by linarith, by linarith⟩
  have hw : 0 ≤ x + r / 2 ∧ x + r / 2 ≤ 1 := ⟨by linarith, by linarith⟩
  refine ⟨x - r / 2, x + r / 2, hv, hw, by ring, by ring, fun n guess => ?_⟩
  have h2 := both_ge ⟨hs, hs1⟩ hx (d := r / 2) (by rwa [ha]) (by rwa [ha]) n
  have h3 : ∑ k ∈ range n, (1 - s) ^ k ≤ 1 / s := by
    have h4 := mul_neg_geom_sum (1 - s) n
    rw [le_div_iff₀ hs]
    have h5 := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - s) n
    linarith
  have h4 : 3 / 4 ≤ total (both (steady s (x - r / 2)) (steady s (x + r / 2))) n fun _ => 1 := by
    have h5 : (r / 2) ^ 2 * rare x = s / 4 := by
      have h6 := sub_pos.mpr hx.2
      have h7 := hx.1
      rw [div_pow, hr2]
      unfold rare openness
      field_simp
      ring
    rw [h5] at h2
    have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ s / 4)
    have h7 : s / 4 * (1 / s) = 1 / 4 := by field_simp
    linarith
  have hsv : ∀ h b, 0 ≤ reply (steady s (x - r / 2) h) b := fun h b => by
    have h5 := made_mem (s := fun _ => s) (fun _ => ⟨hs.le, hs1.le⟩) hv h
    cases b
    · simpa [reply] using h5.2
    · simpa [reply] using h5.1
  have hsw : ∀ h b, 0 ≤ reply (steady s (x + r / 2) h) b := fun h b => by
    have h5 := made_mem (s := fun _ => s) (fun _ => ⟨hs.le, hs1.le⟩) hw h
    cases b
    · simpa [reply] using h5.2
    · simpa [reply] using h5.1
  have hb : ∀ h b, 0 ≤ both (steady s (x - r / 2)) (steady s (x + r / 2)) h b := fun h b => by
    unfold both; positivity
  have h5 := cauchy hsv hsw n (f := fun h => |guess h - (x - r / 2)|) (g := fun _ => 1)
    (fun _ => abs_nonneg _) fun _ => zero_le_one
  have h6 := cauchy hsv hsw n (f := fun _ => 1) (g := fun h => |guess h - (x + r / 2)|)
    (fun _ => zero_le_one) fun _ => abs_nonneg _
  have h7 : ∀ v, total (fun h b => reply (steady s v h) b) n (fun _ => (1 : ℝ) ^ 2) = 1 :=
      fun v => by
    rw [one_pow]; exact mean_const 1 n
  simp only [h7, Real.sqrt_one, mul_one, one_mul, sq_abs] at h5 h6
  have h8 : r * total (both (steady s (x - r / 2)) (steady s (x + r / 2))) n (fun _ => 1) ≤
      total (both (steady s (x - r / 2)) (steady s (x + r / 2))) n
        (fun h => |guess h - (x - r / 2)|) +
      total (both (steady s (x - r / 2)) (steady s (x + r / 2))) n
        (fun h => |guess h - (x + r / 2)|) := by
    rw [← total_mul, ← total_add]
    refine total_le hb (fun _ _ => le_rfl) n (fun h _ => ?_) fun h _ => by positivity
    have h9 := abs_sub_le (x - r / 2) (guess h) (x + r / 2)
    rw [abs_sub_comm (x - r / 2) (guess h)] at h9
    have h10 : |x - r / 2 - (x + r / 2)| = r := by
      rw [show x - r / 2 - (x + r / 2) = -r by ring, abs_neg, abs_of_pos hr0]
    linarith
  have h9 := mul_le_mul_of_nonneg_left h4 hr0.le
  have h10 := h8.trans (add_le_add h5 h6)
  exact (by linarith : 3 / 4 * r ≤ _).trans h10

/-- How many more times the answer was yes than one expects from the value `v`. -/
private noncomputable def extra (v : ℝ) (h : List Bool) : ℝ := h.count true - h.length * v

private theorem extra_true (v : ℝ) (h : List Bool) : extra v (true :: h) = extra v h + 1 - v := by
  simp [extra]; ring

private theorem extra_false (v : ℝ) (h : List Bool) : extra v (false :: h) = extra v h - v := by
  simp [extra]; ring

private theorem extra_le {s v : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) : ∀ n : ℕ,
    mean (steady s v) n (fun h => extra v h * (steady s v h - v)) ≤
        openness v * (n * s + n ^ 2 * s ^ 2) ∧
      mean (steady s v) n (fun h => extra v h ^ 2) ≤
        openness v * (n + n ^ 2 * s + n ^ 3 * s ^ 2)
  | 0 => by simp [mean, total, extra]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := extra_le hs hv n
    have hq : 0 ≤ openness v := mul_nonneg hv.1 (sub_nonneg.mpr hv.2)
    have h3 := fair_mean (made_fair (s := fun _ => s) (v := v)) n
    have h4 := asking_closes (s := fun _ => s) (v := v) n
    simp only [prod_const, card_range] at h4
    have h5 : 1 - n * s ^ 2 ≤ (1 - s ^ 2) ^ n := by
      have h6 := one_add_mul_le_pow (a := -s ^ 2) (by nlinarith [hs.1, hs.2]) n
      rw [← sub_eq_add_neg] at h6
      linarith
    have h6 : (1 - s ^ 2) ^ n ≤ 1 :=
      pow_le_one₀ (by nlinarith [hs.1, hs.2]) (by linarith [sq_nonneg s])
    have h7 := mul_le_mul_of_nonneg_right h5 hq
    have h8 := mul_le_mul_of_nonneg_right h6 hq
    rw [← h4] at h7 h8
    have h9 : mean (steady s v) n (fun h => (steady s v h - v) ^ 2) =
        openness v - mean (steady s v) n fun h => openness (steady s v h) := by
      have e : mean (steady s v) n (fun h => (steady s v h - v) ^ 2) =
          (1 - 2 * v) * mean (steady s v) n (steady s v) +
            (-1 * mean (steady s v) n (fun h => openness (steady s v h)) +
              mean (steady s v) n fun _ => v ^ 2) := by
        simp only [mean]
        rw [← total_mul, ← total_mul, ← total_add, ← total_add]
        congr 1; funext h; unfold openness; ring
      rw [e, h3, mean_const]
      simp only [made, openness]
      ring
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hqs := mul_nonneg hq (sq_nonneg s)
    have hqs1 := mul_nonneg hq hs.1
    constructor
    · have e : mean (steady s v) (n + 1) (fun h => extra v h * (steady s v h - v)) =
          mean (steady s v) n (fun h => extra v h * (steady s v h - v)) +
            (mean (steady s v) n (fun h => (steady s v h - v) ^ 2) +
              s * mean (steady s v) n fun h => openness (steady s v h)) := by
        rw [mean_succ]
        simp only [mean]
        rw [← total_mul, ← total_add, ← total_add]
        congr 1; funext h
        simp only [extra_true, extra_false, steady, made, nudge_true, nudge_false, openness]
        ring
      rw [e, h9]
      have h10 := mul_le_mul_of_nonneg_left h8 hs.1
      push_cast
      simp only [steady] at h10 h1 h7 h8 ⊢
      have h11 := mul_nonneg hqs (by linarith : 0 ≤ (n : ℝ) + 1)
      linarith
    · have e : mean (steady s v) (n + 1) (fun h => extra v h ^ 2) =
          mean (steady s v) n (fun h => extra v h ^ 2) +
            (2 * mean (steady s v) n (fun h => extra v h * (steady s v h - v)) +
              ((1 - 2 * v) * mean (steady s v) n (steady s v) +
                mean (steady s v) n fun _ => v ^ 2)) := by
        rw [mean_succ]
        simp only [mean]
        rw [← total_mul, ← total_mul, ← total_add, ← total_add, ← total_add]
        congr 1; funext h
        simp only [extra_true, extra_false]
        ring
      rw [e, h3, mean_const]
      have h10 : (1 - 2 * v) * made (fun _ => s) v [] + v ^ 2 = openness v := by
        simp only [made, openness]; ring
      rw [h10]
      push_cast
      have h11 := mul_nonneg hqs (by positivity : 0 ≤ (n : ℝ) ^ 2 + 3 * n + 1)
      linarith

/-- **About `1 / s` Questions Are Enough**: the mean squared error of the average answer, as a
guess of what the value was in the beginning. After `1 / s` questions it is about
`3 s openness v`, so `never_knows_what_it_was` has the right size. With more questions the bound
grows again. -/
theorem average_answer_error {s v : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) {n : ℕ}
    (hn : 0 < n) : mean (steady s v) n (fun h => (h.count true / n - v) ^ 2) ≤
      openness v * (1 / n + s + n * s ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (extra_le hs hv n).2
  have h2 : mean (steady s v) n (fun h => (h.count true / n - v) ^ 2) ≤
      (1 / (n : ℝ) ^ 2) * mean (steady s v) n fun h => extra v h ^ 2 := by
    rw [mean, mean, ← total_mul]
    refine total_mono (fun h b => ?_) n fun h hl => le_of_eq ?_
    · have h5 := made_mem (s := fun _ => s) (fun _ => hs) hv h
      cases b
      · simpa [reply] using h5.2
      · simpa [reply] using h5.1
    · rw [extra, hl]
      field_simp
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_)
  field_simp

end Before

/-! ## §3. What can pass for found -/

section Found

open MeasureTheory ProbabilityTheory

/-- The chance of the answers `h`. -/
def chance (val : List Bool → ℝ) : List Bool → ℝ
  | [] => 1
  | b :: h => chance val h * reply (val h) b

/-- **It Looks Found**: the chances of all answers are as if the person had had a fixed value `θ`
all along, which does not react to the questions and which one does not know. -/
def LooksFound (val : List Bool → ℝ) : Prop :=
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ θ ∂ν, 0 ≤ θ ∧ θ ≤ 1) ∧
    ∀ h, chance val h = ∫ θ, chance (fun _ => θ) h ∂ν

private theorem chance_pos {s : ℕ → ℝ} {v : ℝ} (hs : ∀ t, 0 < s t ∧ s t < 1)
    (hv : 0 < v ∧ v < 1) : ∀ h, 0 < chance (made s v) h
  | [] => one_pos
  | b :: h => by
    have h1 := made_pos hs hv h
    refine mul_pos (chance_pos hs hv h) ?_
    cases b
    · simpa [reply] using h1.2
    · simpa [reply] using h1.1

private theorem chance_fixed (θ : ℝ) : ∀ h : List Bool,
    chance (fun _ => θ) h = θ ^ h.count true * (1 - θ) ^ h.count false
  | [] => by simp [chance]
  | true :: h => by simp [chance, chance_fixed θ h, reply, pow_succ]; ring
  | false :: h => by simp [chance, chance_fixed θ h, reply, pow_succ]; ring

private theorem beta_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    beta (α + 1) β = beta α β * (α / (α + β)) := by
  have h1 := Real.Gamma_pos_of_pos (add_pos hα hβ)
  have h2 := add_pos hα hβ
  unfold beta
  rw [show α + 1 + β = α + β + 1 by ring, Real.Gamma_add_one hα.ne', Real.Gamma_add_one h2.ne']
  field_simp

private theorem beta_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    beta α (β + 1) = beta α β * (β / (α + β)) := by
  have h1 := Real.Gamma_pos_of_pos (add_pos hα hβ)
  have h2 := add_pos hα hβ
  unfold beta
  rw [← add_assoc, Real.Gamma_add_one hβ.ne', Real.Gamma_add_one h2.ne']
  field_simp

private theorem beta_moment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k l : ℕ) :
    ∫ θ, θ ^ k * (1 - θ) ^ l ∂betaMeasure α β = beta (α + k) (β + l) / beta α β := by
  have hk : 0 < α + k := by positivity
  have hl : 0 < β + l := by positivity
  have h0 : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ x, 0 ≤ betaPDFReal a b x := fun ha hb x => by
    by_cases h : 0 < x ∧ x < 1
    · exact (betaPDFReal_pos h.1 h.2 ha hb).le
    · simp [betaPDFReal, h]
  have hm : ∀ a b : ℝ, Measurable (betaPDF a b) := fun a b =>
    (measurable_betaPDFReal a b).ennreal_ofReal
  have h1 : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ f : ℝ → ℝ,
      ∫ θ, f θ ∂betaMeasure a b = ∫ θ, betaPDFReal a b θ * f θ := fun ha hb f => by
    rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul (hm _ _)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [betaPDF, ENNReal.toReal_ofReal (h0 ha hb x)]
  have h2 : ∫ θ, betaPDFReal (α + k) (β + l) θ = 1 := by
    have := isProbabilityMeasureBeta hk hl
    have h3 := h1 hk hl fun _ => 1
    simpa using h3.symm
  have h3 : ∀ θ, betaPDFReal α β θ * (θ ^ k * (1 - θ) ^ l) =
      beta (α + k) (β + l) / beta α β * betaPDFReal (α + k) (β + l) θ := fun θ => by
    by_cases h : 0 < θ ∧ θ < 1
    · have h4 := (beta_pos hα hβ).ne'
      have h5 := (beta_pos hk hl).ne'
      have h6 : θ ^ (α + k - 1) = θ ^ (α - 1) * θ ^ k := by
        rw [← Real.rpow_natCast θ k, ← Real.rpow_add h.1]; ring_nf
      have h7 : (1 - θ) ^ (β + l - 1) = (1 - θ) ^ (β - 1) * (1 - θ) ^ l := by
        rw [← Real.rpow_natCast (1 - θ) l, ← Real.rpow_add (sub_pos.mpr h.2)]; ring_nf
      simp only [betaPDFReal, h, and_self, ite_true, h6, h7]
      field_simp
    · simp [betaPDFReal, h]
  rw [h1 hα hβ]
  simp only [h3]
  rw [integral_const_mul, h2, mul_one]

/-- **What Can Pass for Found**: a value that the answers make looks to everybody like one that was
there all along if and only if the influence fades in just one way: `1 / s` grows by `1` with every
answer. Then no number of questions tells the two apart. For any other influence, already the order
of three answers does. -/
theorem looks_found_iff {s : ℕ → ℝ} {v : ℝ} (hs : ∀ t, 0 < s t ∧ s t < 1) (hv : 0 < v ∧ v < 1) :
    LooksFound (made s v) ↔ ∀ t, 1 / s (t + 1) = 1 / s t + 1 := by
  constructor
  · rintro ⟨ν, -, -, hν⟩ t
    let h : List Bool := List.replicate t true
    have hl : h.length = t := List.length_replicate
    have h1 : chance (made s v) (true :: true :: false :: h) =
        chance (made s v) (true :: false :: true :: h) := by
      rw [hν, hν]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      simp only [chance, reply, ite_true, Bool.false_eq_true, ite_false]
      ring
    have hp := made_pos hs hv h
    have hc := chance_pos hs hv h
    have ha := hs t
    have hb := hs (t + 1)
    simp only [chance, reply, made, nudge_true, nudge_false, List.length_cons, ite_true,
      Bool.false_eq_true, ite_false, hl] at h1
    have h2 := sub_pos.mpr hp.2
    have h3 := sub_pos.mpr ha.2
    have h4 : chance (made s v) h * (1 - made s v h) * made s v h * (1 - s t) *
        (s (t + 1) - (1 - s (t + 1)) * s t) = 0 := by linear_combination h1
    have h5 : chance (made s v) h * (1 - made s v h) * made s v h * (1 - s t) ≠ 0 :=
      (mul_pos (mul_pos (mul_pos hc h2) hp.1) h3).ne'
    have h6 := (mul_eq_zero.mp h4).resolve_left h5
    have h7 := ha.1.ne'
    have h8 := hb.1.ne'
    field_simp
    linarith
  · intro h
    set c := 1 / s 0 - 1 with hcdef
    have hc : 0 < c := sub_pos.mpr ((one_lt_div (hs 0).1).mpr (hs 0).2)
    have hst : ∀ t : ℕ, s t = 1 / (c + t + 1) := fun t => by
      have h1 : 1 / s t = c + t + 1 := by
        induction t with
        | zero => simp [hcdef]
        | succ t ih => rw [h, ih]; push_cast; ring
      rw [← h1, one_div_one_div]
    have hα : 0 < v * c := mul_pos hv.1 hc
    have hβ : 0 < (1 - v) * c := mul_pos (sub_pos.mpr hv.2) hc
    have hlen : ∀ h : List Bool, (h.length : ℝ) = h.count true + h.count false := fun h => by
      induction h with
      | nil => simp
      | cons b h ih => cases b <;> simp [ih] <;> ring
    have hval : ∀ h : List Bool, made s v h = (v * c + h.count true) / (c + h.length) := by
      intro l
      induction l with
      | nil => simp [made, hc.ne']
      | cons b l ih =>
        have h1 : 0 < c + l.length := by positivity
        have h2 : 0 < c + l.length + 1 := by positivity
        cases b
        · rw [made, nudge_false, ih, hst]
          simp only [List.length_cons, List.count_cons]
          push_cast
          simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ite_false]
          field_simp
          ring
        · rw [made, nudge_true, ih, hst]
          simp only [List.length_cons, List.count_cons]
          push_cast
          simp only [beq_self_eq_true, ite_true]
          field_simp
          ring
    refine ⟨betaMeasure (v * c) ((1 - v) * c), isProbabilityMeasureBeta hα hβ, ?_, fun l => ?_⟩
    · rw [betaMeasure, ae_withDensity_iff (f := betaPDF _ _)
        (measurable_betaPDFReal _ _).ennreal_ofReal]
      refine Filter.Eventually.of_forall fun x hx => ?_
      by_contra h1
      refine hx ?_
      have h2 : ¬(0 < x ∧ x < 1) := fun h3 => h1 ⟨h3.1.le, h3.2.le⟩
      simp [betaPDF, betaPDFReal, h2]
    · simp only [chance_fixed]
      rw [beta_moment hα hβ]
      induction l with
      | nil => simp [chance, (beta_pos hα hβ).ne']
      | cons b l ih =>
        have h1 : 0 < v * c + l.count true := by positivity
        have h2 : 0 < (1 - v) * c + l.count false := by positivity
        have h3 : v * c + l.count true + ((1 - v) * c + l.count false) = c + l.length := by
          rw [hlen]; ring
        have h4 : 0 < c + (l.length : ℝ) := by positivity
        rw [chance, ih, hval]
        cases b
        · have h5 : ((false :: l).count true : ℝ) = l.count true := by simp
          have h6 : (1 - v) * c + ((false :: l).count false : ℝ) =
              (1 - v) * c + l.count false + 1 := by simp; ring
          rw [h5, h6, beta_right h1 h2, h3]
          simp only [reply, Bool.false_eq_true, ite_false]
          rw [show 1 - (v * c + l.count true) / (c + l.length) =
            ((1 - v) * c + l.count false) / (c + l.length) by
              rw [eq_div_iff h4.ne', sub_mul, div_mul_cancel₀ _ h4.ne', ← h3]; ring]
          ring
        · have h5 : ((true :: l).count false : ℝ) = l.count false := by simp
          have h6 : v * c + ((true :: l).count true : ℝ) = v * c + l.count true + 1 := by
            simp; ring
          rw [h5, h6, beta_left h1 h2, h3]
          simp only [reply, ite_true]
          ring

/-- An influence that does not fade never passes for found. -/
theorem steady_does_not_look_found {s v : ℝ} (hs : 0 < s ∧ s < 1) (hv : 0 < v ∧ v < 1) :
    ¬LooksFound (steady s v) := fun h => by
  have h1 := (looks_found_iff (s := fun _ => s) (fun _ => hs) hv).mp h 0
  linarith

/-- And there are values that pass: here the first answer moves the value by one third, the next one
by a quarter, and so on. -/
theorem fading_looks_found {v : ℝ} (hv : 0 < v ∧ v < 1) :
    LooksFound (made (fun t => 1 / ((t : ℝ) + 3)) v) := by
  refine (looks_found_iff (fun t => ⟨by positivity, ?_⟩) hv).mpr fun t => ?_
  · rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  · simp only [one_div_one_div]
    push_cast
    ring

end Found

/-! ## §4. What keeps a value open -/

section Anchor

/-- A value with something to come back to: each answer still moves it by the fraction `s`, but
between two questions it also returns by the fraction `c` to `u`. -/
def held (s c u : ℝ) : List Bool → ℝ
  | [] => u
  | b :: h => nudge s (held s c u h) b + c * (u - held s c u h)

theorem held_mean (s c u : ℝ) : ∀ n, mean (held s c u) n (held s c u) = u
  | 0 => rfl
  | n + 1 => by
    have h1 := held_mean s c u n
    have h2 : mean (held s c u) n (fun h => c * u + (1 - c) * held s c u h) = u := by
      have h3 := total_add (w := fun h b => reply (held s c u h) b) n (fun _ => c * u)
        fun h => (1 - c) * held s c u h
      have h4 := total_mul (w := fun h b => reply (held s c u h) b) n (1 - c) (held s c u)
      have h5 := mean_const (val := held s c u) (c * u) n
      simp only [mean] at h1 h5 ⊢
      rw [h3, h4, h5, h1]
      ring
    rw [mean_succ]
    refine Eq.trans ?_ h2
    congr 1; funext h
    simp only [held, nudge_true, nudge_false]
    ring

/-- **A Weak Anchor Is Enough**: this is exactly how far the value strays. In the long run it loses
the share `s ^ 2 / (s ^ 2 + 2 c - c ^ 2)` of its openness, and never more. So what matters is
whether the return `c` is large compared with `s ^ 2 / 2`, and not with `s`. -/
theorem held_strays (s c u : ℝ) : ∀ n, (s ^ 2 + 2 * c - c ^ 2) *
    mean (held s c u) n (fun h => (held s c u h - u) ^ 2) =
      s ^ 2 * openness u * (1 - ((1 - c) ^ 2 - s ^ 2) ^ n)
  | 0 => by simp [mean, total, held]
  | n + 1 => by
    have h1 := held_strays s c u n
    have h2 := held_mean s c u n
    have h3 : mean (held s c u) (n + 1) (fun h => (held s c u h - u) ^ 2) =
        ((1 - c) ^ 2 - s ^ 2) * mean (held s c u) n (fun h => (held s c u h - u) ^ 2) +
          (s ^ 2 * (1 - 2 * u) * mean (held s c u) n (held s c u) +
            mean (held s c u) n fun _ => s ^ 2 * u ^ 2) := by
      rw [mean_succ]
      simp only [mean]
      rw [← total_mul, ← total_mul, ← total_add, ← total_add]
      congr 1; funext h
      simp only [held, nudge_true, nudge_false]
      ring
    rw [h3, h2, mean_const, pow_succ]
    unfold openness at h1 ⊢
    linear_combination ((1 - c) ^ 2 - s ^ 2) * h1

end Anchor

end Rati.Values.MadeOrFound
