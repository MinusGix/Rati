/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Forgetting
import Rati.Market.MonitorCore

/-!
# A Monitor for a List of Ideas: the Proof

`MonitorCore.lean` is a program. It reads what several ideas said about a stream and rings an alarm
if none of them can be right throughout. Here is the proof that it seldom does so without reason. It
is about the program itself, with all its rounding, and not about an ideal version of it.

* **`alarm_le`**: if some idea on the list is right throughout, the alarm ever rings with a chance
  of at most `2 ^ (-bits)`. One may look after each round and stop when one likes.
* **`refutes_le`**: the same for each idea on its own.
* **`explains_le`**: the same for a learner instead of an idea. For the average of all ideas this
  says when "both at once, with equal shares" is refuted. The ideas may still be right at once with
  other shares. For this see `refutesFixed_le` in `Condition.lean`.
* **`turns_le`**: if an idea is right, the program seldom counts many conversions away from it.
* **`scores_hold`**: the program's scores enclose the true ones at each moment.

Rounding does no harm for a simple reason. A learner may have any weights, as long as it picks them
before it sees what happens. Then its quotes are fair prices, and the argument of
`luck_has_no_author` applies. So the rounded weights define a learner that is as good as any, and
only the scores have to be rounded in the right direction.

## What is not covered

Nothing is said about how soon the alarm rings if the list is wrong (`forgetful_tracks` in
`Forgetting.lean` says this for a learner without rounding). If it does not ring, the list may still
be wrong in a way that no mix of the ideas shows (`blind_spot` in `MissingIdea.lean`). The ideas
have to give their chances before they see the outcome, and the program cannot check this. What
`tools/Monitor.lean` reads and prints is not proved to be right.
-/

namespace Rati.Market.Monitor

open scoped BigOperators

/-! ## §1. Rounding -/

section Rounding

/-- The number `p` lies between the two bounds. -/
def Score.Holds (x : Score) (p : ℝ) : Prop :=
  (x.lo : ℝ) / 2 ^ x.scale ≤ p ∧ p ≤ (x.hi : ℝ) / 2 ^ x.scale

theorem Score.one_holds : Score.one.Holds 1 := by norm_num [Score.one, Score.Holds]

/-- Rounding never leaves the bounds. -/
theorem Score.Holds.mul {x : Score} {p : ℝ} (h : x.Holds p) (num : ℕ) {den : ℕ} (hd : 0 < den) :
    (x.mul num den).Holds (p * (num / den)) := by
  obtain ⟨h1, h2⟩ := h
  have hd' : (0 : ℝ) < den := Nat.cast_pos.mpr hd
  have hq : (0 : ℝ) ≤ num / den := by positivity
  simp only [Score.mul, Score.Holds]
  generalize den.log2 + 65 - (x.lo * num).log2 = k
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hs : (0 : ℝ) < 2 ^ x.scale := by positivity
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hq)
    rw [div_le_iff₀ (by positivity)]
    refine Nat.cast_div_le.trans (le_of_eq ?_)
    push_cast
    rw [pow_add]
    field_simp
  · refine (mul_le_mul_of_nonneg_right h2 hq).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h3 : x.hi * num * 2 ^ k < den * (x.hi * num * 2 ^ k / den + 1) :=
      Nat.lt_mul_div_succ _ hd
    have h4 : (x.hi : ℝ) * num * 2 ^ k / den ≤ ((x.hi * num * 2 ^ k / den + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀' hd']
      exact_mod_cast h3.le
    refine le_trans (le_of_eq ?_) h4
    rw [pow_add]
    field_simp

/-- What the program calls certain is true. Of the score that is beaten, only the upper bound
matters. -/
theorem Score.beats_sound {x y : Score} {p q : ℝ} (hx : x.Holds p)
    (hy : q ≤ (y.hi : ℝ) / 2 ^ y.scale) {bits : ℕ}
    (h : x.beats bits y = true) : 2 ^ bits * q ≤ p := by
  obtain ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp h
  replace h0 := bne_iff_ne.mp h0
  replace h1 := of_decide_eq_true h1
  rw [Score.gain] at h1
  have h2 : ((2 : ℝ) ^ x.lo.log2) ≤ x.lo := by exact_mod_cast Nat.log2_self_le h0
  have h3 : (y.hi : ℝ) ≤ 2 ^ (y.hi.log2 + 1) := by exact_mod_cast (Nat.lt_log2_self (n := y.hi)).le
  have h4 : bits + (y.hi.log2 + 1) + x.scale ≤ x.lo.log2 + y.scale := by omega
  calc (2 : ℝ) ^ bits * q ≤ 2 ^ bits * (2 ^ (y.hi.log2 + 1) / 2 ^ y.scale) :=
        mul_le_mul_of_nonneg_left (hy.trans (div_le_div_of_nonneg_right h3 (by positivity)))
          (by positivity)
    _ ≤ 2 ^ x.lo.log2 / 2 ^ x.scale := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add,
          ← pow_add]
        exact pow_le_pow_right₀ one_le_two h4
    _ ≤ p := (div_le_div_of_nonneg_right h2 (by positivity)).trans hx.1

end Rounding

/-! ## §2. What the program computes -/

section Program

variable {O : Type*} {n m : ℕ}

/-- What the ideas say about each outcome that may come next, given all earlier ones. The program
only gets to see the row of the outcome that happens. -/
abbrev Reports (O : Type*) (n : ℕ) := (t : ℕ) → (Fin t → O) → O → Row n

/-- The chances that idea `i` gives. -/
noncomputable def Reports.idea (R : Reports O n) (i : Fin n) : Chances O :=
  fun t h o => ((R t h o).chance[i] : ℝ) / (R t h o).den

/-- The state of the program after a run of outcomes. -/
def after (rates : Vector ℕ m) (R : Reports O n) : (t : ℕ) → (Fin t → O) → State n m
  | 0, _ => State.start n rates
  | t + 1, h => (after rates R t (Fin.init h)).step (R t (Fin.init h) (h (Fin.last t)))

/-- This is the loop that reads one row after the other. -/
theorem after_eq_foldl (rates : Vector ℕ m) (R : Reports O n) (t : ℕ) (h : Fin t → O) :
    after rates R t h = (List.ofFn fun i : Fin t => R i (upTo i.is_lt.le h) (h i)).foldl State.step
      (State.start n rates) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [after, ih, List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    rfl

/-- The shares that learner `j` has given to the ideas. -/
noncomputable def sharesOf (rates : Vector ℕ m) (R : Reports O n) (j : Fin m) : Shares O (Fin n) :=
  fun t h i => ((after rates R t h).learners[j].weights[i] : ℝ) /
    total (after rates R t h).learners[j].weights

/-- The chances that learner `j` quotes. -/
noncomputable def Reports.learner (R : Reports O n) (rates : Vector ℕ m) (j : Fin m) : Chances O :=
  weighed R.idea (sharesOf rates R j)

theorem cast_total (v : Vector ℕ n) : (total v : ℝ) = ∑ i : Fin n, (v[i] : ℝ) := by
  rw [total, List.sum_ofFn]
  push_cast
  rfl

theorem after_succ (rates : Vector ℕ m) (R : Reports O n) (t : ℕ) (h : Fin t → O) (o : O) :
    after rates R (t + 1) (Fin.snoc h o) = (after rates R t h).step (R t h o) := by
  rw [after, Fin.init_snoc, Fin.snoc_last]

theorem weights_pos (rates : Vector ℕ m) (R : Reports O n) (t : ℕ) (h : Fin t → O) (j : Fin m)
    (i : Fin n) : 0 < (after rates R t h).learners[j].weights[i] := by
  cases t with
  | zero => simp [after, State.start, Learner.start]
  | succ t => simp [after, State.step, Learner.step, Learner.next]

theorem total_pos [NeZero n] {v : Vector ℕ n} (h : ∀ i : Fin n, 0 < v[i]) : 0 < total v := by
  rw [total, List.sum_ofFn]
  exact Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty

theorem sharesOf_proper [NeZero n] (rates : Vector ℕ m) (R : Reports O n) (j : Fin m) :
    ProperShares (sharesOf rates R j) where
  pos t h i := div_pos (Nat.cast_pos.mpr (weights_pos rates R t h j i))
    (Nat.cast_pos.mpr (total_pos (weights_pos rates R t h j)))
  sum_one t h := by
    simp only [sharesOf]
    rw [← Finset.sum_div, ← cast_total]
    exact div_self (Nat.cast_pos.mpr (total_pos (weights_pos rates R t h j))).ne'

variable [Fintype O] {R : Reports O n}

theorem den_pos [NeZero n] (hR : ∀ i, Proper (R.idea i)) (t : ℕ) (h : Fin t → O) (o : O) :
    0 < (R t h o).den := by
  by_contra h0
  have h1 := (hR 0).pos t h o
  rw [Reports.idea, Nat.eq_zero_of_not_pos h0] at h1
  simp at h1

omit [Fintype O] in
/-- What the learner quotes, from its weights. -/
theorem learner_eq (rates : Vector ℕ m) (R : Reports O n) (j : Fin m) (t : ℕ) (h : Fin t → O)
    (o : O) : R.learner rates j t h o =
      (total (Vector.ofFn fun i : Fin n =>
        (after rates R t h).learners[j].weights[i] * (R t h o).chance[i]) : ℝ) /
      ((total (after rates R t h).learners[j].weights * (R t h o).den : ℕ) : ℝ) := by
  rw [Reports.learner, weighed, cast_total, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sharesOf, Reports.idea, Fin.getElem_fin, Vector.getElem_ofFn]
  push_cast
  rw [div_mul_div_comm]

omit [Fintype O] in
/-- **The Scores Are Right**: at each moment they enclose the chances that each idea and each
learner gave to everything that has happened. -/
theorem scores_hold [NeZero n] (rates : Vector ℕ m) (hd : ∀ t h o, 0 < (R t h o).den) (t : ℕ)
    (h : Fin t → O) :
    (∀ i : Fin n, (after rates R t h).ideas[i].Holds (probability (R.idea i) t h)) ∧
      ∀ j : Fin m, (after rates R t h).learners[j].score.Holds
        (probability (R.learner rates j) t h) := by
  induction t with
  | zero =>
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simpa [after, State.start, probability] using Score.one_holds
    · simpa [after, State.start, Learner.start, probability] using Score.one_holds
  | succ t ih =>
    obtain ⟨h, o, rfl⟩ : ∃ (g : Fin t → O) (o : O), h = Fin.snoc g o :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    obtain ⟨h1, h2⟩ := ih h
    replace hd := hd t h o
    rw [after_succ]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [probability_snoc]
      have h3 : ((after rates R t h).ideas[i].mul (R t h o).chance[i] (R t h o).den).Holds
        (probability (R.idea i) t h * R.idea i t h o) := (h1 i).mul (R t h o).chance[i] hd
      simpa only [State.step, Fin.getElem_fin, Vector.getElem_ofFn] using h3
    · rw [probability_snoc, learner_eq]
      have h3 := (h2 j).mul (total (Vector.ofFn fun i : Fin n =>
        (after rates R t h).learners[j].weights[i] * (R t h o).chance[i]))
        (Nat.mul_pos (total_pos (weights_pos rates R t h j)) hd)
      simpa only [State.step, Learner.step, Fin.getElem_fin, Vector.getElem_ofFn] using h3

end Program

/-! ## §3. False alarms are rare -/

section Alarm

variable {O : Type*} [Fintype O] {n m : ℕ} [NeZero n] {R : Reports O n}

theorem le_two_pow_width (m : ℕ) : m ≤ 2 ^ width m := by
  have h := Nat.lt_log2_self (n := m - 1)
  rw [width]
  omega

open Classical in
/-- If the chances `r` are right, the program's learners seldom explain the past much better. -/
private theorem beaten_le [NeZero m] (rates : Vector ℕ m) (hR : ∀ i, Proper (R.idea i))
    {r : Chances O} (hr : Proper r) (bits T : ℕ) {A : (t : ℕ) → (Fin t → O) → Prop}
    (hA : ∀ t h, A t h → ∃ j : Fin m,
      2 ^ (bits + width m) * probability r t h ≤ probability (R.learner rates j) t h) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T), A t (upTo ht h)),
      probability r T h ≤ (1 / 2) ^ bits := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos hr T h).le)
    (luck_has_no_author hr (fun j => weighed_proper hR (sharesOf_proper rates R j))
      (share := fun _ : Fin m => 1 / (m : ℝ)) (fun _ => one_div_pos.mpr hm)
      (by simp [hm.ne']) (pow_pos one_half_pos bits) T)
  obtain ⟨t, ht, h1⟩ := (Finset.mem_filter.mp hh).2
  obtain ⟨j, h4⟩ := hA t _ h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨t, ht, j, ?_⟩
  have h5 := probability_pos hr t (upTo ht h)
  rw [one_div_one_div, one_div_pow, one_div_one_div, ← Real.log_mul hm.ne' (by positivity)]
  refine Real.log_le_log (by positivity) ((le_div_iff₀ h5).mpr (le_trans ?_ h4))
  refine mul_le_mul_of_nonneg_right ?_ h5.le
  rw [pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_two_pow_width m) (by positivity)

open Classical in
/-- **A True Idea Is Seldom Refuted**: if idea `i` is right, the chance that the program ever says
that it is not is at most `2 ^ (-bits)`, however long it runs. -/
theorem refutes_le [NeZero m] (rates : Vector ℕ m) (hR : ∀ i, Proper (R.idea i)) (bits : ℕ)
    (i : Fin n) (T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T),
      (after rates R t (upTo ht h)).refutes bits i = true), probability (R.idea i) T h ≤
        (1 / 2) ^ bits := by
  convert beaten_le rates hR (hR i) bits T
    (A := fun t h => (after rates R t h).refutes bits i = true) fun t h h1 => ?_
  simp only [State.refutes, List.any_eq_true, List.mem_finRange, true_and] at h1
  obtain ⟨j, h1⟩ := h1
  obtain ⟨h2, h3⟩ := scores_hold rates (den_pos hR) t h
  exact ⟨j, Score.beats_sound (h3 j) (h2 i).2 h1⟩

open Classical in
/-- **False Alarms Are Rare**: if any idea on the list is right throughout, the chance that the
alarm ever rings is at most `2 ^ (-bits)`, however long the program runs. -/
theorem alarm_le [NeZero m] (rates : Vector ℕ m) (hR : ∀ i, Proper (R.idea i)) (bits : ℕ)
    (i : Fin n) (T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T),
      (after rates R t (upTo ht h)).alarm bits = true), probability (R.idea i) T h ≤
        (1 / 2) ^ bits := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos (hR i) T h).le) (refutes_le rates hR bits i T)
  obtain ⟨t, ht, h1⟩ := (Finset.mem_filter.mp hh).2
  simp only [State.alarm, List.all_eq_true, List.mem_finRange, true_implies] at h1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, t, ht, h1 i⟩

open Classical in
/-- **A Learner Can Be Refuted, Too**: if learner `j` is right, the chance that the program ever
says that it is not is at most `2 ^ (-bits)`. The learner with the rate `2 ^ 20` is the average of
all ideas, so this tests "both at once, with equal shares". -/
theorem explains_le [NeZero m] (rates : Vector ℕ m) (hR : ∀ i, Proper (R.idea i)) (bits : ℕ)
    (j : Fin m) (T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T),
      (after rates R t (upTo ht h)).refutesLearner bits j = true),
      probability (R.learner rates j) T h ≤ (1 / 2) ^ bits := by
  have h0 := beaten_le (r := R.learner rates j) rates hR
    (weighed_proper hR (sharesOf_proper rates R j)) bits T
    (A := fun t h => (after rates R t h).refutesLearner bits j = true) fun t h h1 => by
      simp only [State.refutesLearner, List.any_eq_true, List.mem_finRange, true_and] at h1
      obtain ⟨l, h1⟩ := h1
      have h3 := (scores_hold rates (den_pos hR) t h).2
      exact ⟨l, Score.beats_sound (h3 l) (h3 j).2 h1⟩
  convert h0

end Alarm

/-! ## §4. Conversions, as the program counts them -/

section Turns

variable {O : Type*} [Fintype O] {n m : ℕ} [NeZero n] {R : Reports O n}

omit [Fintype O] in
/-- The count of the program is the count of `rises`. -/
theorem turns_eq (rates : Vector ℕ m) (R : Reports O n) (j : Fin m) (i : Fin n) (t : ℕ)
    (h : Fin t → O) : (after rates R t h).learners[j].turns[i] =
      rises (1 / 20) (19 / 20) (fun t h => 1 - sharesOf rates R j t h i) t h := by
  have key : ∀ (x : Turns) (t : ℕ) (h : Fin t → O),
      turn x (after rates R t h).learners[j].weights[i]
          (total (after rates R t h).learners[j].weights) =
        watch (1 / 20) (19 / 20) x (1 - sharesOf rates R j t h i) := fun x t h => by
    have h0 : (0 : ℝ) < total (after rates R t h).learners[j].weights :=
      Nat.cast_pos.mpr (total_pos (weights_pos rates R t h j))
    rw [sharesOf]
    generalize total (after rates R t h).learners[j].weights = all at h0
    generalize (after rates R t h).learners[j].weights[i] = w
    have h1 : 20 * w ≤ all ↔ (19 / 20 : ℝ) ≤ 1 - w / all := by
      rw [le_sub_comm, div_le_iff₀ h0, ← Nat.cast_le (α := ℝ)]
      push_cast
      constructor <;> intro <;> linarith
    have h2 : 19 * all ≤ 20 * w ↔ 1 - (w : ℝ) / all ≤ 1 / 20 := by
      rw [sub_le_comm, le_div_iff₀ h0, ← Nat.cast_le (α := ℝ)]
      push_cast
      constructor <;> intro <;> linarith
    simp only [turn, watch, h1, h2]
  induction t with
  | zero =>
    rw [rises, ← key]
    simp [after, State.start, Learner.start]
  | succ t ih =>
    rw [rises, ← ih, ← key]
    simp [after, State.step, Learner.step]

/-- The arithmetic of `Learner.next`, with `A` for `2 ^ 20` and `B` for `2 ^ 40`. -/
private theorem next_keeps {A B rate : ℕ} (hA : 0 < A) (hB : 0 < B) (hrate : rate ≤ A)
    {part w : Fin n → ℕ} (hpart : ∀ k, 0 < part k)
    (hw : ∀ k, w k = (A - rate) * part k * B / (∑ k, part k) + rate * B / n + 1) (i : Fin n) :
    (1 - (rate : ℝ) / A) / (1 + n / (A * B)) * ((part i : ℝ) / ∑ k, (part k : ℝ)) ≤
      w i / ∑ k, (w k : ℝ) := by
  have hA' : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hB' : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hp : ∀ k, (0 : ℝ) < part k := fun k => Nat.cast_pos.mpr (hpart k)
  have hgot : 0 < ∑ k, part k := Finset.sum_pos (fun k _ => hpart k) Finset.univ_nonempty
  have hcast : ((∑ k, part k : ℕ) : ℝ) = ∑ k, (part k : ℝ) := by push_cast; rfl
  have hgot0 : (0 : ℝ) < ∑ k, (part k : ℝ) := hcast ▸ Nat.cast_pos.mpr hgot
  have hc0 : (0 : ℝ) ≤ 1 - rate / A := by
    rw [sub_nonneg, div_le_one hA']
    exact_mod_cast hrate
  have hterm : ∀ k, (((A - rate) * part k * B : ℕ) : ℝ) / ∑ k, (part k : ℝ) =
      A * B * (1 - rate / A) * (part k / ∑ k, (part k : ℝ)) := fun k => by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrate]
    field_simp
  have hlow : ∀ k, A * B * (1 - rate / A) * (part k / ∑ k, (part k : ℝ)) ≤ (w k : ℝ) := fun k => by
    rw [hw, ← hterm, div_le_iff₀' hgot0, ← hcast]
    refine (Nat.cast_le (α := ℝ).mpr
      (Nat.lt_mul_div_succ ((A - rate) * part k * B) hgot).le).trans ?_
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_right _ _) 1))
  have hhigh : ∑ k, (w k : ℝ) ≤ A * B + n := by
    calc _ ≤ ∑ k, (A * B * (1 - rate / A) * (part k / ∑ k, (part k : ℝ)) +
            (rate : ℝ) * B / n + 1) :=
          Finset.sum_le_sum fun k _ => by
            rw [hw, ← hterm, Nat.cast_add, Nat.cast_add, Nat.cast_one, ← hcast]
            have h2 := Nat.cast_div_le (α := ℝ) (m := rate * B) (n := n)
            rw [Nat.cast_mul] at h2
            exact add_le_add_left (add_le_add Nat.cast_div_le h2) 1
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
            div_self hgot0.ne']
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          ring
  have hsum : (0 : ℝ) < ∑ k, (w k : ℝ) :=
    Finset.sum_pos (fun k _ => Nat.cast_pos.mpr (hw k ▸ Nat.succ_pos _)) Finset.univ_nonempty
  have h1 : 0 ≤ (1 - (rate : ℝ) / A) * (part i / ∑ k, (part k : ℝ)) :=
    mul_nonneg hc0 (div_pos (hp i) hgot0).le
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hsum]
  calc _ ≤ (1 - (rate : ℝ) / A) * (part i / ∑ k, (part k : ℝ)) * (A * B + n) :=
        mul_le_mul_of_nonneg_left hhigh h1
    _ = A * B * (1 - rate / A) * (part i / ∑ k, (part k : ℝ)) * (1 + n / (A * B)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hlow i) (by positivity)

omit [Fintype O] [NeZero n] in
private theorem rate_eq (rates : Vector ℕ m) (R : Reports O n) (j : Fin m) (t : ℕ) (h : Fin t → O) :
    (after rates R t h).learners[j].rate = rates[j] := by
  induction t with
  | zero => simp [after, State.start, Learner.start]
  | succ t ih => simpa [after, State.step, Learner.step] using ih (Fin.init h)

/-- A learner of the program never lets a share fall much below the part `1 - rate / 2 ^ 20` of what
Bayes' rule says. The rest is rounding. -/
theorem program_keeps (rates : Vector ℕ m) (hR : ∀ i, Proper (R.idea i)) (j : Fin m)
    (hj : rates[j] ≤ 2 ^ 20) (i : Fin n) :
    Keeps R.idea (sharesOf rates R j) i ((1 - rates[j] / 2 ^ 20) / (1 + n / 2 ^ 60)) := by
  intro t h o
  have hden : (0 : ℝ) < (R t h o).den := Nat.cast_pos.mpr (den_pos hR t h o)
  have hw := weights_pos rates R t h j
  have hchance : ∀ k : Fin n, 0 < (R t h o).chance[k] := fun k =>
    Nat.cast_pos.mp (pos_of_mul_pos_left ((hR k).pos t h o) (inv_pos.mpr hden).le)
  have hall0 : (0 : ℝ) < total (after rates R t h).learners[j].weights :=
    Nat.cast_pos.mpr (total_pos hw)
  have h1 := next_keeps (A := 2 ^ 20) (B := 2 ^ 40) (by norm_num) (by norm_num) hj
    (part := fun k => (after rates R t h).learners[j].weights[k] * (R t h o).chance[k])
    (w := fun k => (after rates R (t + 1) (Fin.snoc h o)).learners[j].weights[k])
    (fun k => Nat.mul_pos (hw k) (hchance k)) (fun k => by
      have h2 := rate_eq rates R j t h
      simp only [Fin.getElem_fin] at h2
      simp only [after_succ, State.step, Learner.step, Learner.next, Fin.getElem_fin,
        Vector.getElem_ofFn, total, List.sum_ofFn, h2]) i
  have h2 : updated R.idea (sharesOf rates R j) t h o i =
      (((after rates R t h).learners[j].weights[i] * (R t h o).chance[i] : ℕ) : ℝ) /
        ∑ k : Fin n,
          (((after rates R t h).learners[j].weights[k] * (R t h o).chance[k] : ℕ) : ℝ) := by
    have h3 : ∀ k, sharesOf rates R j t h k * R.idea k t h o =
        (((after rates R t h).learners[j].weights[k] * (R t h o).chance[k] : ℕ) : ℝ) /
          (total (after rates R t h).learners[j].weights * (R t h o).den) := fun k => by
      rw [sharesOf, Reports.idea, Nat.cast_mul, div_mul_div_comm]
    rw [updated, weighed]
    simp only [h3]
    rw [← Finset.sum_div, div_div_div_cancel_right₀ (mul_pos hall0 hden).ne']
  have h3 : ((2 ^ 20 : ℕ) : ℝ) * ((2 ^ 40 : ℕ) : ℝ) = 2 ^ 60 := by norm_num
  rw [h3, Nat.cast_pow, Nat.cast_ofNat] at h1
  rw [h2, sharesOf, cast_total]
  exact h1

open Classical in
/-- **What the Conversion Count Says**: if idea `i` is right, a learner of the program is converted
away from it `N` times within `T` rounds with a chance of at most `(1 / 19) ^ N`, times the factor
`(1 + n / 2 ^ 60) / (1 - rate / 2 ^ 20)` for each round. -/
theorem turns_le (rates : Vector ℕ m) (hR : ∀ i, Proper (R.idea i)) (j : Fin m)
    (hj : rates[j] < 2 ^ 20) (i : Fin n) (N T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O =>
        N ≤ ((after rates R T h).learners[j].turns[i]).1), probability (R.idea i) T h ≤
      ((1 + n / 2 ^ 60) / (1 - rates[j] / 2 ^ 20)) ^ T * (1 / 19) ^ N := by
  have h1 : (0 : ℝ) < 1 - rates[j] / 2 ^ 20 := by
    rw [sub_pos, div_lt_one (by positivity)]
    have h2 := Nat.cast_lt (α := ℝ).mpr hj
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h2
  have h2 : (0 : ℝ) ≤ n / 2 ^ 60 := by positivity
  have h3 : (0 : ℝ) ≤ rates[j] / 2 ^ 20 := by positivity
  have h4 : (0 : ℝ) < 1 + n / 2 ^ 60 := by positivity
  have h5 : (1 - rates[j] / 2 ^ 20 : ℝ) ≤ 1 + n / 2 ^ 60 :=
    (sub_le_self _ h3).trans (le_add_of_nonneg_right h2)
  simp only [turns_eq]
  refine (conversions_le hR (sharesOf_proper rates R j) (div_pos h1 h4)
    ((div_le_one h4).mpr h5) (program_keeps rates hR j hj.le i)
    (by norm_num) (by norm_num) N T).trans (le_of_eq ?_)
  rw [one_div_div]
  norm_num

end Turns

end Rati.Market.Monitor
