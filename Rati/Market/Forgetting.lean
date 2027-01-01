/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.UnseenCondition

/-!
# Conversions of a Learner That Forgets

`Shocks.lean` shows that whoever goes back and forth between two ideas should doubt the whole list.
But somebody who uses Bayes' rule and remembers everything hardly ever goes back and forth, also if
the list is wrong. One idea gets ahead, and then nothing that the other one explains is enough to
bring it back. Here a learner forgets: after each round it hands out the part `s` of all shares
again. For `s = 0` this is Bayes' rule, and for `s = 1` it is the average of all ideas.

* **`silent_posterior`**: two ideas can be right in turns for as long as one likes, and somebody who
  remembers everything is never converted. Somebody who forgets is converted again and again.
* **`comes_back`**: the learner is converted after about `log (1 / (s c)) / log g` rounds in which
  an idea with the first share `c` is better than the others by the factor `g`. It does not matter
  how badly that idea did before.
* **`forgetful_conversions`**: these conversions still count against the list, but each round makes
  them a little less telling. If an idea is true, the learner is converted away from it `n` times
  within `T` rounds with a chance of at most
  `((1 - b) / (1 - a)) ^ n / (1 - s (1 - c)) ^ T`.
* **`mean_conversions_le`**: on average there are at most about
  `s T / (4 c (1 - s))` conversions, divided by the distance of the odds. So to forget at the rate
  `s` costs false conversions in proportion to `s`.
* **`forgetful_tracks`**: whatever rule says when to believe which idea, the learner explains the
  past as well, up to a charge for each change. So no such rule is overlooked.
* **`sticky_eq_forgetful`**: for two ideas, this is the best prediction if an unseen condition
  decides which of them is right and changes with the chance `s / 2` per round
  (`UnseenCondition.lean`).
* **`conversions_le`** is the same bound for any learner that never lets a share fall much below
  what Bayes' rule says. `Monitor.lean` uses it for a program that rounds.

## What is not covered

The bounds are for a true idea on the list. They do not say how often the learner is converted if
the list is wrong, except in `silent_posterior` and `comes_back`. The tail bound gets weaker with
each round, so for a long past one needs many conversions. The likelihoods say more than the
conversions do, and `Monitor.lean` uses them for its alarm.
-/

namespace Rati.Market

open scoped BigOperators

/-! ## §1. Learners and their shares -/

section Learners

variable {O Θ : Type*}

/-- The share that each idea has, given all earlier outcomes. -/
abbrev Shares (O Θ : Type*) := (t : ℕ) → (Fin t → O) → Θ → ℝ

/-- All shares are positive and add up to `1`. -/
structure ProperShares [Fintype Θ] (w : Shares O Θ) : Prop where
  pos : ∀ t h θ, 0 < w t h θ
  sum_one : ∀ t h, ∑ θ, w t h θ = 1

/-- The chances that a learner quotes whose shares are `w`. -/
def weighed [Fintype Θ] (r : Θ → Chances O) (w : Shares O Θ) : Chances O :=
  fun t h o => ∑ θ, w t h θ * r θ t h o

/-- The share of `θ` after the outcome `o`, by Bayes' rule. -/
noncomputable def updated [Fintype Θ] (r : Θ → Chances O) (w : Shares O Θ) (t : ℕ) (h : Fin t → O)
    (o : O) (θ : Θ) : ℝ := w t h θ * r θ t h o / weighed r w t h o

/-- **A Learner That Forgets**: it follows Bayes' rule, but after each round the part `s` of all
shares is handed out again, as at the start. For `s = 0` this is a Bayesian, and for `s = 1` the
average of all ideas. -/
noncomputable def forgetful [Fintype Θ] (s : ℝ) (share : Θ → ℝ) (r : Θ → Chances O) : Shares O Θ
  | 0, _ => share
  | t + 1, h => fun θ => (1 - s) * updated r (fun _ _ => forgetful s share r t (Fin.init h)) t
      (Fin.init h) (h (Fin.last t)) θ + s * share θ

/-- The learner never lets the share of `θ` fall below the part `k` of what Bayes' rule says. -/
def Keeps [Fintype Θ] (r : Θ → Chances O) (w : Shares O Θ) (θ : Θ) (k : ℝ) : Prop :=
  ∀ t h o, k * updated r w t h o θ ≤ w (t + 1) (Fin.snoc h o) θ

variable [Fintype Θ] {r : Θ → Chances O} {w : Shares O Θ} {share : Θ → ℝ} {s : ℝ}

theorem forgetful_snoc (s : ℝ) (share : Θ → ℝ) (r : Θ → Chances O) (t : ℕ) (h : Fin t → O) (o : O)
    (θ : Θ) : forgetful s share r (t + 1) (Fin.snoc h o) θ =
      (1 - s) * updated r (forgetful s share r) t h o θ + s * share θ := by
  rw [forgetful]
  simp only [Fin.init_snoc, Fin.snoc_last]
  rfl

theorem weighed_pos [Fintype O] (hr : ∀ θ, Proper (r θ)) (hw : ProperShares w)
    (t : ℕ) (h : Fin t → O) (o : O) : 0 < weighed r w t h o := by
  have : Nonempty Θ := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    simpa using hw.sum_one t h
  exact Finset.sum_pos (fun θ _ => mul_pos (hw.pos t h θ) ((hr θ).pos t h o)) Finset.univ_nonempty

/-- Whatever the shares are, and however they depend on the past, a learner quotes chances. -/
theorem weighed_proper [Fintype O] (hr : ∀ θ, Proper (r θ)) (hw : ProperShares w) :
    Proper (weighed r w) where
  pos := weighed_pos hr hw
  sum_one t h := by
    simp only [weighed]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hr _).sum_one, mul_one, hw.sum_one]

theorem updated_pos [Fintype O] (hr : ∀ θ, Proper (r θ)) (hw : ProperShares w)
    (t : ℕ) (h : Fin t → O) (o : O) (θ : Θ) : 0 < updated r w t h o θ :=
  div_pos (mul_pos (hw.pos t h θ) ((hr θ).pos t h o)) (weighed_pos hr hw t h o)

theorem sum_updated [Fintype O] (hr : ∀ θ, Proper (r θ)) (hw : ProperShares w)
    (t : ℕ) (h : Fin t → O) (o : O) : ∑ θ, updated r w t h o θ = 1 := by
  simp only [updated]
  rw [← Finset.sum_div]
  exact div_self (weighed_pos hr hw t h o).ne'

theorem updated_le_one [Fintype O] (hr : ∀ θ, Proper (r θ)) (hw : ProperShares w)
    (t : ℕ) (h : Fin t → O) (o : O) (θ : Θ) : updated r w t h o θ ≤ 1 :=
  sum_updated hr hw t h o ▸ Finset.single_le_sum (fun j _ => (updated_pos hr hw t h o j).le)
    (Finset.mem_univ θ)

theorem forgetful_proper [Fintype O] (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) (h0 : 0 ≤ s) (h1 : s ≤ 1) : ProperShares (forgetful s share r) := by
  have key : ∀ t (h : Fin t → O), (∀ θ, 0 < forgetful s share r t h θ) ∧
      ∑ θ, forgetful s share r t h θ = 1 := fun t => by
    induction t with
    | zero => exact fun _ => ⟨hs, hs1⟩
    | succ t ih =>
      intro h
      have hw : ProperShares (fun (_ : ℕ) (_ : Fin _ → O) => forgetful s share r t (Fin.init h)) :=
        ⟨fun _ _ => (ih _).1, fun _ _ => (ih _).2⟩
      refine ⟨fun θ => ?_, ?_⟩
      · have h2 := updated_pos hr hw t (Fin.init h) (h (Fin.last t)) θ
        have h3 := hs θ
        rw [forgetful]
        rcases h1.eq_or_lt with rfl | h1
        · linarith
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h1) h2) (mul_nonneg h0 h3.le)
      · simp only [forgetful]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_updated hr hw t (Fin.init h) (h (Fin.last t)), hs1]
        ring
  exact ⟨fun t h => (key t h).1, fun t h => (key t h).2⟩

/-- What the learner takes away from `θ` is at most the part `s` of what the others can get. -/
theorem forgetful_keeps [Fintype O] (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) (h0 : 0 ≤ s) (h1 : s ≤ 1) (θ : Θ) :
    Keeps r (forgetful s share r) θ (1 - s * (1 - share θ)) := fun t h o => by
  rw [forgetful_snoc]
  have h2 := updated_le_one hr (forgetful_proper hr hs hs1 h0 h1) t h o θ
  nlinarith [mul_nonneg (mul_nonneg h0 (hs θ).le) (sub_nonneg.mpr h2)]

/-- Without forgetting, the shares are those of a Bayesian. -/
theorem forgetful_zero [Fintype O] (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) : forgetful 0 share r = posterior r share := by
  funext t h θ
  induction t generalizing θ with
  | zero => simp [forgetful, posterior, probability, hs1]
  | succ t ih =>
    have h1 : 0 < ∑ j, share j * probability (r j) t (Fin.init h) :=
      (ideas_run hr hs hs1 t (Fin.init h)).price_pos
    simp only [forgetful, updated, weighed, ih, posterior, probability]
    simp only [div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_div_div_cancel_right₀ h1.ne']
    simp only [mul_assoc]
    ring

omit [Fintype Θ] in
/-- If everything is forgotten after each round, the shares never change. So the learner quotes the
average of all ideas, and for two ideas with equal shares this is `both`. -/
theorem forgetful_one [Fintype Θ] (t : ℕ) (h : Fin t → O) : forgetful 1 share r t h = share := by
  cases t <;> simp [forgetful]

/-- The best predictions for a condition that changes with the chance `s` per round, `sticky`, are
those of a learner who forgets the part `2 s`. -/
theorem sticky_eq_forgetful [Fintype O] {p e : Chances O} (hp : Proper p) (he : Proper e)
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : sticky s p e =
      weighed (fun x => if x then p else e) (forgetful (2 * s) (fun _ : Bool => 1 / 2)
        fun x => if x then p else e) := by
  have key : ∀ t (h : Fin t → O) (x : Bool), forgetful (2 * s) (fun _ : Bool => 1 / 2)
      (fun x => if x then p else e) t h x = (1 + (if x then 1 else -1) * hunch s p e t h) / 2 :=
    fun t => by
      induction t with
      | zero => intro h x; simp [forgetful, hunch]
      | succ t ih =>
        intro h x
        obtain ⟨h, o, rfl⟩ : ∃ (g : Fin t → O) (o : O), h = Fin.snoc g o :=
          ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
        have h2 := hp.pos t h o
        have h3 := he.pos t h o
        have h4 := abs_le.mp (abs_hunch_le hp he h0 h1 t h)
        have h5 : p t h o + e t h o + hunch s p e t h * (p t h o - e t h o) ≠ 0 := by
          have h6 : p t h o + e t h o + hunch s p e t h * (p t h o - e t h o) =
            (1 + hunch s p e t h) * p t h o + (1 - hunch s p e t h) * e t h o := by ring
          rw [h6]
          rcases h4.1.eq_or_lt with h7 | h7
          · rw [← h7]; norm_num; exact h3.ne'
          · exact (add_pos_of_pos_of_nonneg (mul_pos (by linarith) h2)
              (mul_nonneg (by linarith) h3.le)).ne'
        have h6 := (add_pos h2 h3).ne'
        rw [forgetful_snoc, hunch_snoc]
        simp only [updated, weighed, Fintype.sum_bool, ih, sway]
        have h7 : 1 + hunch s p e t h * ((p t h o - e t h o) / (p t h o + e t h o)) =
          (p t h o + e t h o + hunch s p e t h * (p t h o - e t h o)) / (p t h o + e t h o) := by
          field_simp
        have h8 : (1 + 1 * hunch s p e t h) / 2 * p t h o +
            (1 + -1 * hunch s p e t h) / 2 * e t h o =
            (p t h o + e t h o + hunch s p e t h * (p t h o - e t h o)) / 2 := by ring
        rw [h7]
        cases x <;> simp only [ite_true, Bool.false_eq_true, ite_false, h8] <;> field_simp <;> ring
  funext t h o
  simp only [sticky, timed, weighed, Fintype.sum_bool, key]
  simp
  ring

end Learners

/-! ## §2. How often the truth is doubted -/

section Conversions

variable {O Θ : Type*} [Fintype O] [Fintype Θ] {r : Θ → Chances O} {w : Shares O Θ} {share : Θ → ℝ}
  {s a b : ℝ}

omit [Fintype O] in
/-- Conversions can be counted on any scale: only the two levels have to correspond. -/
theorem rises_congr {M M' : (t : ℕ) → (Fin t → O) → ℝ} {a' b' : ℝ}
    (h1 : ∀ t h, M t h ≤ a ↔ M' t h ≤ a') (h2 : ∀ t h, b ≤ M t h ↔ b' ≤ M' t h) (t : ℕ)
    (h : Fin t → O) : rises a b M t h = rises a' b' M' t h := by
  induction t with
  | zero => simp only [rises, watch, h1, h2]
  | succ t ih => simp only [rises, watch, ih, h1, h2]

/-- **The Inverse of a True Idea's Share**: for a Bayesian it is a fair price if the idea is true.
For a learner that keeps at least the part `k` of each share, it grows at most by `1 / k` per round
on average. -/
theorem inverse_share (hr : ∀ θ, Proper (r θ)) (hw : ProperShares w) {θ : Θ} {k : ℝ} (hk0 : 0 < k)
    (hk : Keeps r w θ k) (t : ℕ) (h : Fin t → O) :
    ∑ o, r θ t h o * (1 / w (t + 1) (Fin.snoc h o) θ) ≤ 1 / k * (1 / w t h θ) := by
  have h1 := hw.pos t h θ
  calc _ ≤ ∑ o, 1 / k * (1 / w t h θ) * weighed r w t h o := Finset.sum_le_sum fun o _ => by
        have h2 := (hr θ).pos t h o
        have h3 := weighed_pos hr hw t h o
        refine (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
          (mul_pos hk0 (updated_pos hr hw t h o θ)) (hk t h o)) h2.le).trans (le_of_eq ?_)
        rw [updated]
        field_simp
    _ = _ := by rw [← Finset.mul_sum, (weighed_proper hr hw).sum_one, mul_one]

open Classical in
/-- **The Truth Is Seldom Doubted**: suppose that `θ` is true. A learner whose shares depend on the
past in any way, but who keeps at least the part `k` of each share, is converted away from `θ` at
least `n` times within `T` rounds with a chance of at most `(1 / k) ^ T * ((1 - b) / (1 - a)) ^ n`.
A conversion is a rise of all other ideas together from a share of at most `a` to one of at least
`b`. -/
theorem conversions_le (hr : ∀ θ, Proper (r θ)) (hw : ProperShares w) {θ : Θ} {k : ℝ} (hk0 : 0 < k)
    (hk1 : k ≤ 1) (hk : Keeps r w θ k) (hab : a < b) (hb : b < 1) (n T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => n ≤ (rises a b (fun t h => 1 - w t h θ) T h).1),
      probability (r θ) T h ≤ (1 / k) ^ T * ((1 - b) / (1 - a)) ^ n := by
  have ha1 : 0 < 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  have h1 := rises_le_of_growth (M := fun t h => 1 / w t h θ) (hr θ) ((one_le_div hk0).mpr hk1)
    (inverse_share hr hw hk0 hk)
    (fun t h => (one_div_pos.mpr (hw.pos t h θ)).le) (one_div_pos.mpr ha1)
    (one_div_lt_one_div_of_lt hb1 (by linarith)) n T
  have h2 : ∀ h : Fin T → O, rises a b (fun t h => 1 - w t h θ) T h =
      rises (1 / (1 - a)) (1 / (1 - b)) (fun t h => 1 / w t h θ) T h :=
    rises_congr (fun t h => by
        rw [one_div_le_one_div (hw.pos t h θ) ha1]
        constructor <;> intro <;> linarith)
      (fun t h => by
        rw [one_div_le_one_div hb1 (hw.pos t h θ)]
        constructor <;> intro <;> linarith) T
  simp only [h2]
  have h3 : 1 / (1 - a) / (1 / (1 - b)) = (1 - b) / (1 - a) := by field_simp
  rwa [h3] at h1

open Classical in
/-- **Whoever Forgets and Keeps Being Converted Has the Wrong List**: if `θ` is true, a learner that
forgets the part `s` is converted away from it `n` times within `T` rounds with a chance of at most
`((1 - b) / (1 - a)) ^ n / (1 - s (1 - share θ)) ^ T`. For `s = 0` the bound does not depend on `T`.
-/
theorem forgetful_conversions (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) (h0 : 0 ≤ s) (h1 : s ≤ 1) (θ : Θ) (hab : a < b) (hb : b < 1)
    (n T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O =>
        n ≤ (rises a b (fun t h => 1 - forgetful s share r t h θ) T h).1),
      probability (r θ) T h ≤
        ((1 - b) / (1 - a)) ^ n / (1 - s * (1 - share θ)) ^ T := by
  have h2 := hs θ
  have h3 : share θ ≤ 1 := hs1 ▸ Finset.single_le_sum (fun j _ => (hs j).le) (Finset.mem_univ θ)
  have h4 : 0 < 1 - s * (1 - share θ) := by nlinarith
  refine (conversions_le hr (forgetful_proper hr hs hs1 h0 h1) h4 (by nlinarith)
    (forgetful_keeps hr hs hs1 h0 h1 θ) hab hb n T).trans (le_of_eq ?_)
  rw [one_div, inv_pow, inv_mul_eq_div]

/-! ### The number that one should expect -/

/-- The profit of somebody who always holds one piece while a rise is under way. -/
private noncomputable def profit (a b : ℝ) (s : ℕ × Bool) (m : ℝ) : ℝ :=
  (b - a) * s.1 + if s.2 then m - a else 0

private theorem profit_watch_le (a b : ℝ) (s : ℕ × Bool) (m : ℝ) :
    profit a b (watch a b s m) m ≤ profit a b s m := by
  obtain ⟨n, c⟩ := s
  cases c
  · by_cases h : m ≤ a
    · simp [watch, profit, h]
    · simp [watch, profit, h]
  · by_cases h : b ≤ m
    · simp only [watch, profit, h, ite_true, Bool.false_eq_true, ite_false]
      push_cast
      linarith
    · simp [watch, profit, h]

omit [Fintype Θ] in
/-- If a price grows on average by at most `d` per round, one should expect at most
`(d T + a) / (b - a)` rises from `a` to `b` within `T` rounds. This is Doob's inequality. -/
theorem mean_rises_le {r : Chances O} (hr : Proper r) {M : (t : ℕ) → (Fin t → O) → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hM : ∀ t h, ∑ o, r t h o * M (t + 1) (Fin.snoc h o) ≤ M t h + d)
    (h0 : ∀ t h, 0 ≤ M t h) (ha : 0 ≤ a) (hab : a < b) (T : ℕ) :
    ∑ h, probability r T h * (rises a b M T h).1 ≤ (d * T + a) / (b - a) := by
  have hmean : ∀ t, ∑ h, probability r t h * profit a b (rises a b M t h) (M t h) ≤ d * t :=
    fun t => by
      induction t with
      | zero =>
        rw [Fintype.sum_unique]
        refine le_trans (le_of_eq (one_mul _)) ((profit_watch_le a b (0, false) _).trans ?_)
        simp [profit]
      | succ t ih =>
        rw [sum_probability_succ]
        have h1 : ∀ h : Fin t → O, ∑ o, r t h o * profit a b (rises a b M (t + 1) (Fin.snoc h o))
            (M (t + 1) (Fin.snoc h o)) ≤ profit a b (rises a b M t h) (M t h) + d := fun h => by
          have h2 : ∀ o, rises a b M (t + 1) (Fin.snoc h o) =
              watch a b (rises a b M t h) (M (t + 1) (Fin.snoc h o)) := fun o => by
            rw [rises, Fin.init_snoc]
          simp only [h2]
          refine (Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
            (profit_watch_le a b _ _) (hr.pos t h o).le).trans ?_
          obtain ⟨n, c⟩ := rises a b M t h
          simp only [profit, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hr.sum_one]
          cases c
          · simpa using hd
          · simp only [ite_true, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr.sum_one]
            linarith [hM t h]
        refine (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (h1 h)
          (probability_pos hr t h).le).trans ?_
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_probability hr]
        push_cast
        linarith
  rw [le_div_iff₀ (sub_pos.mpr hab), Finset.sum_mul]
  have h1 : ∀ h : Fin T → O, probability r T h * (rises a b M T h).1 * (b - a) ≤
      probability r T h * profit a b (rises a b M T h) (M T h) + probability r T h * a := by
    intro h
    have h2 := probability_pos hr T h
    have h3 : (rises a b M T h).1 * (b - a) ≤ profit a b (rises a b M T h) (M T h) + a := by
      rw [profit]
      split_ifs <;> linarith [h0 T h]
    rw [mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left h3 h2.le
  refine (Finset.sum_le_sum fun h _ => h1 h).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_probability hr, one_mul]
  linarith [hmean T]

/-- **How Many Conversions to Expect**: if `θ` is true, a learner that forgets the part `s` should
expect to be converted away from it at most `(s T / (4 c (1 - s)) + a') / (b' - a')` times within
`T` rounds. Here `c` is the first share of `θ`, and `a'` and `b'` are the odds that belong to the
shares `a` and `b`. -/
theorem mean_conversions_le (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) (h0 : 0 ≤ s) (h1 : s < 1) (θ : Θ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b < 1) (T : ℕ) :
    ∑ h, probability (r θ) T h * (rises a b (fun t h => 1 - forgetful s share r t h θ) T h).1 ≤
      (s / (4 * share θ * (1 - s)) * T + a / (1 - a)) / (b / (1 - b) - a / (1 - a)) := by
  have hw := forgetful_proper hr hs hs1 h0 h1.le
  have hc := hs θ
  have hs2 : 0 < 1 - s := sub_pos.mpr h1
  have ha1 : 0 < 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  have hle : ∀ t h, forgetful s share r t h θ ≤ 1 := fun t h =>
    hw.sum_one t h ▸ Finset.single_le_sum (fun j _ => (hw.pos t h j).le) (Finset.mem_univ θ)
  have hstep : ∀ t h, ∑ o, r θ t h o * (1 / forgetful s share r (t + 1) (Fin.snoc h o) θ - 1) ≤
      1 / forgetful s share r t h θ - 1 + s / (4 * share θ * (1 - s)) := fun t h => by
    have h2 : ∀ o, 1 / forgetful s share r (t + 1) (Fin.snoc h o) θ ≤
        1 / updated r (forgetful s share r) t h o θ + s / (4 * share θ * (1 - s)) := fun o => by
      have h3 := updated_pos hr hw t h o θ
      rw [forgetful_snoc]
      set u := updated r (forgetful s share r) t h o θ
      have h4 : 0 < (1 - s) * u + s * share θ :=
        add_pos_of_pos_of_nonneg (mul_pos hs2 h3) (mul_nonneg h0 hc.le)
      have h5 : 1 / ((1 - s) * u + s * share θ) - 1 / u =
          s * (u - share θ) / (u * ((1 - s) * u + s * share θ)) := by
        field_simp
        ring
      have h6 : s * (u - share θ) / (u * ((1 - s) * u + s * share θ)) ≤
          s / (4 * share θ * (1 - s)) := by
        rw [div_le_div_iff₀ (mul_pos h3 h4) (by positivity)]
        have h7 : (u - share θ) * (4 * share θ) ≤ u ^ 2 := by
          nlinarith [sq_nonneg (u - 2 * share θ)]
        have h8 : 0 ≤ u * (s * share θ) := by positivity
        calc _ = s * (1 - s) * ((u - share θ) * (4 * share θ)) := by ring
          _ ≤ s * (1 - s) * u ^ 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
          _ ≤ s * (u * ((1 - s) * u + s * share θ)) := by nlinarith [mul_nonneg h0 h8]
      linarith
    have h3 : ∑ o, r θ t h o * (1 / updated r (forgetful s share r) t h o θ) =
        1 / forgetful s share r t h θ := by
      have h4 : ∀ o, r θ t h o * (1 / updated r (forgetful s share r) t h o θ) =
          1 / forgetful s share r t h θ * weighed r (forgetful s share r) t h o := fun o => by
        have h5 := ((hr θ).pos t h o).ne'
        have h6 := (weighed_pos hr hw t h o).ne'
        have h7 := (hw.pos t h θ).ne'
        rw [updated]
        field_simp
      simp only [h4]
      rw [← Finset.mul_sum, (weighed_proper hr hw).sum_one, mul_one]
    calc _ ≤ ∑ o, r θ t h o * (1 / updated r (forgetful s share r) t h o θ +
            s / (4 * share θ * (1 - s)) - 1) := Finset.sum_le_sum fun o _ =>
          mul_le_mul_of_nonneg_left (by linarith [h2 o]) ((hr θ).pos t h o).le
      _ = _ := by
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, h3,
            ← Finset.sum_mul, (hr θ).sum_one]
          ring
  have hodds : ∀ {x y : ℝ}, 0 < x → y < 1 → (1 - x ≤ y ↔ 1 / x - 1 ≤ y / (1 - y)) ∧
      (y ≤ 1 - x ↔ y / (1 - y) ≤ 1 / x - 1) := fun {x y} hx hy => by
    have hy1 : 0 < 1 - y := by linarith
    have h2 : 1 / x - 1 = (1 - x) / x := by field_simp
    rw [h2, div_le_div_iff₀ hx hy1, div_le_div_iff₀ hy1 hx]
    constructor <;> constructor <;> intro <;> nlinarith
  have h2 : ∀ h : Fin T → O, rises a b (fun t h => 1 - forgetful s share r t h θ) T h =
      rises (a / (1 - a)) (b / (1 - b)) (fun t h => 1 / forgetful s share r t h θ - 1) T h :=
    rises_congr (fun t h => (hodds (hw.pos t h θ) (hab.trans hb)).1)
      (fun t h => (hodds (hw.pos t h θ) hb).2) T
  simp only [h2]
  refine mean_rises_le (M := fun t h => 1 / forgetful s share r t h θ - 1) (hr θ)
    (div_nonneg h0 (by positivity)) hstep (fun t h => ?_) (div_nonneg ha ha1.le) ?_ T
  · rw [sub_nonneg, one_le_div (hw.pos t h θ)]
    exact hle t h
  · rw [div_lt_div_iff₀ ha1 hb1]
    nlinarith

end Conversions

/-! ## §3. When conversions come back -/

section Return

variable {O Θ : Type*} [Fintype O] [Fintype Θ] {r : Θ → Chances O} {share : Θ → ℝ} {s a b : ℝ}

/-- An outcome that is at least `g` times as likely for `θ` as for every other idea divides the odds
against `θ` by `g`. Forgetting gives back a little. -/
theorem odds_step (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ = 1)
    (h0 : 0 ≤ s) (h1 : s < 1) {g : ℝ} (hg : 0 < g) {θ : Θ} {t : ℕ} {h : Fin t → O} {o : O}
    (hgood : ∀ j, j ≠ θ → g * r j t h o ≤ r θ t h o) :
    1 / forgetful s share r (t + 1) (Fin.snoc h o) θ - 1 ≤
      1 / (g * (1 - s)) * (1 / forgetful s share r t h θ - 1) + s / (1 - s) := by
  classical
  have hw := forgetful_proper hr hs hs1 h0 h1.le
  have hs2 : 0 < 1 - s := sub_pos.mpr h1
  have hu := updated_pos hr hw t h o θ
  have hW := hw.pos t h θ
  have hR := (hr θ).pos t h o
  have h2 : 1 / updated r (forgetful s share r) t h o θ - 1 ≤
      1 / g * (1 / forgetful s share r t h θ - 1) := by
    have h3 : weighed r (forgetful s share r) t h o ≤
        forgetful s share r t h θ * r θ t h o +
          (1 - forgetful s share r t h θ) * (r θ t h o / g) := by
      rw [weighed, ← Finset.add_sum_erase _ _ (Finset.mem_univ θ), ← hw.sum_one t h,
        ← Finset.add_sum_erase Finset.univ (forgetful s share r t h) (Finset.mem_univ θ),
        add_sub_cancel_left, Finset.sum_mul]
      refine add_le_add_right (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
        (hw.pos t h j).le) _
      rw [le_div_iff₀' hg]
      exact hgood j (Finset.ne_of_mem_erase hj)
    rw [updated, one_div_div, sub_le_iff_le_add, div_le_iff₀ (mul_pos hW hR)]
    refine h3.trans (le_of_eq ?_)
    field_simp
    ring
  have h3 : 1 / forgetful s share r (t + 1) (Fin.snoc h o) θ ≤
      1 / (1 - s) * (1 / updated r (forgetful s share r) t h o θ) := by
    rw [forgetful_snoc, one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos hs2 hu)
      (le_add_of_nonneg_right (mul_nonneg h0 (hs θ).le))
  have h4 := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hs2).le
  have h5 : 1 / (1 - s) = 1 + s / (1 - s) := by field_simp; ring
  have h6 : 1 / (g * (1 - s)) = 1 / (1 - s) * (1 / g) := by field_simp
  rw [h6, mul_assoc]
  linarith

/-- **A Learner That Forgets Comes Back**: let the last `L` outcomes each have been at least `g`
times as likely for `θ` as for every other idea. However badly `θ` did before, all other ideas
together have at most the share `(1 / (g (1 - s))) ^ L / (s c)`, plus about `s g / (g - 1)`. So the
learner is converted after about `log (1 / (s c)) / log g` rounds. -/
theorem comes_back (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ = 1)
    (h0 : 0 < s) (h1 : s < 1) {g : ℝ} (hg : 1 < g * (1 - s)) {θ : Θ} {m L : ℕ}
    (h : Fin (m + L) → O) (hgood : ∀ i (hi : i < L) j, j ≠ θ →
      g * r j (m + i) (upTo (by omega) h) (h ⟨m + i, by omega⟩) ≤
        r θ (m + i) (upTo (by omega) h) (h ⟨m + i, by omega⟩)) :
    1 - forgetful s share r (m + L) h θ ≤
      (1 / (g * (1 - s))) ^ L / (s * share θ) + s / (1 - s) / (1 - 1 / (g * (1 - s))) := by
  have hw := forgetful_proper hr hs hs1 h0.le h1.le
  have hs2 : 0 < 1 - s := sub_pos.mpr h1
  have hg0 : 0 < g := pos_of_mul_pos_left (one_pos.trans hg) hs2.le
  have hc := hs θ
  have hx : 0 < 1 - 1 / (g * (1 - s)) := sub_pos.mpr ((div_lt_one (one_pos.trans hg)).mpr hg)
  have hx0 : 0 < 1 / (g * (1 - s)) := one_div_pos.mpr (one_pos.trans hg)
  have hB : 0 ≤ s / (1 - s) := (div_pos h0 hs2).le
  have key : 1 / forgetful s share r (m + L) h θ - 1 ≤
      (1 / (g * (1 - s))) ^ L / (s * share θ) + s / (1 - s) / (1 - 1 / (g * (1 - s))) := by
    induction L with
    | zero =>
      have h2 : s * share θ ≤ forgetful s share r m h θ := by
        cases m with
        | zero => exact mul_le_of_le_one_left hc.le h1.le
        | succ m =>
          obtain ⟨h, o, rfl⟩ : ∃ (g : Fin m → O) (o : O), h = Fin.snoc g o :=
            ⟨Fin.init h, h (Fin.last m), (Fin.snoc_init_self h).symm⟩
          rw [forgetful_snoc]
          exact le_add_of_nonneg_left (mul_nonneg hs2.le (updated_pos hr hw m h o θ).le)
      have h3 := one_div_le_one_div_of_le (mul_pos h0 hc) h2
      have h4 := div_nonneg hB hx.le
      rw [pow_zero]
      change 1 / forgetful s share r m h θ - 1 ≤ _
      linarith
    | succ L ih =>
      have h2 := ih (Fin.init h) fun i hi j hj => hgood i (by omega) j hj
      have h3 := odds_step (t := m + L) hr hs hs1 h0.le h1 hg0 (h := Fin.init h)
        (o := h (Fin.last (m + L))) fun j hj => hgood L L.lt_succ_self j hj
      rw [Fin.snoc_init_self (n := m + L) (α := fun _ => O) h] at h3
      refine h3.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h2 hx0.le) _).trans
        (le_of_eq ?_))
      generalize 1 / (g * (1 - s)) = x at hx
      generalize s / (1 - s) = y
      field_simp
      ring
  have h2 := hw.pos (m + L) h θ
  have h3 : forgetful s share r (m + L) h θ ≤ 1 := hw.sum_one (m + L) h ▸
    Finset.single_le_sum (fun j _ => (hw.pos (m + L) h j).le) (Finset.mem_univ θ)
  refine le_trans ?_ key
  rw [le_sub_iff_add_le, le_div_iff₀ h2]
  nlinarith [sq_nonneg (1 - forgetful s share r (m + L) h θ)]

/-! ### A Bayesian who is never converted -/

/-- A history that goes on with `o` for `L` rounds. -/
def push {T : ℕ} (h : Fin T → O) (o : O) : (L : ℕ) → (Fin (T + L) → O)
  | 0 => h
  | L + 1 => Fin.snoc (push h o L) o

omit [Fintype O] in
private theorem push_apply {T : ℕ} (h : Fin T → O) (o : O) {i L : ℕ} (hi : i < L) :
    push h o L ⟨T + i, by omega⟩ = o := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [push]
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hi) with h1 | rfl
    · exact (Fin.snoc_castSucc (α := fun _ => O) o (push h o L) ⟨T + i, by omega⟩).trans (ih h1)
    · exact Fin.snoc_last (α := fun _ => O) o (push h o i)

omit [Fintype O] in
private theorem waits_of_le {M : (t : ℕ) → (Fin t → O) → ℝ} (hab : a < b) {t : ℕ} {h : Fin t → O}
    (hM : M t h ≤ a) : (rises a b M t h).2 = true := by
  have key : ∀ x : ℕ × Bool, (watch a b x (M t h)).2 = true := by
    rintro ⟨n, c⟩
    cases c <;> simp [watch, hM, not_le.mpr (hM.trans_lt hab)]
  cases t <;> exact key _

omit [Fintype O] in
private theorem rests_of_ge {M : (t : ℕ) → (Fin t → O) → ℝ} (hab : a < b) {t : ℕ} {h : Fin t → O}
    (hM : b ≤ M t h) : (rises a b M t h).2 = false := by
  have key : ∀ x : ℕ × Bool, (watch a b x (M t h)).2 = false := by
    rintro ⟨n, c⟩
    cases c <;> simp [watch, hM, not_le.mpr (hab.trans_le hM)]
  cases t <;> exact key _

omit [Fintype O] in
private theorem rises_push (M : (t : ℕ) → (Fin t → O) → ℝ) {T : ℕ} (h : Fin T → O) (o : O) (L : ℕ) :
    (rises a b M T h).1 ≤ (rises a b M (T + L) (push h o L)).1 ∧
      ((rises a b M T h).2 = true → rises a b M (T + L) (push h o L) = rises a b M T h ∨
        (rises a b M T h).1 + 1 ≤ (rises a b M (T + L) (push h o L)).1) := by
  have hwatch : ∀ (x : ℕ × Bool) m, x.1 ≤ (watch a b x m).1 ∧
      (x.2 = true → watch a b x m = x ∨ x.1 + 1 ≤ (watch a b x m).1) := by
    rintro ⟨n, c⟩ m
    cases c <;> simp only [watch, Bool.false_eq_true, ite_false, ite_true] <;> split_ifs <;> simp
  induction L with
  | zero => exact ⟨le_rfl, fun _ => .inl rfl⟩
  | succ L ih =>
    have h1 : rises a b M (T + (L + 1)) (push h o (L + 1)) =
        watch a b (rises a b M (T + L) (push h o L)) (M (T + (L + 1)) (push h o (L + 1))) := by
      change watch a b (rises a b M (T + L) (Fin.init (push h o (L + 1)))) _ = _
      rw [push, Fin.init_snoc]
      rfl
    obtain ⟨h2, h3⟩ := hwatch (rises a b M (T + L) (push h o L))
      (M (T + (L + 1)) (push h o (L + 1)))
    rw [h1]
    refine ⟨ih.1.trans h2, fun h4 => ?_⟩
    rcases ih.2 h4 with h5 | h5
    · rw [h5] at h3 ⊢
      exact h3 h4
    · exact .inr (h5.trans h2)

/-- The idea `true` says that the outcome is `true` with the chance `3 / 4`, and `false` says so
with the chance `1 / 4`. -/
noncomputable def leaning (x : Bool) : Chances Bool := fun _ _ o => if o = x then 3 / 4 else 1 / 4

theorem leaning_proper (x : Bool) : Proper (leaning x) where
  pos t h o := by rw [leaning]; split_ifs <;> norm_num
  sum_one t h := by cases x <;> simp [leaning] <;> norm_num

private theorem half_sum : ∑ _x : Bool, (1 / 2 : ℝ) = 1 := by simp

/-- **Somebody Who Remembers Everything Need Not Notice**: let first one idea be right for a while,
then the other one, and so on, with the first one ahead in total. Then a Bayesian is never converted
at all, and somebody who forgets a small part `s` is converted as often as one likes. -/
theorem silent_posterior (ha : a < 1 / 2) (hb : 1 / 2 < b) (h0 : 0 < s) (h1 : s ≤ 1 / 10)
    (hsa : 2 * s < a) (hsb : 2 * s < 1 - b) (n : ℕ) :
    ∃ (T : ℕ) (h : Fin T → Bool),
      (∀ x, (rises a b (fun t h => posterior leaning (fun _ => 1 / 2) t h x) T h).1 = 0) ∧
      n ≤ (rises a b (fun t h => forgetful s (fun _ => 1 / 2) leaning t h false) T h).1 := by
  have hr := leaning_proper
  have hs : ∀ _ : Bool, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
  have hab : a < b := ha.trans hb
  -- The Bayesian's state: no conversions so far, and `true` ahead by the factor `3 ^ K`.
  let Calm : (K t : ℕ) → (Fin t → Bool) → Prop := fun K t h =>
    probability (leaning false) t h * 3 ^ K ≤ probability (leaning true) t h ∧
    (rises a b (fun t h => posterior leaning (fun _ => 1 / 2) t h false) t h).1 = 0 ∧
    rises a b (fun t h => posterior leaning (fun _ => 1 / 2) t h true) t h = (0, false)
  have hpost : ∀ {t} {h : Fin t → Bool}, probability (leaning false) t h ≤
      probability (leaning true) t h → posterior leaning (fun _ => 1 / 2) t h false < b ∧
        a < posterior leaning (fun _ => 1 / 2) t h true := fun {t h} h2 => by
    have h3 := probability_pos (hr false) t h
    have h4 := probability_pos (hr true) t h
    simp only [posterior, Fintype.sum_bool]
    constructor
    · refine lt_of_le_of_lt ?_ hb
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    · refine ha.trans_le ?_
      rw [div_le_div_iff₀ two_pos (by positivity)]
      linarith
  have hcalm : ∀ {K t} {h : Fin t → Bool} (o : Bool) (K' : ℕ), Calm K t h →
      (if o then K' = K + 1 else K = K' + 1) → Calm K' (t + 1) (Fin.snoc h o) :=
    fun {K t h} o K' h2 h3 => by
      obtain ⟨h4, h5, h6⟩ := h2
      have h7 : probability (leaning false) (t + 1) (Fin.snoc h o) * 3 ^ K' ≤
          probability (leaning true) (t + 1) (Fin.snoc h o) := by
        rw [probability_snoc, probability_snoc]
        cases o
        · simp only [Bool.false_eq_true, ite_false] at h3
          subst h3
          rw [pow_succ] at h4
          simp only [leaning, ite_true, Bool.false_eq_true, ite_false]
          linarith
        · simp only [ite_true] at h3
          subst h3
          rw [pow_succ]
          simp only [leaning, ite_true, Bool.true_eq_false, ite_false]
          linarith
      have h8 := hpost ((le_mul_of_one_le_right (probability_pos (hr false) _ _).le
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))).trans h7)
      refine ⟨h7, ?_, ?_⟩
      · rw [rises, Fin.init_snoc]
        generalize rises a b (fun t h => posterior leaning (fun _ => 1 / 2) t h false) t h = x at h5
        obtain ⟨m, c⟩ := x
        cases c <;> simp only [watch, not_le.mpr h8.1, Bool.false_eq_true, ite_false, ite_true]
        · split_ifs <;> exact h5
        · exact h5
      · rw [rises, Fin.init_snoc, h6]
        simp only [watch, not_le.mpr h8.2, Bool.false_eq_true, ite_false]
  have hcalmT : ∀ {K t} {h : Fin t → Bool} (L : ℕ), Calm K t h →
      Calm (K + L) (t + L) (push h true L) := fun {K t h} L h2 => by
    induction L with
    | zero => exact h2
    | succ L ih => exact hcalm true _ ih (by simp; omega)
  have hcalmF : ∀ {K t} {h : Fin t → Bool} (L : ℕ), Calm (K + L) t h →
      Calm K (t + L) (push h false L) := fun {K t h} L => by
    induction L generalizing K with
    | zero => exact id
    | succ L ih =>
      intro h2
      have h3 : Calm (K + 1 + L) t h := by rwa [show K + 1 + L = K + (L + 1) by omega]
      exact hcalm false _ (ih h3) (by simp)
  -- After `L` rounds the one who forgets believes whoever was right in them.
  have hg : 1 < 3 * (1 - s) := by linarith
  have hx0 : 0 < 1 / (3 * (1 - s)) := by positivity
  have hx1 : 1 / (3 * (1 - s)) ≤ 2 / 5 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have htail : s / (1 - s) / (1 - 1 / (3 * (1 - s))) ≤ 2 * s := by
    rw [div_div, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith [mul_le_mul_of_nonneg_left hx1 (by linarith : 0 ≤ 1 - s)]
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one
    (mul_pos (mul_pos h0 (hs true)) (lt_min (sub_pos.mpr hsa) (sub_pos.mpr hsb)))
    (show 1 / (3 * (1 - s)) < 1 by linarith)
  have hturn : ∀ {t} (h : Fin t → Bool) (x : Bool),
      1 - forgetful s (fun _ => 1 / 2) leaning (t + L) (push h x L) x < min a (1 - b) :=
    fun {t} h x => by
      have h2 := comes_back (θ := x) (share := fun _ => 1 / 2) hr hs half_sum h0 (by linarith) hg
        (push h x L) (fun i hi j hj => by
          simp only [push_apply h x hi, leaning, ite_true, ite_eq_right hj.symm]
          norm_num)
      have h3 : (1 / (3 * (1 - s))) ^ L / (s * (1 / 2)) < min (a - 2 * s) (1 - b - 2 * s) := by
        rw [div_lt_iff₀' (by positivity)]
        exact hL
      rw [min_sub_sub_right] at h3
      linarith
  have hsum : ∀ {t} (h : Fin t → Bool), forgetful s (fun _ => 1 / 2) leaning t h false =
      1 - forgetful s (fun _ => 1 / 2) leaning t h true := fun {t} h => by
    have h2 := (forgetful_proper hr hs half_sum h0.le (by linarith)).sum_one t h
    rw [Fintype.sum_bool] at h2
    linarith
  have hmain : ∀ n, ∃ (K T : ℕ) (h : Fin T → Bool), Calm K T h ∧
      n ≤ (rises a b (fun t h => forgetful s (fun _ => 1 / 2) leaning t h false) T h).1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, 0, Fin.elim0, ⟨by simp [probability], ?_, ?_⟩, Nat.zero_le _⟩
      · simp only [rises, watch, Bool.false_eq_true, ite_false]
        split_ifs <;> rfl
      · have h2 := (hpost (t := 0) (h := Fin.elim0) (by simp [probability])).2
        simp only [rises, watch, not_le.mpr h2, Bool.false_eq_true, ite_false]
    | succ n ih =>
      obtain ⟨K, T, h, h2, h3⟩ := ih
      refine ⟨K, T + L + L, push (push h true L) false L, hcalmF L (hcalmT L h2), ?_⟩
      have h4 := (rises_push (a := a) (b := b)
        (fun t h => forgetful s (fun _ => 1 / 2) leaning t h false) h true L).1
      obtain ⟨-, h5⟩ := rises_push (a := a) (b := b)
        (fun t h => forgetful s (fun _ => 1 / 2) leaning t h false) (push h true L) false L
      have h6 : (rises a b (fun t h => forgetful s (fun _ => 1 / 2) leaning t h false) (T + L)
          (push h true L)).2 = true := waits_of_le hab (by
        rw [hsum]
        exact ((hturn h true).trans_le (min_le_left _ _)).le)
      have h7 : (rises a b (fun t h => forgetful s (fun _ => 1 / 2) leaning t h false) (T + L + L)
          (push (push h true L) false L)).2 = false := rests_of_ge hab (by
        linarith [(hturn (push h true L) false).trans_le (min_le_right _ _)])
      rcases h5 h6 with h8 | h8
      · rw [h8, h6] at h7
        exact absurd h7 (by simp)
      · omega
  obtain ⟨K, T, h, ⟨-, h2, h3⟩, h4⟩ := hmain n
  refine ⟨T, h, fun x => ?_, h4⟩
  cases x
  · exact h2
  · rw [h3]

end Return

/-! ## §4. What a learner that forgets cannot overlook -/

section Tracks

variable {O Θ : Type*} [Fintype O] [Fintype Θ] {r : Θ → Chances O} {share : Θ → ℝ} {s : ℝ}

open Classical in
/-- **Every "When" Is Found**: let `k` say in each round which idea to believe. However it was made
up, a learner that forgets explains the past as well, up to its first share, the factor `1 - s` for
each round without a change, and the factor `s * share` for each change. -/
theorem forgetful_tracks (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ = 1) (h0 : 0 ≤ s) (h1 : s ≤ 1) (k : ℕ → Θ) (T : ℕ) (h : Fin T → O) :
    share (k 0) * (∏ t ∈ Finset.range T, if k (t + 1) = k t then 1 - s else s * share (k (t + 1))) *
      probability (fun t => r (k t) t) T h ≤
        probability (weighed r (forgetful s share r)) T h := by
  have hw := forgetful_proper hr hs hs1 h0 h1
  have hq := weighed_proper hr hw
  have key : share (k 0) * (∏ t ∈ Finset.range T,
      if k (t + 1) = k t then 1 - s else s * share (k (t + 1))) *
        probability (fun t => r (k t) t) T h ≤
        probability (weighed r (forgetful s share r)) T h * forgetful s share r T h (k T) := by
    induction T with
    | zero => simp [probability, forgetful]
    | succ T ih =>
      obtain ⟨h, o, rfl⟩ : ∃ (g : Fin T → O) (o : O), h = Fin.snoc g o :=
        ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
      have h2 := ih h
      have h3 := (hr (k T)).pos T h o
      have h4 := hq.pos T h o
      have h5 := probability_pos hq T h
      rw [Finset.prod_range_succ, probability_snoc, probability_snoc, forgetful_snoc]
      have h6 : probability (weighed r (forgetful s share r)) T h * forgetful s share r T h (k T) *
          r (k T) T h o ≤ probability (weighed r (forgetful s share r)) T h *
            weighed r (forgetful s share r) T h o := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun θ => forgetful s share r T h θ * r θ T h o)
          (fun j _ => (mul_pos (hw.pos T h j) ((hr j).pos T h o)).le) (Finset.mem_univ (k T))) h5.le
      have h7 := mul_le_mul_of_nonneg_right h2 h3.le
      split_ifs with hc
      · rw [hc]
        have h8 : weighed r (forgetful s share r) T h o *
            updated r (forgetful s share r) T h o (k T) =
            forgetful s share r T h (k T) * r (k T) T h o := by
          rw [updated]
          field_simp
        have h9 := mul_nonneg (mul_nonneg h5.le h4.le) (mul_nonneg h0 (hs (k T)).le)
        have h10 := mul_le_mul_of_nonneg_left h7 (sub_nonneg.mpr h1)
        have h11 : probability (weighed r (forgetful s share r)) T h *
            weighed r (forgetful s share r) T h o *
            ((1 - s) * updated r (forgetful s share r) T h o (k T) + s * share (k T)) =
            (1 - s) * (probability (weighed r (forgetful s share r)) T h *
              forgetful s share r T h (k T) * r (k T) T h o) +
            probability (weighed r (forgetful s share r)) T h *
              weighed r (forgetful s share r) T h o * (s * share (k T)) := by
          rw [mul_add, mul_left_comm _ (1 - s), mul_assoc _ (weighed _ _ _ _ _)
            (updated _ _ _ _ _ _), h8]
          ring
        rw [h11]
        linarith
      · have h8 := updated_pos hr hw T h o (k (T + 1))
        have h9 := mul_nonneg (mul_nonneg h5.le h4.le) (mul_nonneg (sub_nonneg.mpr h1) h8.le)
        have h10 := mul_le_mul_of_nonneg_left (h7.trans h6) (mul_nonneg h0 (hs (k (T + 1))).le)
        linarith
  refine key.trans (mul_le_of_le_one_right (probability_pos hq T h).le ?_)
  exact hw.sum_one T h ▸ Finset.single_le_sum (fun j _ => (hw.pos T h j).le) (Finset.mem_univ (k T))

open Classical in
/-- The same with equal shares, for a course with any number of changes. Each change costs
`log (1 / (s * c))`, where `c` is one over the number of ideas. -/
theorem forgetful_tracks_changes [Nonempty Θ] (hr : ∀ θ, Proper (r θ)) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (k : ℕ → Θ) (T : ℕ) (h : Fin T → O) {c : ℝ} (hc : c = 1 / Fintype.card Θ) {m : ℕ}
    (hm : ((Finset.range T).filter fun t => k (t + 1) ≠ k t).card = m) :
    c * ((1 - s) ^ (T - m) * (s * c) ^ m) * probability (fun t => r (k t) t) T h ≤
      probability (weighed r (forgetful s (fun _ => c) r)) T h := by
  have hc0 : 0 < c := hc ▸ one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine le_trans (le_of_eq ?_) (forgetful_tracks hr (fun _ => hc0) (by simp [hc]) h0 h1 k T h)
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range T)
    (p := fun t => k (t + 1) = k t)
  rw [Finset.card_range, hm] at h2
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hm, Nat.eq_sub_of_add_eq h2]

end Tracks

end Rati.Market
