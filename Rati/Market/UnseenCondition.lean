/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Concepts
import Rati.Market.WhenOrBoth

/-!
# A Condition That Nobody Sees

`WhenOrBoth` compares `both`, the average of two ideas, with rules that say when to believe which.
Here a condition decides in each round which idea is right, but nobody sees it. What shows of it?

* **`unseen_coin`**: nothing at all, if it is a fair coin that is tossed afresh in each round. Then
  everything that happens has exactly the chances that `both` gives. So "both at once" is the same
  as a "when" whose condition changes all the time and shows nowhere.
* **`unseen_condition`**: if the condition changes only with the chance `s` per round, it shows in
  how the outcomes of different rounds go together. The best predictions, `sticky`, form a rule that
  uses only past outcomes.
* **`rounds_needed`** (`too_soon_to_tell`, `one_can_tell`): if the two ideas disagree by the `gap`
  `q`, the number of rounds that one needs to tell this from `both` is in proportion to
  `(q + 4 s (1 - s)) / (q ^ 2 (1 - 2 s) ^ 2)`. About `1 / q` rounds are enough if the condition
  lasts for at least as long. If it changes faster, one needs more, in proportion to how often it
  changes. Near `s = 1 / 2` there is no end to it.
* **`switching_refuted`**, **`when_wins`**: nobody has to know the course that the condition takes.
  It is enough to charge about `log T` for each change. Without such a charge there is always a
  course that explains the past at least as well as `both` (`hindsight`).
* **`sight_mem`**, **`seeing_pays`**: to see the condition is worth between `1 / 2` and `log 2`
  times the gap in each round, even where nobody can find out from the outcomes that there is one.

## What is not covered

The condition does not depend on the outcomes, the chance `s` is known, and there are two ideas. The
two bounds on the number of rounds have the same form, but their constants are far apart. For ideas
whose gap changes over time, the lower bound uses the largest gap and the upper one the smallest.
-/

namespace Rati.Market

open scoped BigOperators

/-! ## §1. A condition that nobody sees -/

section Unseen

variable {O : Type*}

/-- The chance of a run of outcomes if the condition goes like `c`: `p` is right in the rounds in
which `c` is `true`, and `e` in the others. -/
def along (p e : Chances O) : (T : ℕ) → (Fin T → Bool) → (Fin T → O) → ℝ
  | 0, _, _ => 1
  | T + 1, c, h => along p e T (Fin.init c) (Fin.init h) *
      (if c (Fin.last T) then p else e) T (Fin.init h) (h (Fin.last T))

/-- The chance that the condition goes like `c`, if it is a fair coin at first and then changes with
the chance `s` from each round to the next. -/
noncomputable def course (s : ℝ) : (T : ℕ) → (Fin T → Bool) → ℝ
  | 0, _ => 1
  | 1, _ => 1 / 2
  | T + 2, c => course s (T + 1) (Fin.init c) *
      if c (Fin.last (T + 1)) = c (Fin.last T).castSucc then 1 - s else s

/-- How often the condition changes. -/
def switches : (T : ℕ) → (Fin T → Bool) → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | T + 2, c => switches (T + 1) (Fin.init c) +
      if c (Fin.last (T + 1)) = c (Fin.last T).castSucc then 0 else 1

/-- What one should expect of the condition in the next round, if one cannot see it but knows that
it changes with the chance `s` per round: `1` if `p` is surely right, `-1` if `e` is, and `0` if
one cannot say. One updates it by Bayes' rule. -/
noncomputable def hunch (s : ℝ) (p e : Chances O) : (t : ℕ) → (Fin t → O) → ℝ
  | 0, _ => 0
  | t + 1, h => (1 - 2 * s) *
      ((hunch s p e t (Fin.init h) + sway p e t (Fin.init h) (h (Fin.last t))) /
        (1 + hunch s p e t (Fin.init h) * sway p e t (Fin.init h) (h (Fin.last t))))

/-- **The Persistent Condition**: the best predictions if an unseen condition decides in each round
which idea is right, and changes with the chance `s` per round. -/
noncomputable def sticky (s : ℝ) (p e : Chances O) : Chances O := timed (hunch s p e) p e

theorem along_snoc (p e : Chances O) (T : ℕ) (c : Fin T → Bool) (x : Bool) (h : Fin T → O) (o : O) :
    along p e (T + 1) (Fin.snoc c x) (Fin.snoc h o) =
      along p e T c h * (if x then p else e) T h o := by
  rw [along]
  simp only [Fin.init_snoc, Fin.snoc_last]

theorem course_snoc (s : ℝ) (T : ℕ) (c : Fin (T + 1) → Bool) (x : Bool) :
    course s (T + 2) (Fin.snoc c x) =
      course s (T + 1) c * if x = c (Fin.last T) then 1 - s else s := by
  rw [course]
  simp only [Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]

theorem sum_snoc {X : Type*} [Fintype X] (T : ℕ) (F : (Fin (T + 1) → X) → ℝ) :
    ∑ c, F c = ∑ c : Fin T → X, ∑ x, F (Fin.snoc c x) := by
  rw [← (Fin.snocEquiv fun _ => X).sum_comp, Fintype.sum_prod_type_right]
  rfl

variable [Fintype O] {p e : Chances O} {s : ℝ}

omit [Fintype O] in
theorem hunch_snoc (s : ℝ) (p e : Chances O) (t : ℕ) (h : Fin t → O) (o : O) :
    hunch s p e (t + 1) (Fin.snoc h o) = (1 - 2 * s) *
      ((hunch s p e t h + sway p e t h o) / (1 + hunch s p e t h * sway p e t h o)) := by
  rw [hunch]
  simp only [Fin.init_snoc, Fin.snoc_last]

private theorem one_add_pos (hp : Proper p) (he : Proper e) {t : ℕ} {h : Fin t → O} {b : ℝ}
    (hb : |b| ≤ 1) (o : O) : 0 < 1 + b * sway p e t h o := by
  have h1 := abs_lt.mp ((abs_mul b (sway p e t h o)).trans_lt ((mul_le_of_le_one_left
    (abs_nonneg _) hb).trans_lt (abs_sway_lt_one hp he t h o)))
  linarith

private theorem idea_eq (hp : Proper p) (he : Proper e) (x : Bool) (t : ℕ) (h : Fin t → O) (o : O) :
    (if x then p else e) t h o =
      both p e t h o * (1 + (if x then 1 else -1) * sway p e t h o) := by
  have h1 := (add_pos (hp.pos t h o) (he.pos t h o)).ne'
  rw [both, sway]
  cases x <;> simp <;> field_simp <;> ring

theorem abs_hunch_le (hp : Proper p) (he : Proper e) (h0 : 0 ≤ s) (h1 : s ≤ 1) (t : ℕ)
    (h : Fin t → O) : |hunch s p e t h| ≤ 1 := by
  induction t with
  | zero => simp [hunch]
  | succ t ih =>
    have h2 := ih (Fin.init h)
    have h3 := one_add_pos hp he (t := t) (h := Fin.init h) h2 (h (Fin.last t))
    have h4 := abs_le.mp h2
    have h5 := abs_lt.mp (abs_sway_lt_one hp he t (Fin.init h) (h (Fin.last t)))
    rw [hunch, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
    rw [abs_div, abs_of_pos h3, div_le_one h3, abs_le]
    constructor <;> nlinarith

theorem sticky_proper (hp : Proper p) (he : Proper e) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Proper (sticky s p e) := timed_proper hp he (abs_hunch_le hp he h0 h1)

private theorem sum_last (hp : Proper p) (he : Proper e) (h0 : 0 ≤ s) (h1 : s ≤ 1) (T : ℕ)
    (h : Fin T → O) (o : O) (x : Bool) :
    ∑ c : Fin T → Bool, course s (T + 1) (Fin.snoc c x) *
      along p e (T + 1) (Fin.snoc c x) (Fin.snoc h o) =
      probability (sticky s p e) T h * both p e T h o *
        ((1 + (if x then 1 else -1) * hunch s p e T h) *
          (1 + (if x then 1 else -1) * sway p e T h o) / 2) := by
  induction T generalizing o x with
  | zero =>
    rw [Fintype.sum_unique, along_snoc, idea_eq hp he]
    simp only [course, along, hunch, probability]
    ring
  | succ T ih =>
    obtain ⟨h, o', rfl⟩ : ∃ (g : Fin T → O) (o : O), h = Fin.snoc g o :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    have h2 := ih h o' true
    have h3 := ih h o' false
    have h4 := (one_add_pos hp he (t := T) (h := h) (abs_hunch_le hp he h0 h1 T h) o').ne'
    have h5 : ∀ (c : Fin T → Bool) (y : Bool), course s (T + 2) (Fin.snoc (Fin.snoc c y) x) *
        along p e (T + 2) (Fin.snoc (Fin.snoc c y) x) (Fin.snoc (Fin.snoc h o') o) =
        (if x = y then 1 - s else s) * (if x then p else e) (T + 1) (Fin.snoc h o') o *
          (course s (T + 1) (Fin.snoc c y) *
            along p e (T + 1) (Fin.snoc c y) (Fin.snoc h o')) := fun c y => by
      rw [course_snoc, along_snoc, Fin.snoc_last]
      ring
    rw [sum_snoc]
    simp only [h5]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Fintype.sum_bool]
    rw [h2, h3, idea_eq hp he, probability_snoc, sticky, timed_eq hp he, ← sticky, hunch_snoc]
    cases x <;> simp <;> field_simp <;> ring

/-- **A Condition That Nobody Sees Is Itself a Rule**: average over all courses of a condition that
changes with the chance `s` per round. The outcomes have exactly the chances that `sticky` gives,
and `sticky` uses only past outcomes. -/
theorem unseen_condition (hp : Proper p) (he : Proper e) (h0 : 0 ≤ s) (h1 : s ≤ 1) (T : ℕ)
    (h : Fin T → O) :
    ∑ c, course s T c * along p e T c h = probability (sticky s p e) T h := by
  cases T with
  | zero => simp [course, along, probability]
  | succ T =>
    obtain ⟨h, o, rfl⟩ : ∃ (g : Fin T → O) (o : O), h = Fin.snoc g o :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    rw [sum_snoc, Finset.sum_comm]
    simp only [sum_last hp he h0 h1, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [probability_snoc, sticky, timed_eq hp he]
    ring

omit [Fintype O] in
theorem sticky_half : sticky (1 / 2) p e = both p e := by
  have h1 : hunch (1 / 2) p e = fun _ _ => 0 := by
    funext t h
    cases t with
    | zero => rfl
    | succ t => rw [hunch]; norm_num
  rw [sticky, h1, timed_zero]

theorem course_half (T : ℕ) (c : Fin T → Bool) : course (1 / 2) T c = (1 / 2) ^ T := by
  induction T with
  | zero => simp [course]
  | succ T ih =>
    cases T with
    | zero => simp [course]
    | succ T =>
      rw [course, ih, pow_succ _ (T + 1)]
      split_ifs <;> norm_num

/-- **Both at Once Is a Condition That Changes All the Time and Shows Nowhere**: if an unseen fair
coin decides afresh in each round which of the two ideas is right, then the chances of everything
that happens are exactly those of `both`. So no test tells the two apart. -/
theorem unseen_coin (hp : Proper p) (he : Proper e) (T : ℕ) (h : Fin T → O) :
    (1 / 2) ^ T * ∑ c, along p e T c h = probability (both p e) T h := by
  rw [← sticky_half, ← unseen_condition hp he (by norm_num) (by norm_num), Finset.mul_sum]
  simp only [course_half]

/-! ## §2. Changing has a price -/

/-- The rule that follows a plan for `T` rounds that was made beforehand. -/
def planned {T : ℕ} (c : Fin T → Bool) : (t : ℕ) → (Fin t → O) → ℝ := fun t _ =>
  if ht : t < T then (if c ⟨t, ht⟩ then 1 else -1) else 1

omit [Fintype O] in
theorem planned_decides {T : ℕ} (c : Fin T → Bool) : Decides (O := O) (planned c) := fun t h => by
  rw [planned]
  split_ifs <;> simp

omit [Fintype O] in
theorem probability_planned (p e : Chances O) {T : ℕ} (c : Fin T → Bool) (h : Fin T → O) :
    probability (timed (planned c) p e) T h = along p e T c h := by
  have h1 : ∀ t (ht : t ≤ T) (h : Fin t → O),
      probability (timed (planned c) p e) t h = along p e t (upTo ht c) h := fun t => by
    induction t with
    | zero => exact fun _ _ => rfl
    | succ t ih =>
      intro ht h
      rw [probability, along, ih (t.le_succ.trans ht)]
      congr 1
      have h2 : upTo ht c (Fin.last t) = c ⟨t, ht⟩ := rfl
      rw [timed, planned, dite_eq_left (Nat.lt_of_succ_le ht), h2]
      split_ifs <;> ring
  exact h1 T le_rfl h

theorem along_pos (hp : Proper p) (he : Proper e) (T : ℕ) (c : Fin T → Bool) (h : Fin T → O) :
    0 < along p e T c h := by
  rw [← probability_planned]
  exact probability_pos (timed_proper hp he (planned_decides c).abs_le) T h

/-- **In Hindsight There Is Always a When**: on every history, some course of the condition explains
what happened at least as well as `both`, and better by half of all swings minus the `dispute`. So
a rule that was not fixed beforehand has to pay for the choice. -/
theorem hindsight (hp : Proper p) (he : Proper e) (T : ℕ) (h : Fin T → O) :
    0 ≤ swings p e T h / 2 - dispute p e T h ∧ ∃ c,
      Real.log (along p e T c h / probability (both p e) T h) =
        swings p e T h / 2 - dispute p e T h := by
  constructor
  · induction T with
    | zero => simp [swings, dispute]
    | succ T ih =>
      have h0 : Real.cosh (split p e T h / 2) ≤ Real.exp |split p e T h / 2| := by
        rw [← Real.cosh_abs, ← Real.cosh_add_sinh]
        linarith [Real.sinh_nonneg_iff.mpr (abs_nonneg (split p e T h / 2))]
      have h1 := Real.log_le_log (Real.cosh_pos _) h0
      rw [Real.log_exp, abs_div, abs_two] at h1
      rw [swings, dispute]
      linarith [ih (Fin.init h)]
  · refine ⟨fun i => decide (0 ≤ split p e i (upTo i.isLt h)), ?_⟩
    rw [← probability_planned, rule_vs_both hp he (planned_decides _)]
    congr 2
    have h1 : ∀ t (ht : t ≤ T), caught (planned fun i : Fin T =>
        decide (0 ≤ split p e i (upTo i.isLt h))) p e t (upTo ht h) =
          swings p e t (upTo ht h) := fun t => by
      induction t with
      | zero => exact fun _ => rfl
      | succ t ih =>
        intro ht
        have h2 := ih (t.le_succ.trans ht)
        rw [caught, swings]
        refine congrArg₂ _ h2 ?_
        rw [planned, dite_eq_left (Nat.lt_of_succ_le ht)]
        simp only [decide_eq_true_eq]
        split_ifs with h3
        · rw [abs_of_nonneg h3, one_mul]
        · rw [abs_of_neg (not_le.mp h3), neg_one_mul]
    exact h1 T le_rfl

theorem course_pos (h0 : 0 < s) (h1 : s < 1) (T : ℕ) (c : Fin T → Bool) : 0 < course s T c := by
  induction T with
  | zero => exact one_pos
  | succ T ih =>
    cases T with
    | zero => simp [course]
    | succ T =>
      rw [course]
      refine mul_pos (ih _) ?_
      split_ifs
      exacts [sub_pos.mpr h1, h0]

theorem sum_course (s : ℝ) (T : ℕ) : ∑ c, course s T c = 1 := by
  induction T with
  | zero => simp [course]
  | succ T ih =>
    cases T with
    | zero => simp [course]
    | succ T =>
      rw [sum_snoc, ← ih]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [course_snoc, ← Finset.mul_sum, Fintype.sum_bool]
      cases c (Fin.last T) <;> simp

/-- Each change of the condition costs `log T`, and the rest at most `2`. -/
theorem description_le {T : ℕ} (hT : 2 ≤ T) (c : Fin T → Bool) :
    Real.log (1 / course (1 / T) T c) ≤ switches T c * Real.log T + 2 := by
  have hT0 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hs0 : (0 : ℝ) < 1 / T := by positivity
  have hs1 : (1 : ℝ) / T < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  generalize hs : (1 : ℝ) / T = s at hs0 hs1
  have h1 : ∀ n (c : Fin (n + 1) → Bool),
      Real.log (1 / course s (n + 1) c) ≤
        Real.log 2 + switches (n + 1) c * Real.log (1 / s) + n * Real.log (1 / (1 - s)) := by
    intro n
    have h2 := Real.log_nonneg ((one_le_div (sub_pos.mpr hs1)).mpr (by linarith : 1 - s ≤ 1))
    induction n with
    | zero => intro c; simp [course, switches]
    | succ n ih =>
      intro c
      have h3 := ih (Fin.init c)
      have h4 := one_div_pos.mpr (course_pos hs0 hs1 (n + 1) (Fin.init c))
      rw [course, switches, ← one_div_mul_one_div]
      split_ifs with h5
      · rw [Real.log_mul h4.ne' (one_div_pos.mpr (sub_pos.mpr hs1)).ne']
        push_cast
        linarith
      · rw [Real.log_mul h4.ne' (one_div_pos.mpr hs0).ne']
        push_cast
        linarith
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have hn : (0 : ℝ) < n := by push_cast at hT0; linarith
  have h2 := h1 n c
  have h3 : (n : ℝ) * Real.log (1 / (1 - s)) ≤ 1 := by
    have h4 : 1 / (1 - s) = 1 + 1 / n := by
      have h5 : 1 - s = n / (n + 1) := by
        rw [← hs, Nat.cast_add_one, eq_div_iff (by linarith), sub_mul, one_div_mul_cancel
          (by linarith)]
        ring
      rw [h5, one_div_div, add_div, div_self hn.ne']
    have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (n : ℝ) by positivity)
    rw [h4]
    calc _ ≤ (n : ℝ) * (1 / n) := mul_le_mul_of_nonneg_left (by linarith) hn.le
      _ = 1 := mul_one_div_cancel hn.ne'
  have h4 : 1 / s = (n + 1 : ℕ) := by rw [← hs, one_div_one_div]
  rw [h4] at h2
  linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]

open Classical in
/-- **All Courses at Once Are Refuted if Both Are Right**: take every course that the condition
could have taken, also in hindsight, and charge it for its description. With probability at least
`1 - δ` each of them falls behind `both` by a sixth of all gaps, up to twice its description length
plus `2 log (1 / δ)`. By `description_le` this length is about `log T` for each change. So then a
"when" explains the past better only if it changes often. -/
theorem switching_refuted (hp : Proper p) (he : Proper e) (h0 : 0 < s) (h1 : s < 1) {δ : ℝ}
    (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ c,
      2 * (Real.log (1 / course s T c) + Real.log (1 / δ)) - soFar (gap p e) T h / 6 ≤
        Real.log (along p e T c h / probability (both p e) T h)),
      probability (both p e) T h ≤ δ := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos (both_proper hp he) T h).le)
    (when_falls_behind (Θ := Fin T → Bool) hp he (fun c => (planned_decides c).abs_le)
      (course_pos h0 h1 T) (sum_course s T).le hδ T)
  obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hh).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, T, le_rfl, c, ?_⟩
  change _ - soFar _ T h / 6 ≤ Real.log (probability _ T h / probability _ T h)
  simpa only [(planned_decides c).sq, one_mul, probability_planned] using hc

open Classical in
/-- **When Wins if It Is Right and Does Not Change Too Often**: suppose that the condition takes the
course `c`, and nobody knows it. Then `sticky` beats `both` by a sixth of all gaps, minus the
description length of `c` and `2 log (1 / δ)`, with probability at least `1 - δ`. -/
theorem when_wins (hp : Proper p) (he : Proper e) (h0 : 0 < s) (h1 : s < 1) {δ : ℝ}
    (hδ : 0 < δ) (T : ℕ) (c : Fin T → Bool) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O =>
      Real.log (probability (sticky s p e) T h / probability (both p e) T h) ≤
        soFar (gap p e) T h / 6 - Real.log (1 / course s T c) - 2 * Real.log (1 / δ)),
      along p e T c h ≤ δ := by
  simp only [← probability_planned]
  have hw := planned_decides (O := O) c
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos (timed_proper hp he hw.abs_le) T h).le)
    (both_falls_behind hp he hw.abs_le hδ T)
  have h2 := (Finset.mem_filter.mp hh).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, T, le_rfl, ?_⟩
  change _ - soFar _ T h / 6 ≤ Real.log (probability _ T h / probability _ T h)
  have hc := course_pos h0 h1 T c
  have ha := along_pos hp he T c h
  have hm := probability_pos (both_proper hp he) T h
  have hS := probability_pos (sticky_proper hp he h0.le h1.le) T h
  have h3 : Real.log (course s T c) + Real.log (along p e T c h) ≤
      Real.log (probability (sticky s p e) T h) := by
    rw [← Real.log_mul hc.ne' ha.ne', ← unseen_condition hp he h0.le h1.le]
    exact Real.log_le_log (mul_pos hc ha) (Finset.single_le_sum (f := fun c => course s T c *
      along p e T c h) (fun c _ => (mul_pos (course_pos h0 h1 T c) (along_pos hp he T c h)).le)
      (Finset.mem_univ c))
  simp only [hw.sq, one_mul, probability_planned]
  rw [Real.log_div hS.ne' hm.ne', one_div (course s T c), Real.log_inv] at h2
  rw [Real.log_div hm.ne' ha.ne']
  linarith

end Unseen

/-! ## §3. How many rounds one needs -/

section Rounds

variable {O : Type*} [Fintype O] {p e : Chances O} {s q : ℝ}

/-- **How Much a Round Tells** about whether an unseen condition persists, if it changes with the
chance `s` per round and the two ideas disagree by a `gap` of `q`. This is right up to a constant
factor, by `too_soon_to_tell` and `one_can_tell`. -/
noncomputable def pace (s q : ℝ) : ℝ := (1 - 2 * s) ^ 2 * q ^ 2 / (q + 4 * s * (1 - s))

private theorem pace_facts (h0 : 0 ≤ s) (h1 : s ≤ 1) (hq : 0 < q) :
    0 < q + 4 * s * (1 - s) ∧ 0 ≤ 4 * s * (1 - s) ∧ 4 * s * (1 - s) ≤ 1 := by
  have h2 := mul_nonneg h0 (sub_nonneg.mpr h1)
  exact ⟨by linarith, by linarith, by nlinarith [sq_nonneg (1 - 2 * s)]⟩

/-- **Too Soon to Tell**: if the two ideas never disagree by a `gap` of more than `q`, then no test
can tell an unseen condition that changes with the chance `s` per round from `both`, before about
`1 / pace s q` rounds have passed. `A` and the sum are as in `too_soon_for_rules`. -/
theorem too_soon_to_tell (hp : Proper p) (he : Proper e) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hq : ∀ t h, gap p e t h ≤ q) (T : ℕ) (A : Finset (Fin T → O))
    [DecidableEq (Fin T → O)] :
    1 - √(Real.exp (2 * pace s q * T) - 1) / 2 ≤
      ∑ h ∈ A, probability (both p e) T h + ∑ h ∈ Aᶜ, probability (sticky s p e) T h := by
  have hm := both_proper hp he
  have hr := sticky_proper hp he h0 h1
  obtain ⟨hD, hD0, hD1⟩ := pace_facts h0 h1 hq0
  refine errors_ge hm hr ?_ A
  -- The bonus `1 + B * hunch ^ 2` stands for what the past already says about the condition.
  set B := 2 * q / (q + 4 * s * (1 - s)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hx : 2 * pace s q = B * (1 - 2 * s) ^ 2 * q := by
    rw [pace, hB]
    field_simp
  have hB1 : q + B * (1 - 2 * s) ^ 2 ≤ (1 + 2 * pace s q) * B := by
    have h2 : B * (q + 4 * s * (1 - s)) = 2 * q := div_mul_cancel₀ _ hD.ne'
    have h3 : 0 ≤ (1 - q ^ 2) * (4 * s * (1 - s)) ^ 2 +
        q ^ 2 * ((1 - 4 * s * (1 - s)) * (3 - 4 * s * (1 - s))) :=
      add_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _))
        (mul_nonneg (sq_nonneg q) (mul_nonneg (by linarith) (by linarith)))
    have h4 : q ≤ 4 * s * (1 - s) + 2 * (2 * pace s q) := by
      rw [pace, ← sub_nonneg]
      have h5 : 4 * s * (1 - s) + 2 * (2 * ((1 - 2 * s) ^ 2 * q ^ 2 / (q + 4 * s * (1 - s)))) - q =
          ((1 - q ^ 2) * (4 * s * (1 - s)) ^ 2 +
            q ^ 2 * ((1 - 4 * s * (1 - s)) * (3 - 4 * s * (1 - s)))) /
              (q + 4 * s * (1 - s)) := by
        field_simp
        ring
      rw [h5]
      exact div_nonneg h3 hD.le
    have h6 := mul_le_mul_of_nonneg_left h4 hB0
    linarith
  have hK := scaled_evidence hm hr (f := fun x => x ^ 2) (by norm_num) (fun x => sq_nonneg x)
    (fun x y _ _ => mul_pow x y 2)
    (V := fun t h => (1 + B * hunch s p e t h ^ 2) * Real.exp (-(2 * pace s q * t)))
    (fun _ => by simp [hunch]) (fun _ _ => mul_nonneg (by positivity) (Real.exp_pos _).le)
    fun t h => by
      set b := hunch s p e t h with hb
      have h1 : ∀ o, both p e t h o * (1 + b * sway p e t h o) ^ 2 *
          ((1 + B * hunch s p e (t + 1) (Fin.snoc h o) ^ 2) *
            Real.exp (-(2 * pace s q * (t + 1 : ℕ)))) = both p e t h o *
          ((1 + B * (1 - 2 * s) ^ 2 * b ^ 2) + (2 * b + B * (1 - 2 * s) ^ 2 * (2 * b)) *
            sway p e t h o + (b ^ 2 + B * (1 - 2 * s) ^ 2) * sway p e t h o ^ 2) *
              Real.exp (-(2 * pace s q * (t + 1 : ℕ))) := fun o => by
        have h2 := (one_add_pos hp he (h := h) (abs_hunch_le hp he h0 h1 t h) o).ne'
        rw [← hb] at h2
        rw [hunch_snoc, ← hb]
        field_simp
        ring
      simp only [sticky, timed_div hp he, ← hb, h1]
      rw [← Finset.sum_mul, sum_both_sq hp he]
      have h2 := hq t h
      have h3 : 1 + B * (1 - 2 * s) ^ 2 * b ^ 2 + (b ^ 2 + B * (1 - 2 * s) ^ 2) * gap p e t h ≤
          (1 + 2 * pace s q) * (1 + B * b ^ 2) := by
        have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ b ^ 2 + B * (1 - 2 * s) ^ 2 by positivity)
        have h5 := mul_le_mul_of_nonneg_left hB1 (sq_nonneg b)
        linarith
      have h6 := Real.add_one_le_exp (2 * pace s q)
      calc _ ≤ Real.exp (2 * pace s q) * (1 + B * b ^ 2) *
              Real.exp (-(2 * pace s q * (t + 1 : ℕ))) :=
            mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_right (by linarith)
              (by positivity))) (Real.exp_pos _).le
        _ = _ := by
            rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
            push_cast
            ring_nf
  have h2 := hK.mean_le_one hm T
  rw [← one_mul (Real.exp (2 * pace s q * T)), ← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv,
    ← Real.exp_neg, Finset.sum_mul]
  refine (Finset.sum_le_sum fun h _ => ?_).trans h2
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (Real.exp_pos _).le ?_) (sq_nonneg _)) (probability_pos hm T h).le
  exact le_add_of_nonneg_right (mul_nonneg hB0 (sq_nonneg _))

/-- The step for one outcome `a`, if one expects `b`. -/
private theorem root_step {a b k : ℝ} (ha : |a| ≤ 1) (hx : 0 < 1 + b * a) (hx1 : |b * a| ≤ 1)
    (hk : 0 ≤ k) :
    √(1 + b * a) * (1 - k * ((b + a) / (1 + b * a)) ^ 2) ≤
      (1 - k * b ^ 2) + (b / 2 - k * (2 * b - 3 / 2 * b ^ 3)) * a +
        (-(b ^ 2 / 12) - k * (3 / 4 - 21 / 4 * b ^ 2)) * a ^ 2 := by
  have h1 := sqrt_one_add_le_sub hx1
  set y := √(1 + b * a) with hy
  have hy0 : 0 < y := Real.sqrt_pos.mpr hx
  have hy2 : y ^ 2 = 1 + b * a := Real.sq_sqrt hx.le
  have h2 : 1 - 3 / 2 * (b * a) ≤ y * (1 / (1 + b * a)) ^ 2 := by
    rw [← hy2, show b * a = y ^ 2 - 1 by linarith]
    have h3 : y * (1 / y ^ 2) ^ 2 = 1 / y ^ 3 := by field_simp
    rw [h3, le_div_iff₀ (pow_pos hy0 3)]
    nlinarith [mul_nonneg (sq_nonneg (y - 1)) (show 0 ≤ 3 * y ^ 3 + 6 * y ^ 2 + 4 * y + 2 by
      positivity)]
  have h3 : b ^ 2 + (2 * b - 3 / 2 * b ^ 3) * a + (3 / 4 - 21 / 4 * b ^ 2) * a ^ 2 ≤
      (b + a) ^ 2 * (1 - 3 / 2 * (b * a)) := by
    have h4 : 0 ≤ 1 / 4 + 9 / 4 * b ^ 2 - 3 / 2 * (b * a) := by
      obtain ⟨h5, h6⟩ := abs_le.mp ha
      have h7 : a ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (a / 2 - 3 / 2 * b)]
    nlinarith [mul_nonneg (sq_nonneg a) h4]
  have h4 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))) hk
  have h5 : y * (1 - k * ((b + a) / (1 + b * a)) ^ 2) =
      y - k * ((b + a) ^ 2 * (y * (1 / (1 + b * a)) ^ 2)) := by ring
  rw [h5]
  nlinarith

/-- One round changes the affinity between an unseen condition and `both` at least by the factor
`1 - pace s q / 100`, if one takes account of what the past says about the condition. -/
private theorem sticky_step (hp : Proper p) (he : Proper e) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hq0 : 0 < q)
    (hq : ∀ t h, q ≤ gap p e t h) {k : ℝ} (hk : k = q / (75 * (q + 4 * s * (1 - s)))) (t : ℕ)
    (h : Fin t → O) :
    ∑ o, √(both p e t h o * sticky s p e t h o) *
        ((1 - k * hunch s p e (t + 1) (Fin.snoc h o) ^ 2) *
          Real.exp (pace s q / 100 * (t + 1 : ℕ))) ≤
      (1 - k * hunch s p e t h ^ 2) * Real.exp (pace s q / 100 * t) := by
  obtain ⟨hD, hD0, hD1⟩ := pace_facts h0 h1 hq0
  have hm := both_proper hp he
  have hb1 := abs_hunch_le hp he h0 h1 t h
  set b := hunch s p e t h with hb
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hkD : k * (q + 4 * s * (1 - s)) = q / 75 := by rw [hk]; field_simp
  have hx : pace s q / 100 = 3 / 4 * (k * (1 - 2 * s) ^ 2) * q := by
    rw [hk, pace]
    field_simp
    ring
  have hk1 : k * (1 - 2 * s) ^ 2 ≤ 1 / 75 := by
    have h2 : k ≤ 1 / 75 := by
      rw [hk, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    refine (mul_le_of_le_one_right hk0 ?_).trans h2
    linarith
  set l := k * (1 - 2 * s) ^ 2 with hl
  have hl0 : 0 ≤ l := by positivity
  have h2 : ∑ o, √(both p e t h o * sticky s p e t h o) *
      (1 - k * hunch s p e (t + 1) (Fin.snoc h o) ^ 2) ≤
      (1 - l * b ^ 2) + (-(b ^ 2 / 12) - l * (3 / 4 - 21 / 4 * b ^ 2)) * gap p e t h := by
    rw [← sum_both_sq hp he t h _ (b / 2 - l * (2 * b - 3 / 2 * b ^ 3))]
    refine Finset.sum_le_sum fun o _ => ?_
    have h3 := (abs_sway_lt_one hp he t h o).le
    have h4 : |b * sway p e t h o| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hb1).trans h3
    rw [sticky, sqrt_both_timed hp he, ← hb, hunch_snoc, ← hb, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      (root_step h3 (one_add_pos hp he hb1 o) h4 hl0)) (hm.pos t h o).le
    rw [hl]
    ring
  have h3 : (1 - l * b ^ 2) + (-(b ^ 2 / 12) - l * (3 / 4 - 21 / 4 * b ^ 2)) * gap p e t h ≤
      (1 - pace s q / 100) * (1 - k * b ^ 2) := by
    have h4 := hq t h
    have h5 : 0 ≤ pace s q / 100 * (k * b ^ 2) := by rw [hx]; positivity
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3 / 4 * l by positivity)
    have h7 : l * gap p e t h ≤ 1 / 75 * gap p e t h :=
      mul_le_mul_of_nonneg_right hk1 (hq0.le.trans h4)
    have h8 : k - l = k * (4 * s * (1 - s)) := by rw [hl]; ring
    have h9 : 0 ≤ k * q := by positivity
    have h10 : 0 ≤ b ^ 2 * (gap p e t h / 12 - 21 / 4 * (l * gap p e t h) - (k - l)) := by
      refine mul_nonneg (sq_nonneg b) ?_
      rw [h8]
      linarith
    rw [hx] at h5 ⊢
    linarith
  have h4 : 0 ≤ 1 - k * b ^ 2 := by
    have h5 : b ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one b).mpr hb1
    have h6 : k ≤ 1 / 75 := by
      rw [hk, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  have h5 := Real.add_one_le_exp (-(pace s q / 100))
  calc _ ≤ Real.exp (-(pace s q / 100)) * (1 - k * b ^ 2) *
        Real.exp (pace s q / 100 * (t + 1 : ℕ)) := mul_le_mul_of_nonneg_right ((h2.trans h3).trans
          (mul_le_mul_of_nonneg_right (by linarith) h4)) (Real.exp_pos _).le
    _ = _ := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
        push_cast
        ring_nf

open Classical in
/-- **One Can Tell in Time**: suppose that the two ideas always disagree by a `gap` of at least `q`.
Compare `both` with an unseen condition that changes with the chance `s` per round. Whichever of
the two is right pulls ahead by `pace s q / 50` in each round, and with probability at least
`1 - δ` luck never makes up for more than `2 log (2 / δ)`. -/
theorem one_can_tell (hp : Proper p) (he : Proper e) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hq0 : 0 < q)
    (hq : ∀ t h, q ≤ gap p e t h) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T),
      2 * Real.log (2 / δ) - pace s q / 50 * t ≤
        Real.log (probability (sticky s p e) t (upTo ht h) / probability (both p e) t (upTo ht h))),
      probability (both p e) T h ≤ δ ∧
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T),
      2 * Real.log (2 / δ) - pace s q / 50 * t ≤
        Real.log (probability (both p e) t (upTo ht h) / probability (sticky s p e) t (upTo ht h))),
      probability (sticky s p e) T h ≤ δ := by
  have hm := both_proper hp he
  have hr := sticky_proper hp he h0 h1
  obtain ⟨hD, hD0, hD1⟩ := pace_facts h0 h1 hq0
  obtain ⟨k, hk⟩ : ∃ k, k = q / (75 * (q + 4 * s * (1 - s))) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hk1 : k ≤ 1 / 2 := by
    rw [hk, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hV : ∀ t h, 1 / 2 ≤ 1 - k * hunch s p e t h ^ 2 := fun t h => by
    have h2 := (sq_le_one_iff_abs_le_one _).mpr (abs_hunch_le hp he h0 h1 t h)
    nlinarith
  have hstep := sticky_step hp he h0 h1 hq0 hq hk
  have key : ∀ {r r' : Chances O}, Proper r → Proper r' →
      (∀ t h, ∑ o, √(r t h o * r' t h o) * ((1 - k * hunch s p e (t + 1) (Fin.snoc h o) ^ 2) *
        Real.exp (pace s q / 100 * (t + 1 : ℕ))) ≤
          (1 - k * hunch s p e t h ^ 2) * Real.exp (pace s q / 100 * t)) →
      ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T),
        2 * Real.log (2 / δ) - pace s q / 50 * t ≤ Real.log (probability r' t (upTo ht h) /
          probability r t (upTo ht h))), probability r T h ≤ δ := by
    intro r r' hr hr' hs
    have hK := root_evidence hr hr'
      (V := fun t h => (1 - k * hunch s p e t h ^ 2) * Real.exp (pace s q / 100 * t))
      (fun h => by simp [hunch]) (fun t h => mul_nonneg (by linarith [hV t h]) (Real.exp_pos _).le)
      hs
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
      fun h _ _ => (probability_pos hr T h).le) (truth_survives hr hK hδ T)
    obtain ⟨t, ht, h2⟩ := (Finset.mem_filter.mp hh).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, t, ht, ?_⟩
    have h3 := div_pos (probability_pos hr' t (upTo ht h)) (probability_pos hr t (upTo ht h))
    have h4 : 2 / δ ≤ √(probability r' t (upTo ht h) / probability r t (upTo ht h)) *
        Real.exp (pace s q / 100 * t) := by
      rw [root_mul_exp h3, ← Real.exp_log (div_pos two_pos hδ), Real.exp_le_exp]
      linarith
    have h5 := mul_le_mul h4 (hV t (upTo ht h)) (by norm_num)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    refine le_trans (le_of_eq (by ring)) (h5.trans (le_of_eq (by ring)))
  exact ⟨key hm hr hstep, key hr hm fun t h => by simpa only [mul_comm] using hstep t h⟩

open Classical in
/-- **How Many Rounds One Needs**: let the two ideas always disagree by the same `gap` `q`, and let
an unseen condition change with the chance `s` per round. As long as `T ≤ 1 / (3 pace s q)`, every
test for this condition errs at least half as often as a coin. Once
`T ≥ 100 log (2 / δ) / pace s q`, one only has to ask which of the two explains the past better,
and errs with a chance of at most `δ` either way. So the number of rounds is in proportion to
`(q + 4 s (1 - s)) / (q ^ 2 (1 - 2 s) ^ 2)`. -/
theorem rounds_needed (hp : Proper p) (he : Proper e) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hq0 : 0 < q)
    (hq : ∀ t h, gap p e t h = q) (T : ℕ) :
    (3 * (pace s q * T) ≤ 1 → ∀ A : Finset (Fin T → O), 1 / 2 ≤
      ∑ h ∈ A, probability (both p e) T h + ∑ h ∈ Aᶜ, probability (sticky s p e) T h) ∧
    ∀ δ > 0, 100 * Real.log (2 / δ) ≤ pace s q * T →
      ∑ h ∈ Finset.univ.filter (fun h : Fin T → O =>
        probability (both p e) T h ≤ probability (sticky s p e) T h),
          probability (both p e) T h ≤ δ ∧
      ∑ h ∈ Finset.univ.filter (fun h : Fin T → O =>
        probability (sticky s p e) T h ≤ probability (both p e) T h),
          probability (sticky s p e) T h ≤ δ := by
  have hm := both_proper hp he
  have hr := sticky_proper hp he h0 h1
  constructor
  · intro hT A
    have hq1 : q ≤ 1 := hq 0 Fin.elim0 ▸ gap_le_one hp he 0 Fin.elim0
    refine le_trans ?_ (too_soon_to_tell hp he h0 h1 hq0 hq1 (fun t h => (hq t h).le) T A)
    have h2 : Real.exp (2 * pace s q * T) ≤ 2 := by
      have h3 := Real.le_log_one_add_of_nonneg (zero_le_one' ℝ)
      rw [one_add_one_eq_two] at h3
      rw [← Real.le_log_iff_exp_le two_pos]
      linarith
    have h3 : √(Real.exp (2 * pace s q * T) - 1) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith)
    linarith
  · intro δ hδ hT
    obtain ⟨h2, h3⟩ := one_can_tell hp he h0 h1 hq0 (fun t h => (hq t h).ge) hδ T
    refine ⟨le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
      fun h _ _ => (probability_pos hm T h).le) h2, le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
        fun h _ _ => (probability_pos hr T h).le) h3⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, T, le_rfl, ?_⟩
      have h4 := Real.log_nonneg ((one_le_div (probability_pos hm T h)).mpr
        (Finset.mem_filter.mp hh).2)
      change _ ≤ Real.log (probability _ T h / probability _ T h)
      linarith
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, T, le_rfl, ?_⟩
      have h4 := Real.log_nonneg ((one_le_div (probability_pos hr T h)).mpr
        (Finset.mem_filter.mp hh).2)
      change _ ≤ Real.log (probability _ T h / probability _ T h)
      linarith

end Rounds

/-! ## §4. What it is worth to see the condition -/

section Seeing

variable {O : Type*} [Fintype O] {p e : Chances O}

/-- What it is worth in the next round to know which idea is right, if this is decided by a fair
coin: the average of the relative entropies of the two ideas with respect to `both`. -/
noncomputable def sight (p e : Chances O) (t : ℕ) (h : Fin t → O) : ℝ :=
  (∑ o, p t h o * Real.log (p t h o / both p e t h o) +
    ∑ o, e t h o * Real.log (e t h o / both p e t h o)) / 2

/-- **Seeing the Condition Is Worth the Gap**, up to a factor between `1 / 2` and `log 2`. So it is
worth at most `log 2` per round. -/
theorem sight_mem (hp : Proper p) (he : Proper e) (t : ℕ) (h : Fin t → O) :
    gap p e t h / 2 ≤ sight p e t h ∧ sight p e t h ≤ gap p e t h * Real.log 2 := by
  have hm := both_proper hp he
  have h1 : sight p e t h = ∑ o, both p e t h o * tilt (sway p e t h o) := by
    rw [sight, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun o _ => ?_
    have h2 := (hm.pos t h o).ne'
    have h3 := idea_eq hp he true t h o
    have h4 := idea_eq hp he false t h o
    simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul, ← sub_eq_add_neg]
      at h3 h4
    rw [h3, h4, mul_div_cancel_left₀ _ h2, mul_div_cancel_left₀ _ h2, tilt]
    ring
  have h2 := fun o => (abs_sway_lt_one hp he t h o).le
  rw [h1, gap, Finset.sum_div, Finset.sum_mul]
  constructor
  · refine Finset.sum_le_sum fun o _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_tilt (h2 o)) (hm.pos t h o).le
  · refine Finset.sum_le_sum fun o _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (tilt_le (h2 o)) (hm.pos t h o).le

/-- **What One Gains by Seeing the Condition**: let a fair coin decide in each round which idea is
right. On average, somebody who sees the coin explains the past better than `both` by exactly the
sum of `sight`. Somebody who does not see it gains nothing, by `unseen_coin`. -/
theorem seeing_pays (hp : Proper p) (he : Proper e) (T : ℕ) :
    (1 / 2) ^ T * ∑ c, ∑ h, along p e T c h *
      Real.log (along p e T c h / probability (both p e) T h) =
        ∑ h, probability (both p e) T h * soFar (sight p e) T h := by
  have hm := both_proper hp he
  induction T with
  | zero => simp [along, probability, soFar]
  | succ T ih =>
    have h1 : ∀ c : Fin T → Bool, ∀ h : Fin T → O, ∑ x : Bool, ∑ o,
        along p e (T + 1) (Fin.snoc c x) (Fin.snoc h o) *
          Real.log (along p e (T + 1) (Fin.snoc c x) (Fin.snoc h o) /
            probability (both p e) (T + 1) (Fin.snoc h o)) =
        2 * (along p e T c h * Real.log (along p e T c h / probability (both p e) T h)) +
          2 * (along p e T c h * sight p e T h) := fun c h => by
      have hA := along_pos hp he T c h
      have hM := probability_pos hm T h
      have h2 : ∀ r : Chances O, Proper r → ∑ o, along p e T c h * r T h o * Real.log
          (along p e T c h * r T h o / (probability (both p e) T h * both p e T h o)) =
          along p e T c h * Real.log (along p e T c h / probability (both p e) T h) +
            along p e T c h * ∑ o, r T h o * Real.log (r T h o / both p e T h o) := fun r hr => by
        have h3 : ∀ o, along p e T c h * r T h o * Real.log
            (along p e T c h * r T h o / (probability (both p e) T h * both p e T h o)) =
            along p e T c h * Real.log (along p e T c h / probability (both p e) T h) * r T h o +
              along p e T c h * (r T h o * Real.log (r T h o / both p e T h o)) := fun o => by
          rw [mul_div_mul_comm, Real.log_mul (div_pos hA hM).ne'
            (div_pos (hr.pos T h o) (hm.pos T h o)).ne']
          ring
        simp only [h3]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr.sum_one, mul_one]
      simp only [Fintype.sum_bool, along_snoc, probability_snoc, ite_true, Bool.false_eq_true,
        ite_false]
      rw [h2 p hp, h2 e he, sight]
      ring
    have h2 : ∑ c, ∑ h, along p e (T + 1) c h *
        Real.log (along p e (T + 1) c h / probability (both p e) (T + 1) h) =
        2 * ∑ c, ∑ h, along p e T c h * Real.log (along p e T c h / probability (both p e) T h) +
          2 * ∑ h, (∑ c, along p e T c h) * sight p e T h := by
      rw [sum_snoc]
      simp only [sum_snoc (X := O)]
      have h3 : ∀ c : Fin T → Bool, ∑ x : Bool, ∑ h : Fin T → O, ∑ o,
          along p e (T + 1) (Fin.snoc c x) (Fin.snoc h o) *
            Real.log (along p e (T + 1) (Fin.snoc c x) (Fin.snoc h o) /
              probability (both p e) (T + 1) (Fin.snoc h o)) =
          2 * ∑ h, along p e T c h * Real.log (along p e T c h / probability (both p e) T h) +
            2 * ∑ h, along p e T c h * sight p e T h := fun c => by
        rw [Finset.sum_comm]
        simp only [h1]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [h3]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    rw [h2, sum_probability_succ]
    have h3 : ∀ h : Fin T → O, ∑ o, both p e T h o * soFar (sight p e) (T + 1) (Fin.snoc h o) =
        soFar (sight p e) T h + sight p e T h := fun h => by
      simp only [soFar_snoc]
      rw [← Finset.sum_mul, hm.sum_one, one_mul]
    simp only [h3, mul_add, Finset.sum_add_distrib]
    rw [← ih, pow_succ]
    simp only [← unseen_coin hp he T, mul_assoc, ← Finset.mul_sum]
    ring

end Seeing

end Rati.Market
