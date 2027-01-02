/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.RoundByRound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Outsiders That One Can Have

By `RoundByRound.lean` somebody shows that they know the world by making what happens 20 times as
likely as an *outsider* does, who knows only what such worlds are like. The best outsider is a blend
of worlds that one may not be able to compute, and that may expect strange things. What if one takes
an outsider that one can really have: a simple statistical rule, a list of such rules, a market, or
the average of many people?

**What the outsider has to be like.**

* **`outsider_iff`**: an outsider protects against luck up to a factor `c` if and only if they are
  never more than `c` times as surprised as somebody who knows what such worlds are like. So they
  need not be right. One only has to know how much worse they can be, and to ask for a lead that is
  larger by this factor.
* **`luck_le`**: it may also go wrong altogether in some cases, at the price of their chance.

**Whom one does not find.**

* **`honest_farBehind_le`**: nobody who knows the world is ever `l` times *behind* any outsider,
  except with a chance of `1 / l`. So one can give three answers: who is far ahead knows something,
  who is far behind does not know the world, and about all others one cannot say. The second verdict
  is rarely wrong, however well or badly the outsider was chosen.
* **`nine_points`**: how long it takes to be far ahead. Add up the squares of the distances between
  the truth and what the outsider says each day. At `9` a lead of 20 is nearly certain. So 36 days
  are enough if the outsider is off by 50 % each day, and 900 if they are off by 10 %.

**Lists of rules.** Let the outsider believe that one of some rules holds, and learn which.

* **`follower_never_ahead`**: whoever follows one of the rules is never ahead by more than the
  inverse of its weight, *whatever happens*. This needs no assumption about the world. So a larger
  lead shows for certain that somebody did something that is not on the list.
* **`ahead_of_each`**: to be ahead of the list is to be ahead of every rule on it.

**Crowds and markets.**

* **`share_ahead_le`**: let a crowd bet by their beliefs. At no time can more than one part in `l`
  of them be ahead of this market by the factor `l`. This also holds whatever happens.
* **`share_now`**: everybody's share in it is their share at the start times their lead. So nobody
  who began with a share `s` is ever ahead by more than `1 / s`. A market that listens to somebody
  hides what they know. One has to compare them with the others in it: that lead has no bound, and
  it is how much the odds between their shares have changed (`odds_now`).
* **`one_fool`**: the plain average of many people is a bad outsider. If one person in a hundred
  says every day that the sun will not rise, then after 299 days all others are 20 times ahead.
* **`best_of_many`**: if the best of `N` people is picked, one has to ask for a lead `N` times as
  large.

## What is not covered

Nothing says that somebody who is ahead will stay ahead. And what they know may be a rule that one
forgot to put on the list. Being ahead shows that somebody knows more than the outsider, and never
more than this.

## What was known

To compare two forecasters by the likelihood of what happened is the test of Al-Najjar and Weinstein
(*Comparative testing of experts*, 2008). Kavaler and Smorodinsky (*On comparison of experts*, 2019)
show that one should not always decide between them, and that the time to a decision has a bound if
the forecasts differ enough. That whoever knows the world is never far behind is Ville's inequality,
and the base of testing by betting (Shafer, Vovk). The bound for followers of a rule is that of
universal prediction. That a market of people who bet in proportion to their beliefs learns by
Bayes' rule is well known (Beygelzimer, Langford and Pennock, *Learning performance of prediction
markets with Kelly bettors*, 2012). We have not seen `outsider_iff` and `one_fool` stated.
-/

namespace Rati.Market

open scoped BigOperators
open Convexity Set

variable {O : Type*}

/-! ## §1. What the outsider has to be like -/

section Fit

theorem overall_eq_zero [Fintype O] {n : ℕ} {f : List O → ℝ} (h : ∀ h, h.length = n → f h = 0) :
    overall n f = 0 := by
  have h1 : overall n (fun _ : List O => (0 : ℝ)) = 0 := by
    simpa using overall_mul_left n (0 : ℝ) fun _ : List O => 0
  exact (overall_congr h).trans h1

/-- Whoever is ahead now was ahead at some time. -/
theorem ahead_of_lead {l : ℝ} {B Q : World O} : ∀ {h : List O}, 0 < chance Q h →
    l * chance B h ≤ chance Q h → Ahead l B (told Q h)
  | [], _, h2 => by simpa [told, Ahead, chance] using h2
  | _ :: _, h1, h2 => ahead_cons.mpr (.inr ⟨h1, h2⟩)

/-- Whoever never makes what happens more than `c` times as likely as the outsider is never ahead by
more than `c`. -/
theorem not_ahead_of_le {c l : ℝ} (hcl : c < l) {B Q : World O} {N : ℕ}
    (hQ : ∀ h, h.length ≤ N → chance Q h ≤ c * chance B h) :
    ∀ h : List O, h.length ≤ N → ¬ Ahead l B (told Q h) := by
  have hc : 1 ≤ c := by simpa [chance] using hQ [] (Nat.zero_le N)
  intro h hN
  induction h with
  | nil => exact not_le.mpr (hc.trans_lt hcl)
  | cons o h ih =>
    rw [ahead_cons, not_or]
    refine ⟨ih (by rw [List.length_cons] at hN; omega), fun h1 => ?_⟩
    have h2 := hQ _ hN
    have h3 := chance_nonneg B (o :: h)
    nlinarith [h1.1, h1.2]

variable [Fintype O]

open Classical in
/-- **Luck**: let the outsider `B` make everything that happens in the world `W` at least `1 / c`
times as likely as it is, except for a chance of at most `d`. Then whoever does not know this world
is ever ahead by the factor `l` with a chance of at most `c / l + d`. The world `W` may itself be a
blend, and then this is an average. -/
theorem overall_luck_le {l c d : ℝ} (hl : 0 < l) (hc : 0 ≤ c) (B W Q : World O) (n : ℕ)
    (hd : (overall n fun h => max (chance W h - c * chance B h) 0) ≤ d) :
    (overall n fun h => chance W h * if Ahead l B (told Q h) then 1 else 0) ≤ c / l + d := by
  have h1 := mul_le_mul_of_nonneg_left (overall_ahead_le hl B Q n) hc
  rw [← overall_mul_left] at h1
  refine le_trans (overall_mono fun h _ => ?_) ((overall_add n _ _).trans_le
    (add_le_add (h1.trans_eq (by ring)) hd))
  have h2 := le_max_left (chance W h - c * chance B h) 0
  have h3 := le_max_right (chance W h - c * chance B h) 0
  split_ifs <;> linarith

/-- **Luck**, for whoever draws by lot what to say and uses what has happened so far. -/
theorem luck_le {l c d : ℝ} (hl : 0 < l) (hc : 0 ≤ c) (B W : World O) (n : ℕ)
    (hd : (overall n fun h => max (chance W h - c * chance B h) 0) ≤ d)
    (say : Record O → StdSimplex ℝ (StdSimplex ℝ O)) :
    1 - (c / l + d) ≤ met W say (unproven l B) n [] := by
  classical
  obtain ⟨Q, hQ⟩ := exists_told W say (unproven l B) n
  refine le_trans ?_ hQ
  have h1 := overall_luck_le hl hc B W Q n hd
  have h2 : overall n (chance W) = overall n fun h => chance W h * unproven l B (told Q h) +
      chance W h * if Ahead l B (told Q h) then 1 else 0 := overall_congr fun h _ => by
    unfold unproven
    split_ifs <;> ring
  rw [overall_chance, overall_add] at h2
  linarith

/-- If the outsider is nearly right, then hardly anybody is ever ahead, not even those who know the
world. -/
theorem luck_of_nearly_right {l : ℝ} (hl : 0 < l) (B W : World O) (n : ℕ)
    (say : Record O → StdSimplex ℝ (StdSimplex ℝ O)) :
    1 - (1 / l + apart (run W n) (run B n)) ≤ met W say (unproven l B) n [] :=
  luck_le hl zero_le_one B W n (by simp only [one_mul]; exact (apart_run W B n).ge) say

omit [Fintype O] in
/-- **What an Outsider Has to Be Like**: an outsider `B` protects against luck up to the factor `c`,
for every lead `l` and whatever somebody says, if and only if `B` never makes what happens more than
`c` times less likely than it is. -/
theorem outsider_iff [Finite O] {c : ℝ} (hc : 0 ≤ c) (B W : World O) (n : ℕ) :
    (∀ l > 0, ∀ say, 1 - c / l ≤ met W say (unproven l B) n []) ↔
      ∀ h, h.length = n → chance W h ≤ c * chance B h := by
  classical
  have := Fintype.ofFinite O
  constructor
  · intro H h hn
    by_contra! h1
    have hB := chance_nonneg B h
    have hW : 0 < chance W h := (mul_nonneg hc hB).trans_lt h1
    -- Somebody is sure of just this, and is far ahead if it comes.
    obtain ⟨l, hl, hl1, hl2⟩ : ∃ l > 0, l * chance B h ≤ 1 ∧ c / l < chance W h := by
      rcases hB.eq_or_lt with h2 | h2
      · refine ⟨(c + 1) / chance W h, by positivity, by rw [← h2]; norm_num, ?_⟩
        rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      · exact ⟨1 / chance B h, by positivity, by rw [one_div, inv_mul_cancel₀ h2.ne'],
          by rwa [div_div_eq_mul_div, div_one]⟩
    have : Nonempty O := (W []).nonempty
    obtain ⟨f, hf⟩ := exists_trail h
    have hQ : chance (certain f) h = 1 := by rw [chance_certain, hf, ite_eq_left rfl]
    obtain ⟨say, hsay⟩ := exists_say (.single (certain f))
    have h3 := H l hl say
    rw [hsay, expected_single] at h3
    have h4 : chance W h * 1 ≤ overall n fun g => chance W g *
        if Ahead l B (told (certain f) g) then 1 else 0 := by
      rw [← sum_vector n fun g => chance W g * if Ahead l B (told (certain f) g) then 1 else 0]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun v : List.Vector O n =>
        chance W v.1 * if Ahead l B (told (certain f) v.1) then 1 else 0)
        (fun v _ => mul_nonneg (chance_nonneg _ _) (by split_ifs <;> norm_num))
        (Finset.mem_univ ⟨h, hn⟩))
      rw [ite_eq_left (ahead_of_lead (by rw [hQ]; exact one_pos) (by rw [hQ]; exact hl1))]
    have h5 : overall n (chance W) = (overall n fun g => chance W g *
        unproven l B (told (certain f) g)) + overall n fun g => chance W g *
          if Ahead l B (told (certain f) g) then 1 else 0 := by
      rw [← overall_add]
      refine overall_congr fun g _ => ?_
      unfold unproven
      split_ifs <;> ring
    rw [overall_chance] at h5
    linarith
  · intro H l hl say
    have h1 := luck_le (d := 0) hl hc B W n (le_of_eq ?_) say
    · rwa [add_zero] at h1
    · exact overall_eq_zero fun h hh => max_eq_right (sub_nonpos.mpr (H h hh))

open Classical in
/-- **The Best of Many**: if one looks at many people and picks whoever was ahead, luck counts as
often as there are people. -/
theorem best_of_many {ι : Type*} (s : Finset ι) (Q : ι → World O) {l c : ℝ} (hl : 0 < l)
    (hc : 0 ≤ c) {B W : World O} {n : ℕ}
    (hW : ∀ h, h.length = n → chance W h ≤ c * chance B h) :
    (overall n fun h => chance W h * if ∃ i ∈ s, Ahead l B (told (Q i) h) then 1 else 0) ≤
      s.card * (c / l) := by
  have h1 : ∀ i, (overall n fun h => chance W h * if Ahead l B (told (Q i) h) then 1 else 0) ≤
      c / l := fun i => by
    have h2 := overall_luck_le (d := 0) hl hc B W (Q i) n (le_of_eq ?_)
    · rwa [add_zero] at h2
    · exact overall_eq_zero fun h hh => max_eq_right (sub_nonpos.mpr (hW h hh))
  induction s using Finset.induction_on with
  | empty => exact (overall_eq_zero fun h _ => by simp).le.trans (by simp)
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine le_trans ?_ (add_le_add ih (h1 i))
    rw [← overall_add]
    refine overall_mono fun h _ => ?_
    have h3 := chance_nonneg W h
    by_cases h4 : Ahead l B (told (Q i) h) <;>
      by_cases h5 : ∃ j ∈ s, Ahead l B (told (Q j) h) <;> simp [h4, h5, h3]

end Fit

/-! ## §2. Three answers -/

section Answers

/-- At some time the outsider `B` had made what happened `l` times as likely as what was said. -/
def FarBehind (l : ℝ) (B : World O) : Record O → Prop
  | [] => l ≤ 1
  | x :: r => FarBehind l B r ∨
      (0 < chance B ((x :: r).map Prod.snd) ∧
        l * claimed (x :: r) ≤ chance B ((x :: r).map Prod.snd))

/-- To be behind the outsider is the same as that the outsider is ahead. -/
theorem farBehind_told {l : ℝ} {B Q : World O} : ∀ {h : List O},
    FarBehind l B (told Q h) ↔ Ahead l Q (told B h)
  | [] => Iff.rfl
  | o :: h => by
    have h1 : FarBehind l B (told Q (o :: h)) ↔ FarBehind l B (told Q h) ∨
      (0 < chance B ((told Q (o :: h)).map Prod.snd) ∧
        l * claimed (told Q (o :: h)) ≤ chance B ((told Q (o :: h)).map Prod.snd)) := Iff.rfl
    rw [h1, claimed_told, map_snd_told, farBehind_told, ahead_cons]

open Classical in
/-- The other test: one is accused if one was ever behind the outsider by the factor `l`. -/
noncomputable def disproven (l : ℝ) (B : World O) (r : Record O) : ℝ :=
  if FarBehind l B r then 1 else 0

variable [Finite O]

/-- **Nobody Who Knows Is Far Behind**: whoever knows the world is ever behind by the factor `l`
with a chance of at most `1 / l`. This holds in every world and for every outsider. -/
theorem honest_farBehind_le {l : ℝ} (hl : 0 < l) (B W : World O) (n : ℕ) :
    honest W (disproven l B) n [] ≤ 1 / l := by
  classical
  have := Fintype.ofFinite O
  rw [honest_eq]
  refine le_trans (overall_mono fun h _ => ?_) (overall_ahead_le hl W B n)
  unfold disproven
  simp only [farBehind_told]
  exact le_rfl

/-- **Three Answers**: who was ever ahead by the factor `l` knows something, who was ever behind by
this factor does not know the world, and about the others one cannot say. The second verdict is
wrong with a chance of at most `1 / l`, whatever the outsider is like. The first is wrong with a
chance of at most `c / l`, if the outsider is at most `c` times as surprised as they should be. So a
badly chosen outsider costs time, and no false accusations. -/
theorem three_answers {c l : ℝ} (hc : 0 ≤ c) (hl : 0 < l) (B W : World O) (n : ℕ) :
    honest W (disproven l B) n [] ≤ 1 / l ∧
      ((∀ h, h.length = n → chance W h ≤ c * chance B h) →
        ∀ say, 1 - c / l ≤ met W say (unproven l B) n []) :=
  ⟨honest_farBehind_le hl B W n, fun h => (outsider_iff hc B W n).mpr h l hl⟩

end Answers

/-! ## §3. How long it takes -/

section Duration

variable [Fintype O]

/-- The squares of the distances between what the outsider `B` said on each day and the true chances
in the world `W`, added up. -/
noncomputable def offBy (B W : World O) : List O → ℝ
  | [] => 0
  | _ :: h => offBy B W h + apart (B h) (W h) ^ 2

theorem overall_offBy_le (B W : World O) : ∀ n,
    (overall n fun h => √(chance B h) * √(chance W h) * Real.exp (offBy B W h / 2)) ≤ 1
  | 0 => by simp [overall, chance, offBy]
  | n + 1 => by
    refine le_trans (overall_mono (n := n) fun h _ => ?_) (overall_offBy_le B W n)
    have h1 : alike (B h) (W h) * Real.exp (apart (B h) (W h) ^ 2 / 2) ≤ 1 := by
      have h2 : alike (B h) (W h) ≤ Real.exp (-(apart (B h) (W h) ^ 2 / 2)) := by
        refine (alike_le _ _).trans (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩)
        rw [← Real.exp_nat_mul]
        refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
        push_cast
        ring
      calc _ ≤ Real.exp (-(apart (B h) (W h) ^ 2 / 2)) * Real.exp (apart (B h) (W h) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc ∑ o, √(chance B (o :: h)) * √(chance W (o :: h)) * Real.exp (offBy B W (o :: h) / 2) =
          √(chance B h) * √(chance W h) * Real.exp (offBy B W h / 2) *
            (alike (B h) (W h) * Real.exp (apart (B h) (W h) ^ 2 / 2)) := by
          rw [alike, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [chance, chance, offBy, add_div, Real.exp_add, Real.sqrt_mul (chance_nonneg _ _),
            Real.sqrt_mul (chance_nonneg _ _)]
          ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h1

open Classical in
/-- **How Long It Takes**: whoever knows the world was never ahead by the factor `l`, although what
the outsider was off by has added up to `s`, with a chance of at most `√l * exp (-s / 2)`. -/
theorem honest_late_le {l : ℝ} (hl : 0 < l) (B W : World O) (n : ℕ) (s : ℝ) :
    honest W (unproven l B) n [] ≤ √l * Real.exp (-s / 2) +
      overall n fun h => chance W h * if offBy B W h < s then 1 else 0 := by
  rw [honest_eq]
  have h0 := mul_le_mul_of_nonneg_left (overall_offBy_le B W n)
    (show 0 ≤ √l * Real.exp (-s / 2) by positivity)
  rw [← overall_mul_left, mul_one] at h0
  refine le_trans ?_ (add_le_add_left h0 _)
  rw [← overall_add]
  refine overall_mono fun h _ => ?_
  have hW := chance_nonneg W h
  have h3 : 0 ≤ √l * Real.exp (-s / 2) * (√(chance B h) * √(chance W h) *
    Real.exp (offBy B W h / 2)) := by positivity
  unfold unproven
  by_cases h1 : Ahead l B (told W h)
  · rw [ite_eq_left h1, mul_zero]
    exact add_nonneg h3 (mul_nonneg hW (by split_ifs <;> norm_num))
  · rw [ite_eq_right h1, mul_one]
    by_cases h2 : offBy B W h < s
    · rw [ite_eq_left h2, mul_one]
      linarith
    · rw [ite_eq_right h2, mul_zero, add_zero]
      have h4 : 1 ≤ Real.exp (-s / 2) * Real.exp (offBy B W h / 2) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [not_lt.mp h2])
      calc chance W h = √(chance W h) * √(chance W h) := (Real.mul_self_sqrt hW).symm
        _ ≤ √(l * chance B h) * √(chance W h) := mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (le_of_not_ahead hl h1)) (Real.sqrt_nonneg _)
        _ = √l * (√(chance B h) * √(chance W h)) * 1 := by rw [Real.sqrt_mul hl.le]; ring
        _ ≤ √l * (√(chance B h) * √(chance W h)) *
            (Real.exp (-s / 2) * Real.exp (offBy B W h / 2)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring

/-- **Nine Points**: if the squares of what the outsider is off by on each day add up to `9`, then
whoever knows the world was ahead by a factor of 20 at some time, with a chance above 95 %. -/
theorem nine_points (B W : World O) (n : ℕ) (h9 : ∀ h, h.length = n → 9 ≤ offBy B W h) :
    honest W (unproven 20 B) n [] < 5 / 100 := by
  classical
  refine (honest_late_le (by norm_num) B W n 9).trans_lt ?_
  have h1 : (overall n fun h => chance W h * if offBy B W h < 9 then 1 else 0) = 0 :=
    overall_eq_zero fun h hh => by rw [ite_eq_right (not_lt.mpr (h9 h hh)), mul_zero]
  rw [h1, add_zero, ← Real.sqrt_sq (Real.exp_pos (-9 / 2)).le, ← Real.sqrt_mul (by norm_num),
    Real.sqrt_lt' (by norm_num), ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (-9 / 2) = -((9 : ℕ) * 1) by norm_num, Real.exp_neg, Real.exp_nat_mul,
    ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  have h2 : (2.718 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 9
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num))
  norm_num

end Duration

/-! ## §4. Lists of rules -/

section Rules

variable {ι : Type*} {w : ι → World O} {m : StdSimplex ℝ ι}

theorem weight_mul_le_expected (m : StdSimplex ℝ ι) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (i : ι) :
    m.weights i * v i ≤ expected m v := by
  by_cases h1 : i ∈ m.weights.support
  · exact Finset.single_le_sum (f := fun i => m.weights i * v i)
      (fun i _ => mul_nonneg (m.weights_nonneg i) (hv i)) h1
  · rw [Finsupp.notMem_support_iff.mp h1, zero_mul]
    exact le_expected m hv

variable [Fintype O]

/-- Whoever believes in a list of rules is at most as surprised as each of them, up to its
weight. -/
theorem weight_mul_chance_le (w : ι → World O) (m : StdSimplex ℝ ι) (i : ι) (h : List O) :
    m.weights i * chance (w i) h ≤ chance (learner w m) h := by
  rw [chance_learner]
  exact weight_mul_le_expected m (fun i => chance_nonneg (w i) h) i

/-- **Whoever Follows a Rule on the List** is never ahead by more than the inverse of its weight,
whatever happens. So whoever is ahead by more does something that is not on the list. -/
theorem follower_never_ahead (i : ι) {l : ℝ} (hl : 1 < l * m.weights i) (h : List O) :
    ¬ Ahead l (learner w m) (told (w i) h) := by
  have hi : 0 < m.weights i := (m.weights_nonneg i).lt_of_ne fun h0 => by
    rw [← h0, mul_zero] at hl
    linarith
  refine not_ahead_of_le (c := 1 / m.weights i) ((div_lt_iff₀ hi).mpr hl) (N := h.length)
    (fun g _ => ?_) h le_rfl
  rw [one_div_mul_eq_div, le_div_iff₀ hi, mul_comm]
  exact weight_mul_chance_le w m i g

/-- And if one of the rules on the list is the truth, then nobody is ahead by luck, whatever they
say, up to its weight. -/
theorem list_protects (i : ι) (hi : 0 < m.weights i) {l : ℝ} (hl : 0 < l) (n : ℕ)
    (say : Record O → StdSimplex ℝ (StdSimplex ℝ O)) :
    1 - 1 / m.weights i / l ≤ met (w i) say (unproven l (learner w m)) n [] :=
  (outsider_iff (by positivity) _ _ n).mpr (fun h _ => by
    rw [one_div_mul_eq_div, le_div_iff₀ hi, mul_comm]
    exact weight_mul_chance_le w m i h) l hl say

/-- **One Test for All of Them**: whoever is ahead of the list is ahead of each rule on it, up to
its weight. -/
theorem ahead_of_each (i : ι) {l : ℝ} (hl : 0 < l) {Q : World O} : ∀ {h : List O},
    Ahead l (learner w m) (told Q h) → Ahead (l * m.weights i) (w i) (told Q h)
  | [], h1 => by
    have h2 : m.weights i ≤ 1 := by
      simp
    exact (mul_le_of_le_one_right hl.le h2).trans h1
  | o :: h, h1 => by
    rw [ahead_cons] at h1 ⊢
    refine h1.imp (ahead_of_each i hl) fun h2 => ⟨h2.1, le_trans ?_ h2.2⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (weight_mul_chance_le w m i _) hl.le

/-- **Whom a List Misses**: those whose world is like that of one of its rules. -/
theorem list_alike_le [Fintype ι] (w : ι → World O) (m : StdSimplex ℝ ι) (W : World O) (n : ℕ) :
    alike (run (learner w m) n) (run W n) ≤
      ∑ i, √(m.weights i) * alike (run (w i) n) (run W n) := by
  have h1 : ∀ (s : Finset ι) (a : ι → ℝ), (∀ i, 0 ≤ a i) → √(∑ i ∈ s, a i) ≤ ∑ i ∈ s, √(a i) :=
    fun s a ha => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        have h2 := ha i
        have h3 := Finset.sum_nonneg fun j (_ : j ∈ s) => ha j
        refine le_trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (add_le_add_right ih _)
        nlinarith [Real.sq_sqrt h2, Real.sq_sqrt h3, mul_nonneg (Real.sqrt_nonneg (a i))
          (Real.sqrt_nonneg (∑ j ∈ s, a j))]
  simp only [alike, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  change √(chance (learner w m) v.1) * √(chance W v.1) ≤ _
  rw [chance_learner, believed, expected_eq_sum]
  refine (mul_le_mul_of_nonneg_right (h1 _ _ fun i => mul_nonneg (m.weights_nonneg i)
    (chance_nonneg (w i) v.1)) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sqrt_mul (m.weights_nonneg i), mul_assoc]
  rfl

end Rules

/-! ## §5. Crowds and markets -/

section Crowd

variable {ι : Type*}

open Classical in
/-- **At Most One in Twenty**: at any time, the share of the crowd that is ahead by the factor `l`
of the crowd itself is at most `1 / l`, whatever happened. The crowd counts by the shares at the
start, and its opinion is that of a market where everybody bets by their beliefs. -/
theorem share_ahead_le [Fintype O] (w : ι → World O) (m : StdSimplex ℝ ι) {l : ℝ} (hl : 0 < l)
    {h : List O} (hh : 0 < chance (learner w m) h) :
    (expected m fun i => if l * chance (learner w m) h ≤ chance (w i) h then 1 else 0) ≤ 1 / l := by
  rw [le_div_iff₀ hl, ← mul_le_mul_iff_left₀ hh, one_mul, mul_assoc, mul_comm]
  rw [← expected_mul]
  refine (expected_mono m fun i => ?_).trans_eq (chance_learner w m h).symm
  have h1 := chance_nonneg (w i) h
  split_ifs with h2
  · rwa [mul_one]
  · rwa [mul_zero]

/-- **The Share Is the Lead**: in such a market everybody's share is what it was at the start, times
how far they are ahead of the market. -/
theorem share_now [Fintype O] (w : ι → World O) (m : StdSimplex ℝ ι) (i : ι) (h : List O) :
    chance (learner w m) h * (updated w m h).weights i = m.weights i * chance (w i) h := by
  classical
  have h1 : ∀ (π : StdSimplex ℝ ι) (v : ι → ℝ),
      (expected π fun j => v j * if j = i then 1 else 0) = π.weights i * v i := fun π v => by
    unfold expected
    rw [Finsupp.sum, Finset.sum_eq_single i]
    · simp
    · exact fun j _ hj => by simp [hj]
    · exact fun h2 => by rw [Finsupp.notMem_support_iff.mp h2, zero_mul]
  have h2 := expected_updated w m h fun j => if j = i then 1 else 0
  have h3 := h1 (updated w m h) fun _ => 1
  simp only [one_mul, mul_one] at h3
  rw [h3, h1 m fun j => chance (w j) h] at h2
  rw [chance_learner]
  exact h2

/-- **The Odds Are the Lead**: for any two in such a market the ratio of their shares is what it was
at the start, times how far the one is ahead of the other. -/
theorem odds_now [Fintype O] (w : ι → World O) (m : StdSimplex ℝ ι) (i j : ι) {h : List O}
    (hh : 0 < chance (learner w m) h) :
    (updated w m h).weights i * (m.weights j * chance (w j) h) =
      (updated w m h).weights j * (m.weights i * chance (w i) h) := by
  refine mul_left_cancel₀ hh.ne' ?_
  linear_combination (m.weights j * chance (w j) h) * share_now w m i h -
    (m.weights i * chance (w i) h) * share_now w m j h

/-- The plain average of a crowd: on every day everybody counts as much as at the start. -/
noncomputable def plainAverage [Fintype O] (w : ι → World O) (m : StdSimplex ℝ ι) : World O :=
  fun h => blend (fun i => w i h) m

/-- **One Fool Makes Everybody Else an Expert**: on every day all say that `a` will come for
certain, except for a share `s` of the crowd, who say the opposite. And `a` always comes. Then
after `n` days all others are ahead by the factor `1 / (1 - s) ^ n` of the plain average, and so as
far as one likes. But if those who were right count for more, they are ahead by no more than
`1 / (1 - s)`. -/
theorem one_fool [Fintype O] {a b : O} (hab : a ≠ b) (m : StdSimplex ℝ Bool) :
    let w : Bool → World O := fun fool _ => .single (if fool then b else a)
    (∀ n, chance (w false) (List.replicate n a) = 1) ∧
      (∀ n, chance (plainAverage w m) (List.replicate n a) = (1 - m.weights true) ^ n) ∧
        ∀ n, chance (learner w m) (List.replicate (n + 1) a) = 1 - m.weights true := by
  classical
  intro w
  have h1 : ∀ n, chance (w false) (List.replicate n a) = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, chance, ih, one_mul]
      simp [w]
  have h2 : ∀ n, chance (w true) (List.replicate (n + 1) a) = 0 := fun n => by
    rw [List.replicate_succ, chance]
    simp [w, hab.symm]
  refine ⟨h1, fun n => ?_, fun n => ?_⟩
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, chance, ih, pow_succ, plainAverage, blend_apply, expected_bool]
      simp [w, hab.symm]
  · rw [chance_learner, believed, expected_bool, h1, h2, mul_zero, zero_add, mul_one]

/-- For example, let one in a hundred be such a fool. After 299 days the other ninety-nine are ahead
of the plain average by a factor of 20. -/
theorem fool_for_a_year [Fintype O] {a b : O} (hab : a ≠ b) (m : StdSimplex ℝ Bool)
    (hm : m.weights true = 1 / 100) :
    let w : Bool → World O := fun fool _ => .single (if fool then b else a)
    Ahead 20 (plainAverage w m) (told (w false) (List.replicate 299 a)) := by
  intro w
  obtain ⟨h1, h2, -⟩ := one_fool hab m
  refine ahead_of_lead ?_ ?_
  · rw [h1 299]
    exact one_pos
  · rw [h1 299, h2 299, hm]
    have h3 : (99 / 100 : ℝ) ^ 23 ≤ 7937 / 10000 := by norm_num
    calc (20 : ℝ) * (1 - 1 / 100) ^ 299 = 20 * ((99 / 100) ^ 23) ^ 13 := by
          rw [← pow_mul]
          congr 2
          norm_num
      _ ≤ 20 * (7937 / 10000) ^ 13 := by gcongr
      _ ≤ 1 := by norm_num

end Crowd

end Rati.Market
