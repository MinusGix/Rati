/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.EveryArea
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Changing One's Mind by Thinking

Beliefs change when something is observed, and Bayes' rule says how. They also change when nothing
is observed, because somebody has thought about the question. Bayes' rule does not cover this. What
can be asked of such changes?

Here a market keeps a price on a question for many days, and the question is answered on some day
or never. Traders buy today and sell tomorrow, so a bet pays tomorrow's price if the question is
still open, and the answer otherwise. A price at which the traders together cannot win, whatever
the payoff, is also safe when the payoff is the market's own next price.

* **`pricer_earnings_le`**: such prices exist for any plans that vary continuously with the price.
  A plan that is watched earns little from changes of mind and from answers.
* **`movement_le`**: if one of the traders leans against the price, buying when it is low and
  selling when it is high, then all squared changes of the price add up to at most a constant plus
  half the number of questions. The number of days does not appear.
* **`exists_steady_pricer`**: so what any plan on a list can earn depends on the number of questions
  only. Thinking about them for longer gives it nothing more.
* **`swings_le`**: while a question is open, its price goes back and forth between two given levels
  only a bounded number of times, if a trader who buys low and sells high is watched.

These are the conditions that remain when beliefs may change without observations: changes cannot be
foreseen, and they come to an end. In "Radical Probabilism" Abram Demski calls them conservation of
expected evidence and convergence, and keeps them in place of Bayes' rule.

## What is not covered

Only one question is open at a time. For several at once a clearing price has to be found for all of
them together. `LogicalInduction` does this for its own traders.
-/

namespace Rati.Market

open scoped BigOperators
open Set

/-! ## §1. Prices from day to day -/

section Setting

/-- What is known at the start of day `t`: the prices of all earlier days, and whether the question
was answered at the end of the day, and how. After an answer the next question is opened. -/
abbrev Diary (t : ℕ) := Fin t → ℝ × Option ℝ

/-- A pricer sets the price for the question that is open, given the diary. -/
abbrev Pricer := (t : ℕ) → Diary t → ℝ

/-- A plan says how many units to hold until the next day, given the diary and today's price. It may
also use the results of any thinking done until then. Negative numbers are units owed. -/
abbrev Plan := (t : ℕ) → Diary t → ℝ → ℝ

/-- Holdings of at most one unit that vary continuously with the price. -/
structure Plan.Smooth (π : Plan) : Prop where
  abs_le : ∀ t h, ∀ p ∈ Icc (0 : ℝ) 1, |π t h p| ≤ 1
  continuous : ∀ t h, ContinuousOn (π t h) (Icc 0 1)

/-- The diary at the start of day `t`. If `news t` is `some b`, the question that is open on day `t`
is answered at the end of the day, and a unit pays `b`. -/
def diary (f : Pricer) (news : ℕ → Option ℝ) : (t : ℕ) → Diary t
  | 0 => Fin.elim0
  | t + 1 => Fin.snoc (diary f news t) (f t (diary f news t), news t)

/-- The price on day `t`. -/
def price (f : Pricer) (news : ℕ → Option ℝ) (t : ℕ) : ℝ := f t (diary f news t)

/-- What a unit bought on day `t` is worth on the next day: the answer, or the next price. -/
def worth (f : Pricer) (news : ℕ → Option ℝ) (t : ℕ) : ℝ := (news t).getD (price f news (t + 1))

/-- What the plan holds from day `t` to the next day. -/
def holds (π : Plan) (f : Pricer) (news : ℕ → Option ℝ) (t : ℕ) : ℝ :=
  π t (diary f news t) (price f news t)

/-- What the plan has earned before day `n`. -/
def earnings (π : Plan) (f : Pricer) (news : ℕ → Option ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, holds π f news t * (worth f news t - price f news t)

/-- The sum of all squared changes before day `n`. -/
def movement (f : Pricer) (news : ℕ → Option ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, (worth f news t - price f news t) ^ 2

/-- Questions answered before day `n`. -/
def answered (news : ℕ → Option ℝ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun t => (news t).isSome).card

/-- Answers lie between `0` and `1`. -/
def Proper01 (news : ℕ → Option ℝ) : Prop := ∀ t, ∀ b ∈ news t, b ∈ Icc (0 : ℝ) 1

variable {f : Pricer} {news : ℕ → Option ℝ}

theorem worth_mem (hf : ∀ t h, f t h ∈ Icc (0 : ℝ) 1) (hnews : Proper01 news) (t : ℕ) :
    worth f news t ∈ Icc (0 : ℝ) 1 := by
  rw [worth]
  cases h : news t with
  | none => exact hf _ _
  | some b => exact hnews t b h

theorem abs_change_le (hf : ∀ t h, f t h ∈ Icc (0 : ℝ) 1) (hnews : Proper01 news) (t : ℕ) :
    |worth f news t - price f news t| ≤ 1 := by
  have h1 := worth_mem hf hnews t
  have h2 : price f news t ∈ Icc (0 : ℝ) 1 := hf _ _
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem answered_succ (news : ℕ → Option ℝ) (n : ℕ) :
    answered news (n + 1) = answered news n + if (news n).isSome then 1 else 0 := by
  rw [answered, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp), answered]
  · rw [answered, add_zero]

end Setting

/-! ## §2. Prices that cannot be exploited from one day to the next -/

section Existence

variable {I : Type*}

/-- Wealth of the traders at the start of day `t`, if today's price is `p`. What they hold from
yesterday is worth `p` if the question is still open. -/
def purse (share η : I → ℝ) (π : I → Plan) : (t : ℕ) → Diary t → ℝ → I → ℝ
  | 0, _, _ => share
  | t + 1, h, p => fun i =>
    let y := h (Fin.last t)
    purse share η π t (Fin.init h) y.1 i *
      (1 + η i * (π i t (Fin.init h) y.1 * (y.2.getD p - y.1)))

/-- The pricer that never lets the traders win together. On day `t` it watches `members t`. -/
noncomputable def steady (members : ℕ → Finset I) (share η : I → ℝ) (π : I → Plan) : Pricer :=
  fun t h => clearingPrice fun p =>
    ∑ i ∈ members t, purse share η π t h p i * (η i * π i t h p)

theorem purse_continuous (share η : I → ℝ) (π : I → Plan) (t : ℕ) (h : Diary t) (i : I) :
    Continuous fun p => purse share η π t h p i := by
  cases t with
  | zero => exact continuous_const
  | succ t =>
    simp only [purse]
    rcases (h (Fin.last t)).2 with _ | b
    · simp only [Option.getD_none]
      fun_prop
    · exact continuous_const

/-- **Changes of Mind Cannot Be Exploited**: for traders with smooth plans, positive shares that add
up to at most `1` at any time, and stakes `η i ≤ 1 / 2`, the pricer `steady` sets prices such that,
whenever and however the questions are answered, trader `i` earns at most `log (1 / share i) / η i`
plus `η i` times its squared earnings. Traders may join over time, and hold nothing before. -/
theorem pricer_earnings_le {members : ℕ → Finset I} (hmono : Monotone members) {share η : I → ℝ}
    {π : I → Plan} (hs : ∀ i, 0 < share i) (hs1 : ∀ t, ∑ i ∈ members t, share i ≤ 1)
    (hη : ∀ i, 0 < η i ∧ η i ≤ 1 / 2) (hπ : ∀ i, (π i).Smooth)
    (hsilent : ∀ t, ∀ i ∉ members t, ∀ h p, π i t h p = 0) :
    (∀ t h, steady members share η π t h ∈ Icc (0 : ℝ) 1) ∧
    ∀ news, Proper01 news → ∀ i m, i ∈ members m → ∀ n,
      earnings (π i) (steady members share η π) news n ≤ Real.log (1 / share i) / η i +
        η i * movement (steady members share η π) news n := by
  have hprice := fun t h => clearingPrice_spec
    (S := fun p => ∑ i ∈ members t, purse share η π t h p i * (η i * π i t h p))
    (continuousOn_finsetSum _ fun i _ => (purse_continuous share η π t h i).continuousOn.mul
      (((hπ i).continuous t h).const_mul _))
  have hf : ∀ t h, steady members share η π t h ∈ Icc (0 : ℝ) 1 := fun t h => (hprice t h).1
  refine ⟨hf, fun news hnews i m hi n => ?_⟩
  set f := steady members share η π with hfdef
  let x : ℕ → I → ℝ := fun t i => holds (π i) f news t * (worth f news t - price f news t)
  have hw : ∀ t, purse share η π t (diary f news t) (price f news t) = capital share η x t :=
    fun t => by
      induction t with
      | zero => funext i; simp [purse, capital]
      | succ t ih =>
        funext i
        rw [purse, capital, Finset.prod_range_succ, ← mul_assoc]
        simp only [diary, Fin.init_snoc, Fin.snoc_last]
        rw [show f t (diary f news t) = price f news t from rfl, ih]
        rfl
  have hholds : ∀ t i, |holds (π i) f news t| ≤ 1 := fun t i =>
    (hπ i).abs_le t (diary f news t) _ (hf t _)
  have hgain := gain_le hmono hs hs1 hη (x := x) (fun t i => by
      simp only [x]
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_change_le hf hnews t)).trans (hholds t i))
    (fun t i hi => by simp only [x, holds, hsilent t i hi, zero_mul])
    (fun t => by
      refine le_trans (le_of_eq ?_)
        ((hprice t (diary f news t)).2 (worth f news t) (worth_mem hf hnews t))
      change _ = (∑ i ∈ members t, purse share η π t (diary f news t) (price f news t) i *
        (η i * π i t (diary f news t) (price f news t))) * (worth f news t - price f news t)
      rw [hw t, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [x, holds]
      ring) hi n
  refine hgain.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (hη i).1.le) _)
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [x]
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (hholds t i))

end Existence

/-! ## §3. Minds can only be changed so often -/

section Movement

variable {f : Pricer} {news : ℕ → Option ℝ}

/-- The plan that leans against the price: it buys below `1 / 2` and sells above, the more the
further away the price is. -/
def lean : Plan := fun _ _ p => 1 - 2 * p

theorem lean_smooth : lean.Smooth where
  abs_le _ _ p hp := by
    unfold lean
    exact abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
  continuous _ _ := by unfold lean; fun_prop

/-- What leaning against the price earns is the movement of the price, up to `1 / 4` for each
question. This holds for all prices, whoever sets them. -/
theorem movement_le_lean (hf : ∀ t h, f t h ∈ Icc (0 : ℝ) 1) (hnews : Proper01 news) (n : ℕ) :
    movement f news n ≤ earnings lean f news n + (answered news n + 1) / 4 := by
  -- The uncertainty `p * (1 - p)` that is left pays for the movement.
  suffices h : movement f news n + price f news n * (1 - price f news n) ≤
      earnings lean f news n + (answered news n + 1) / 4 by
    have hp : price f news n ∈ Icc (0 : ℝ) 1 := hf _ _
    nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
  have hquarter : ∀ p : ℝ, p * (1 - p) ≤ 1 / 4 := fun p => by nlinarith [sq_nonneg (p - 1 / 2)]
  induction n with
  | zero =>
    simp only [movement, earnings, answered, Finset.range_zero, Finset.sum_empty,
      Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    linarith [hquarter (price f news 0)]
  | succ n ih =>
    rw [movement, earnings, Finset.sum_range_succ, Finset.sum_range_succ, answered_succ]
    rw [movement, earnings] at ih
    have h1 := hquarter (price f news (n + 1))
    have h2 := worth_mem hf hnews n
    have h3 : holds lean f news n = 1 - 2 * price f news n := rfl
    rw [h3]
    cases h : news n with
    | none =>
      have h4 : worth f news n = price f news (n + 1) := by rw [worth, h, Option.getD_none]
      rw [h4]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, add_zero]
      nlinarith
    | some b =>
      simp only [Option.isSome_some, ite_true]
      push_cast
      nlinarith [mul_nonneg h2.1 (sub_nonneg.mpr h2.2)]

/-- **Minds Can Only Be Changed So Often**: if leaning against the price earns at most
`L + movement / 2`, then all squared changes of the price add up to at most `2 * L` plus `1 / 2` for
each question. The number of days does not appear. -/
theorem movement_le (hf : ∀ t h, f t h ∈ Icc (0 : ℝ) 1) (hnews : Proper01 news) {n : ℕ} {L : ℝ}
    (hL : earnings lean f news n ≤ L + 1 / 2 * movement f news n) :
    movement f news n ≤ 2 * L + (answered news n + 1) / 2 := by
  linarith [movement_le_lean hf hnews n]

end Movement

/-! ## §4. Buying low and selling high -/

section Swings

variable {f : Pricer} {news : ℕ → Option ℝ}

/-- `1` up to `a`, `0` from `b` on, and a straight line between. -/
noncomputable def ramp (a b p : ℝ) : ℝ := max 0 (min 1 ((b - p) / (b - a)))

theorem ramp_mem (a b p : ℝ) : ramp a b p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_continuous (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  fun_prop

theorem ramp_eq_one {a b p : ℝ} (hab : a < b) (hp : p ≤ a) : ramp a b p = 1 := by
  have h : 1 ≤ (b - p) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

theorem ramp_eq_zero {a b p : ℝ} (hab : a < b) (hp : b ≤ p) : ramp a b p = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le))

/-- **Buy Low and Sell High**: hold one unit once the price has been at most `a`, and nothing once
it has been at least `b`. Close to these levels the plan buys and sells gradually, so that it is
smooth. -/
noncomputable def swing (a b : ℝ) : Plan
  | 0, _, p => ramp a (a + (b - a) / 4) p
  | t + 1, h, p => max (ramp a (a + (b - a) / 4) p)
      (min (swing a b t (Fin.init h) (h (Fin.last t)).1) (ramp (b - (b - a) / 4) b p))

theorem swing_mem (a b : ℝ) (t : ℕ) (h : Diary t) (p : ℝ) : swing a b t h p ∈ Icc (0 : ℝ) 1 := by
  cases t with
  | zero => exact ramp_mem _ _ _
  | succ t =>
    rw [swing]
    exact ⟨le_max_of_le_left (ramp_mem _ _ _).1,
      max_le (ramp_mem _ _ _).2 ((min_le_right _ _).trans (ramp_mem _ _ _).2)⟩

theorem swing_smooth (a b : ℝ) : (swing a b).Smooth where
  abs_le t h p _ := by
    have h1 := swing_mem a b t h p
    exact abs_le.mpr ⟨by linarith [h1.1], h1.2⟩
  continuous t h := by
    cases t with
    | zero => exact (ramp_continuous _ _).continuousOn
    | succ t =>
      exact ((ramp_continuous _ _).max
        (continuous_const.min (ramp_continuous _ _))).continuousOn

/-- What `swing` has gained by what it has sold, when every unit it holds is counted as bought at
the highest price at which it buys. -/
private noncomputable def booked (a b : ℝ) (f : Pricer) (news : ℕ → Option ℝ) (t : ℕ) : ℝ :=
  earnings (swing a b) f news t +
    holds (swing a b) f news t * (a + (b - a) / 4 - price f news t)

private theorem holds_succ (a b : ℝ) (t : ℕ) : holds (swing a b) f news (t + 1) =
    max (ramp a (a + (b - a) / 4) (price f news (t + 1)))
      (min (holds (swing a b) f news t) (ramp (b - (b - a) / 4) b (price f news (t + 1)))) := by
  rw [holds, swing]
  simp only [diary, Fin.init_snoc, Fin.snoc_last]
  rfl

/-- On a day on which the question stays open, neither what has been booked nor the same plus
`(b - a) / 2` for each unit held goes down. -/
private theorem booked_step {a b : ℝ} (hab : a < b) {t : ℕ} (hopen : news t = none) :
    booked a b f news t ≤ booked a b f news (t + 1) ∧
      booked a b f news t + (b - a) / 2 * holds (swing a b) f news t ≤
        booked a b f news (t + 1) + (b - a) / 2 * holds (swing a b) f news (t + 1) := by
  set p := price f news (t + 1) with hp
  set u := holds (swing a b) f news t with hu
  set v := holds (swing a b) f news (t + 1) with hv
  have hworth : worth f news t = p := by rw [worth, hopen, Option.getD_none]
  have hdiff : booked a b f news (t + 1) = booked a b f news t +
      (v - u) * (a + (b - a) / 4 - p) := by
    rw [booked, booked, earnings, earnings, Finset.sum_range_succ, hworth, ← hp, ← hu, ← hv]
    ring
  have hv1 := holds_succ (f := f) (news := news) a b t
  rw [← hv, ← hu, ← hp] at hv1
  have hgap : 0 < (b - a) / 4 := by linarith
  have hu1 : u ∈ Icc (0 : ℝ) 1 := swing_mem a b _ _ _
  rcases lt_trichotomy u v with h | h | h
  · -- It has bought, so the price is low.
    have h1 : p < a + (b - a) / 4 := by
      by_contra hle
      rw [ramp_eq_zero (by linarith) (not_lt.mp hle), max_eq_right (le_min hu1.1
        (ramp_mem _ _ _).1)] at hv1
      exact absurd (hv1 ▸ min_le_left _ _ : v ≤ u) (not_le.mpr h)
    have h2 := mul_pos (sub_pos.mpr h) (sub_pos.mpr h1)
    have h3 := mul_pos (sub_pos.mpr h) hgap
    exact ⟨by linarith, by linarith⟩
  · rw [hdiff, h]
    constructor <;> linarith
  · -- It has sold, so the price is high.
    have h1 : b - (b - a) / 4 < p := by
      by_contra hle
      rw [ramp_eq_one (by linarith) (not_lt.mp hle), min_eq_left hu1.2] at hv1
      exact absurd (hv1 ▸ le_max_right _ _ : u ≤ v) (not_le.mpr h)
    have h2 := mul_pos (sub_pos.mpr h) (sub_pos.mpr h1)
    have h3 := mul_pos (sub_pos.mpr h) hgap
    exact ⟨by linarith, by linarith⟩

private theorem booked_mono {a b : ℝ} (hab : a < b) {s t : ℕ} (hst : s ≤ t)
    (hopen : ∀ r, s ≤ r → r < t → news r = none) :
    booked a b f news s ≤ booked a b f news t ∧
      booked a b f news s + (b - a) / 2 * holds (swing a b) f news s ≤
        booked a b f news t + (b - a) / 2 * holds (swing a b) f news t := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ t hst ih =>
    have h1 := ih fun r hr hrt => hopen r hr (by omega)
    have h2 := booked_step (f := f) hab (hopen t hst t.lt_succ_self)
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- One swing from a low to a high price books half the distance. -/
private theorem booked_swing {a b : ℝ} (hab : a < b) {s t : ℕ} (hst : s ≤ t)
    (hopen : ∀ r, s ≤ r → r < t → news r = none) (hlow : price f news s ≤ a)
    (hhigh : b ≤ price f news t) :
    booked a b f news s + (b - a) / 2 ≤ booked a b f news t := by
  have h1 : holds (swing a b) f news s = 1 := by
    have hramp : ramp a (a + (b - a) / 4) (price f news s) = 1 := ramp_eq_one (by linarith) hlow
    cases s with
    | zero => exact hramp
    | succ s =>
      rw [holds_succ, hramp]
      exact max_eq_left ((min_le_right _ _).trans (ramp_mem _ _ _).2)
  have h2 : holds (swing a b) f news t = 0 := by
    cases t with
    | zero => exact ramp_eq_zero (by linarith) (by linarith)
    | succ t =>
      rw [holds_succ, ramp_eq_zero (by linarith) (by linarith),
        ramp_eq_zero (by linarith) hhigh]
      exact max_eq_left (min_le_right _ _)
  have h3 := (booked_mono (f := f) hab hst hopen).2
  rw [h1, h2] at h3
  linarith

private theorem booked_le {a b : ℝ} (hf : ∀ t h, f t h ∈ Icc (0 : ℝ) 1) (hab : a < b)
    (hb : b ≤ 1) (t : ℕ) : booked a b f news t ≤ earnings (swing a b) f news t + 1 := by
  have h1 : holds (swing a b) f news t ∈ Icc (0 : ℝ) 1 := swing_mem a b _ _ _
  have h2 : price f news t ∈ Icc (0 : ℝ) 1 := hf _ _
  rw [booked]
  nlinarith [mul_nonneg h1.1 h2.1, h1.2,
    mul_nonneg h1.1 (by linarith : 0 ≤ 1 - (a + (b - a) / 4))]

/-- **A Bounded Number of Swings**: suppose the first question is open for `n` days and its price
goes `k` times from at most `a` to at least `b`: it is low on day `u j` and high on day `v j`. Then
buying low and selling high earns at least `k * (b - a) / 2 - 1`. So if the plan `swing a b` is
watched, `k` is bounded, however long the question stays open. -/
theorem swings_le {a b : ℝ} (hf : ∀ t h, f t h ∈ Icc (0 : ℝ) 1) (hab : a < b)
    (hb : b ≤ 1) {n : ℕ} (hopen : ∀ t < n, news t = none) {k : ℕ} {u v : ℕ → ℕ}
    (hle : ∀ j < k, u j ≤ v j ∧ v j ≤ n) (hnext : ∀ j, j + 1 < k → v j ≤ u (j + 1))
    (hlow : ∀ j < k, price f news (u j) ≤ a) (hhigh : ∀ j < k, b ≤ price f news (v j)) :
    k * ((b - a) / 2) ≤ earnings (swing a b) f news n + 1 := by
  have hstart : 0 ≤ booked a b f news 0 := by
    rw [booked, earnings, Finset.range_zero, Finset.sum_empty, zero_add]
    rcases lt_or_ge (price f news 0) (a + (b - a) / 4) with h | h
    · exact mul_nonneg (swing_mem a b _ _ _).1 (by linarith)
    · have h1 : holds (swing a b) f news 0 = 0 := ramp_eq_zero (by linarith) h
      rw [h1, zero_mul]
  have key : ∀ j < k, (j + 1 : ℝ) * ((b - a) / 2) ≤ booked a b f news (v j) := fun j => by
    induction j with
    | zero =>
      intro hj
      have h1 := booked_swing (f := f) hab (hle 0 hj).1
        (fun r _ hr => hopen r (hr.trans_le (hle 0 hj).2)) (hlow 0 hj) (hhigh 0 hj)
      have h2 := (booked_mono (f := f) hab (Nat.zero_le (u 0))
        fun r _ hr => hopen r (hr.trans_le ((hle 0 hj).1.trans (hle 0 hj).2))).1
      rw [Nat.cast_zero, zero_add, one_mul]
      linarith
    | succ j ih =>
      intro hj
      have h0 := ih (by omega)
      have h1 := booked_swing (f := f) hab (hle _ hj).1
        (fun r _ hr => hopen r (hr.trans_le (hle _ hj).2)) (hlow _ hj) (hhigh _ hj)
      have h2 := (booked_mono (f := f) hab (hnext j hj)
        fun r _ hr => hopen r (hr.trans_le ((hle _ hj).1.trans (hle _ hj).2))).1
      push_cast
      linarith
  refine le_trans ?_ (booked_le hf hab hb n)
  cases k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact hstart.trans (booked_mono (f := f) hab (Nat.zero_le n) fun r _ hr => hopen r hr).1
  | succ k =>
    have h1 := key k k.lt_succ_self
    have h2 := (booked_mono (f := f) hab (hle k k.lt_succ_self).2 fun r _ hr => hopen r hr).1
    push_cast
    linarith

/-- **Thinking Comes to an End**: suppose a question stays open for ever, and buying low and selling
high earns a bounded amount for all rational levels. Then its price converges. -/
theorem price_converges (hf : ∀ t h, f t h ∈ Icc (0 : ℝ) 1) {N : ℕ}
    (hopen : ∀ t ≥ N, news t = none)
    (hbound : ∀ a b : ℚ, 0 ≤ a → a < b → b ≤ 1 → ∃ C, ∀ n, earnings (swing a b) f news n ≤ C) :
    ∃ c, Filter.Tendsto (price f news) Filter.atTop (nhds c) := by
  have hunit : ∀ t, price f news t ∈ Icc (0 : ℝ) 1 := fun t => hf _ _
  refine tendsto_of_no_upcrossings (s := Set.range ((↑) : ℚ → ℝ)) Rat.denseRange_cast ?_
    ⟨1, Filter.eventually_map.mpr (.of_forall fun t => (hunit t).2)⟩
    ⟨0, Filter.eventually_map.mpr (.of_forall fun t => (hunit t).1)⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨hlow, hhigh⟩
  obtain ⟨s, hs⟩ := hlow.exists
  obtain ⟨t, ht⟩ := hhigh.exists
  have ha0 : (0 : ℝ) ≤ a := ((hunit s).1.trans_lt hs).le
  have hb1 : (b : ℝ) ≤ 1 := (ht.trans_le (hunit t).2).le
  obtain ⟨C, hC⟩ := hbound a b (by exact_mod_cast ha0) (by exact_mod_cast hab)
    (by exact_mod_cast hb1)
  have key : ∀ k : ℕ, ∃ n ≥ N,
      booked a b f news N + k * (((b : ℝ) - a) / 2) ≤ booked a b f news n := fun k => by
    induction k with
    | zero => exact ⟨N, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨n, hn, h0⟩ := ih
      obtain ⟨u, hu, h1⟩ := (Filter.frequently_atTop.mp hlow) n
      obtain ⟨v, hv, h2⟩ := (Filter.frequently_atTop.mp hhigh) u
      have h3 := (booked_mono (f := f) hab hu fun r hr _ => hopen r (hn.trans hr)).1
      have h4 := booked_swing (f := f) hab hv (fun r hr _ => hopen r ((hn.trans hu).trans hr))
        h1.le h2.le
      refine ⟨v, (hn.trans hu).trans hv, ?_⟩
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((C + 1 - booked a b f news N) / (((b : ℝ) - a) / 2))
  obtain ⟨n, _, hn⟩ := key k
  have h1 := booked_le (news := news) hf hab hb1 n
  rw [div_lt_iff₀ (by linarith)] at hk
  linarith [hC n]

end Swings

/-! ## §5. Safe from every plan on a list -/

section List

/-- The plan that does the same from day `k` on, and holds nothing before. -/
def Plan.since (k : ℕ) (π : Plan) : Plan := fun t h p => if k ≤ t then π t h p else 0

theorem Plan.Smooth.since {π : Plan} (hπ : π.Smooth) (k : ℕ) : (π.since k).Smooth where
  abs_le t h p hp := by
    rw [Plan.since]
    split_ifs
    · exact hπ.abs_le t h p hp
    · simp
  continuous t h := by
    unfold Plan.since
    split_ifs
    exacts [hπ.continuous t h, continuousOn_const]

variable {f : Pricer} {news : ℕ → Option ℝ}

theorem movement_nonneg (f : Pricer) (news : ℕ → Option ℝ) (n : ℕ) : 0 ≤ movement f news n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem earnings_le_since {π : Plan} (hπ : π.Smooth) (hf : ∀ t h, f t h ∈ Icc (0 : ℝ) 1)
    (hnews : Proper01 news) (k n : ℕ) :
    earnings π f news n ≤ k + earnings (π.since k) f news n := by
  have h : ∀ t, holds π f news t * (worth f news t - price f news t) ≤
      (if t < k then 1 else 0) +
        holds (π.since k) f news t * (worth f news t - price f news t) := fun t => by
    rcases lt_or_ge t k with ht | ht
    · have h1 : |holds π f news t| ≤ 1 := hπ.abs_le t _ _ (hf t _)
      have h3 : holds (π.since k) f news t = 0 := ite_eq_right (not_le.mpr ht)
      rw [ite_eq_left ht, h3, zero_mul, add_zero]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_change_le hf hnews t)).trans h1
    · have h3 : holds (π.since k) f news t = holds π f news t := ite_eq_left ht
      rw [ite_eq_right (not_lt.mpr ht), h3, zero_add]
  refine (Finset.sum_le_sum fun t _ => h t).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add_left ?_ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_card fun t ht => Finset.mem_range.mpr
    (Finset.mem_filter.mp ht).2).trans (Finset.card_range k).le

/-- **Thinking for Longer Gives Nobody More**: for a list of smooth plans without end, there is a
pricer such that, whenever and however the questions are answered, both of the following hold.

* All squared changes of the price before day `n` add up to at most `1 / 2` for each question, plus
  a constant.
* Plan `j` earns at most `2 ^ (k + 1) * log (2 * (k + 1) * (k + 2) / share j)`, plus the sum of all
  squared changes over `2 ^ (k + 1)`, for every scale `k`, plus `j + k`.

So what a plan can earn depends on the number of questions, and not on the number of days. -/
theorem exists_steady_pricer {share : ℕ → ℝ} (hs : ∀ j, 0 < share j)
    (hs1 : ∀ n, ∑ j ∈ Finset.range n, share j ≤ 1) {π : ℕ → Plan} (hπ : ∀ j, (π j).Smooth) :
    ∃ f : Pricer, (∀ t h, f t h ∈ Icc (0 : ℝ) 1) ∧ ∀ news, Proper01 news → ∀ n : ℕ,
      movement f news n ≤ 4 * Real.log 4 + (answered news n + 1) / 2 ∧
      ∀ j k : ℕ, earnings (π j) f news n ≤
        j + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) / (share j / 2)) +
          1 / 2 ^ (k + 1) * movement f news n := by
  -- Half of all wealth leans against the price.
  let ϖ : Option ℕ → Plan := fun x => x.elim lean fun j => (π j).since j
  let sh : Option ℕ → ℝ := fun x => x.elim (1 / 2) fun j => share j / 2
  let members : ℕ → Finset (Option ℕ) := fun t => Finset.insertNone (Finset.range (t + 1))
  have hϖ : ∀ x, (ϖ x).Smooth := fun x => by
    cases x with
    | none => exact lean_smooth
    | some j => exact (hπ j).since j
  have hsh : ∀ x, 0 < sh x := fun x => by
    cases x with
    | none => exact one_half_pos
    | some j => exact half_pos (hs j)
  have hmono : Monotone members := fun _ _ hst =>
    Finset.insertNone.monotone (Finset.range_mono (by omega))
  have hsum : ∀ t, ∑ x ∈ members t, sh x ≤ 1 := fun t => by
    simp only [members, Finset.sum_insertNone, sh, Option.elim]
    rw [← Finset.sum_div]
    linarith [hs1 (t + 1)]
  obtain ⟨hf, h⟩ := pricer_earnings_le (watched_mono hmono) (share := scaleShare sh)
    (η := scaleStake) (π := fun x : Option ℕ × ℕ => (ϖ x.1).since x.2) (scaleShare_pos hsh)
    (sum_scaleShare_le hsh hsum) scaleStake_mem (fun x => (hϖ x.1).since x.2) fun t x hx h p => by
      obtain ⟨x, k⟩ := x
      rw [Plan.since]
      split_ifs with hk
      · cases x with
        | none =>
          exact absurd (Finset.mem_product.mpr
            ⟨by simp [members], Finset.mem_range.mpr (by omega)⟩) hx
        | some j =>
          refine ite_eq_right fun hj => hx (Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr ?_⟩)
          · simp only [members, Finset.some_mem_insertNone, Finset.mem_range]
            omega
          · omega
      · rfl
  refine ⟨_, hf, fun news hnews n => ?_⟩
  set f := steady (watched members) (scaleShare sh) scaleStake
    fun x : Option ℕ × ℕ => (ϖ x.1).since x.2 with hfdef
  have hall : ∀ x m, x ∈ members m → ∀ k : ℕ, earnings (ϖ x) f news n ≤
      k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) / sh x) +
        1 / 2 ^ (k + 1) * movement f news n := fun x m hx k => by
    have h1 := h news hnews (x, k) _ (mem_watched hmono hx k) n
    rw [scale_cost] at h1
    have h2 := earnings_le_since (hϖ x) hf hnews k n
    exact h2.trans (by rw [add_assoc]; exact add_le_add_right h1 _)
  constructor
  · have h1 := hall none 0 (by simp [members]) 0
    have h2 : earnings lean f news n ≤ 2 * Real.log 4 + 1 / 2 * movement f news n := by
      refine h1.trans (le_of_eq ?_)
      simp only [sh, Option.elim]
      norm_num
    exact (movement_le hf hnews h2).trans (le_of_eq (by ring))
  · intro j k
    have h1 := hall (some j) j (by simp [members]) k
    have h2 := earnings_le_since (hπ j) hf hnews j n
    simp only [ϖ, sh, Option.elim] at h1
    linarith

/-- **A Market That Thinks**: for a list of smooth plans without end there is one pricer for which
both of the following hold.

* What a plan on the list earns is at most a constant plus `ε` for each question that has been
  answered, for every `ε`, however many days are spent on the questions.
* The price of a question that is never answered converges. -/
theorem exists_thinking_pricer {π : ℕ → Plan} (hπ : ∀ j, (π j).Smooth) :
    ∃ f : Pricer, (∀ t h, f t h ∈ Icc (0 : ℝ) 1) ∧
      (∀ j, ∀ ε > 0, ∃ C, ∀ news, Proper01 news → ∀ n,
        earnings (π j) f news n ≤ C + ε * answered news n) ∧
      ∀ news, Proper01 news → (∃ N, ∀ t ≥ N, news t = none) →
        ∃ c, Filter.Tendsto (price f news) Filter.atTop (nhds c) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℚ × ℚ, Function.Surjective e := exists_surjective_nat _
  -- Every other place on the list is for a plan that buys low and sells high.
  let ϖ : ℕ → Plan := fun n =>
    if n % 2 = 0 then π (n / 2) else swing (e (n / 2)).1 (e (n / 2)).2
  have hϖ : ∀ n, (ϖ n).Smooth := fun n => by
    simp only [ϖ]
    split_ifs
    exacts [hπ _, swing_smooth _ _]
  obtain ⟨f, hf, h⟩ := exists_steady_pricer listShare_pos sum_reciprocal_le hϖ
  have hall : ∀ j, ∀ ε > 0, ∃ C, ∀ news, Proper01 news → ∀ n,
      earnings (ϖ j) f news n ≤ C + ε * answered news n := fun j ε hε => by
    obtain ⟨k, hk⟩ := exists_scale hε
    refine ⟨j + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) / (listShare j / 2)) +
      ε * (4 * Real.log 4 + 1 / 2), fun news hnews n => ?_⟩
    obtain ⟨h1, h2⟩ := h news hnews n
    have h3 := mul_le_mul hk h1 (movement_nonneg f news n) hε.le
    have h4 : (0 : ℝ) ≤ answered news n := Nat.cast_nonneg _
    linarith [h2 j k, mul_nonneg hε.le h4]
  refine ⟨f, hf, fun j ε hε => ?_, fun news hnews ⟨N, hN⟩ => ?_⟩
  · have h1 : ϖ (2 * j) = π j := by
      simp only [ϖ, Nat.mul_mod_right, ite_true]
      rw [Nat.mul_div_cancel_left j two_pos]
    simpa only [h1] using hall (2 * j) ε hε
  · refine price_converges hf hN fun a b _ _ _ => ?_
    obtain ⟨i, hi⟩ := he (a, b)
    have h1 : ϖ (2 * i + 1) = swing a b := by
      have h2 : (2 * i + 1) % 2 ≠ 0 := by omega
      have h3 : (2 * i + 1) / 2 = i := by omega
      simp only [ϖ, h2, ite_false, h3, hi]
    obtain ⟨C, hC⟩ := hall (2 * i + 1) 1 one_pos
    rw [h1] at hC
    refine ⟨C + N, fun n => (hC news hnews n).trans (add_le_add_right ?_ _)⟩
    rw [one_mul]
    exact_mod_cast (Finset.card_le_card fun t ht => Finset.mem_range.mpr (by
      by_contra hle
      have h2 := (Finset.mem_filter.mp ht).2
      rw [hN t (not_lt.mp hle)] at h2
      exact absurd h2 (by simp))).trans (Finset.card_range N).le

end List

end Rati.Market
