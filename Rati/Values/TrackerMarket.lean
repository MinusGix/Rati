/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.DriftingValues

/-!
# Following Values Without Knowing How Fast They Change

`DriftingValues` follows a changing value by moving a fixed fraction towards each answer. The best
fraction depends on how fast the value changes, which nobody may know. Here many trackers with
different fractions run side by side and trade with each other. Each one starts with some wealth.
The forecast is the average of their estimates, weighted by wealth. When an answer arrives, each
tracker bets on the surprise, with a stake proportional to its wealth and to its disagreement with
the forecast.

## Results

* **`wealth_conserved`**: what some trackers win others lose, exactly. So no tracker can ever hold
  more than all of them held at the start, whatever the answers are (`wealth_le`).
* **`market_error_le`**: the squared errors of the forecasts have about the bound that
  `tracking_error_le` gives for the best tracker, for every question separately, plus a constant for
  each bit of the tracker's starting wealth. The constant does not grow with the number of answers.
* **`follows_every_speed`**: with steps `1 / 8, 1 / 16, …` one method follows every value to within
  about `ε` for every `ε` at once, as long as the value moves at most `2 * ε ^ 3 / (3 * gain ^ 2)`
  between consecutive askings. The method is not told `ε` or the speed.

The argument has two parts. A tracker that knows better than the forecast wins from it, and its
winnings are bounded. A tracker with a suitable step does know better unless the forecast is
already good. `DriftingValues.exp_round_le` adds the two up for one round.

## What is not covered

* Values are single numbers here, while `tracking_error_le` also covers intervals.
* The comparison is with the best fixed step for the whole run. If the speed itself changes a lot,
  a tracker that switches between steps could do better.
* As in `tracking_error_le`, the bound is on the sum of a question's squared errors.
-/

namespace Rati.Values.TrackerMarket

open scoped BigOperators
open Rati.LogicalInduction.AdaptiveBanditOmniprediction
open Rati.LogicalInduction.PerformativeOmniprediction
open Rati.Values.RareQuestions Rati.Values.RunningAverage Rati.Values.DriftingValues

/-! ## §1. The market -/

section Market

variable {J : Type*} [Fintype J]

/-- What each tracker holds: its estimate and its wealth. -/
abbrev Holdings (J : Type*) := J → ℚ × ℚ

/-- The forecast of the market: the average of the estimates, weighted by wealth. -/
def price (s : Holdings J) : ℚ := (∑ j, (s j).2 * (s j).1) / ∑ j, (s j).2

/-- One answer `b`, for a question with gain `g`. Each tracker bets on the surprise `b - p`, where
`p` is the forecast. Its stake is proportional to its wealth and to its disagreement with `p`. Then
it moves its estimate towards the answer by `step j` times the surprise, and back towards `p` by
`step j / g` times its disagreement. Estimates are kept in the unit interval. -/
def trade (g : ℚ) (step : J → ℚ) (s : Holdings J) (b : ℚ) : Holdings J := fun j =>
  (max 0 (min 1 ((s j).1 + step j * (b - price s) - step j / g * ((s j).1 - price s))),
    (s j).2 * (1 + ((s j).1 - price s) * (b - price s) / (2 * g)))

/-- Estimates in the unit interval and positive wealth. -/
def Sound (s : Holdings J) : Prop := ∀ j, (0 ≤ (s j).1 ∧ (s j).1 ≤ 1) ∧ 0 < (s j).2

variable [Nonempty J]

theorem wealth_pos {s : Holdings J} (hs : Sound s) : 0 < ∑ j, (s j).2 :=
  Finset.sum_pos (fun j _ => (hs j).2) Finset.univ_nonempty

theorem price_in_unit {s : Holdings J} (hs : Sound s) : 0 ≤ price s ∧ price s ≤ 1 := by
  have hW := wealth_pos hs
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hs j).2.le (hs j).1.1) hW.le
  · rw [price, div_le_one hW]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hs j).2.le (hs j).1.2

/-- A tracker cannot lose more than half its wealth on one answer. -/
theorem stake_bound {s : Holdings J} (hs : Sound s) {g b : ℚ} (hg : 1 ≤ g) (hb : 0 ≤ b ∧ b ≤ 1)
    (j : J) : |((s j).1 - price s) * (b - price s) / (2 * g)| ≤ 1 / 2 := by
  have hp := price_in_unit hs
  have h1 : |(s j).1 - price s| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hs j).1.1], by linarith [(hs j).1.2]⟩
  have h2 : |b - price s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < 2 * g), div_le_div_iff₀ (by linarith) two_pos]
  have h3 := mul_le_of_le_one_right (abs_nonneg ((s j).1 - price s)) h2
  linarith

theorem Sound.trade {s : Holdings J} (hs : Sound s) {g b : ℚ} (hg : 1 ≤ g) (hb : 0 ≤ b ∧ b ≤ 1)
    (step : J → ℚ) : Sound (trade g step s b) := fun j => by
  refine ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, mul_pos (hs j).2 ?_⟩
  linarith [(abs_le.mp (stake_bound hs hg hb j)).1]

/-- **Wealth Is Conserved**: the disagreements with the forecast, weighted by wealth, add up to
zero, so what some trackers win others lose. -/
theorem wealth_conserved {s : Holdings J} (hs : Sound s) (g b : ℚ) (step : J → ℚ) :
    ∑ j, (trade g step s b j).2 = ∑ j, (s j).2 := by
  have h : ∑ j, (s j).2 * ((s j).1 - price s) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [price, mul_div_cancel₀ _ (wealth_pos hs).ne', sub_self]
  calc _ = ∑ j, ((s j).2 + (b - price s) / (2 * g) * ((s j).2 * ((s j).1 - price s))) :=
        Finset.sum_congr rfl fun j _ => by
          simp only [trade]
          ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, add_zero]

variable {ι : Type*} [DecidableEq ι]

/-- A separate market for each question. Every tracker starts at the estimate `1 / 2`, and tracker
`j` starts with wealth `(1 / 2) ^ bits j`. -/
def market (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ) :
    (t : ℕ) → (Fin t → Bool) → ι → Holdings J
  | 0, _ => fun _ j => (1 / 2, (1 / 2) ^ bits j)
  | t + 1, h =>
    let M := market q gain step bits t (Fin.init h)
    fun i => if i = q t (Fin.init h) then trade (gain i) step (M i) (boolToRat (h (Fin.last t)))
      else M i

/-- The forecast is the price in the market of the question being asked. -/
def quote (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ) (t : ℕ)
    (h : Fin t → Bool) : ℚ :=
  price (market q gain step bits t h (q t h))

omit [Nonempty J] in
theorem market_snoc (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (t : ℕ) (h₀ : Fin t → Bool) (b : Bool) (i : ι) :
    market q gain step bits (t + 1) (Fin.snoc h₀ b) i = if i = q t h₀ then
      trade (gain i) step (market q gain step bits t h₀ i) (boolToRat b)
        else market q gain step bits t h₀ i := by
  conv_lhs => unfold market
  simp only [Fin.init_snoc, Fin.snoc_last]

theorem market_sound (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) (t : ℕ) (h : Fin t → Bool) (i : ι) :
    Sound (market q gain step bits t h i) := by
  induction t with
  | zero =>
    intro j
    simp only [market]
    exact ⟨by norm_num, by positivity⟩
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [market_snoc]
    split_ifs
    · exact (ih h₀).trade (hg i) (boolToRat_in_unit b) step
    · exact ih h₀

/-- However long the market runs, no tracker holds more than all trackers held at the start. -/
theorem wealth_le (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) (t : ℕ) (h : Fin t → Bool) (i : ι) (j : J) :
    (market q gain step bits t h i j).2 ≤ ∑ j, (1 / 2) ^ bits j := by
  have hsum : ∑ j, (market q gain step bits t h i j).2 = ∑ j, (1 / 2) ^ bits j := by
    induction t with
    | zero => rfl
    | succ t ih =>
      obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
        ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
      rw [market_snoc]
      split_ifs
      · rw [wealth_conserved (market_sound q hg step bits t h₀ i), ih]
      · exact ih h₀
  rw [← hsum]
  exact Finset.single_le_sum (f := fun j => (market q gain step bits t h i j).2)
    (fun j _ => (market_sound q hg step bits t h i j).2.le) (Finset.mem_univ j)

end Market

/-! ## §2. The market follows as well as its best tracker -/

section Guarantee

private theorem log_ge {z : ℝ} (hz : |z| ≤ 1 / 2) : z - z ^ 2 ≤ Real.log (1 + z) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hz
  rcases le_total 0 z with h | h
  · refine le_trans ?_ (Real.le_log_one_add_of_nonneg h)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg h 2, pow_nonneg h 3]
  · set s := -z with hs
    have hs0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 1 / 2 := by linarith
    have h3 := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
      (x := s) (by rw [abs_of_nonneg hs0]; linarith) 4)).1
    rw [abs_of_nonneg hs0] at h3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h3
    norm_num at h3
    have h4 : s ^ 5 / (1 - s) ≤ 2 * s ^ 5 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hs0 5]
    have h5 : s ^ 2 / 2 + s ^ 3 / 3 + s ^ 4 / 4 + 2 * s ^ 5 ≤ s ^ 2 := by
      have h6 : s / 3 + s ^ 2 / 4 + 2 * s ^ 3 ≤ 1 / 2 := by
        have h7 := pow_le_pow_left₀ hs0 hs1 2
        have h8 := pow_le_pow_left₀ hs0 hs1 3
        norm_num at h7 h8
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg s)]
    rw [show 1 + z = 1 - s by rw [hs]; ring, show z - z ^ 2 = -(s + s ^ 2) by rw [hs]; ring]
    linarith

private theorem clamp_sq_le {u : ℚ} (hu : 0 ≤ u ∧ u ≤ 1) (z : ℚ) :
    (max 0 (min 1 z) - u) ^ 2 ≤ (z - u) ^ 2 := by
  rcases le_total 1 z with h | h
  · rw [min_eq_left h, max_eq_right zero_le_one]
    nlinarith [hu.2]
  · rw [min_eq_right h]
    rcases le_total 0 z with h0 | h0
    · rw [max_eq_right h0]
    · rw [max_eq_left h0]
      nlinarith [hu.1]

variable {J : Type*} [Fintype J] {ι : Type*} [DecidableEq ι]

/-- What a move of the value by `w` costs, compared with the tracker with step `a`. That tracker
follows a value that moves by `w` per asking at a distance of about `r = g * w / a`. -/
def fee (a g w : ℚ) : ℚ := min (8 / 3 * (g * w / a)) (5 / 3 * (g * w / a) ^ 2)

/-- Squared error of the round's forecast. -/
def sqError (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (val : (t : ℕ) → (Fin t → Bool) → ℚ) (t : ℕ) (h₀ : Fin t → Bool) : ℚ :=
  (quote q gain step bits t h₀ - val t h₀) ^ 2

/-- Errors of the forecasts for question `i` and of tracker `j`, less an allowance for the moves of
the value and for noise. -/
def debt (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (val : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (j : J) (T : ℕ) (h : Fin T → Bool) : ℚ :=
  2 / (5 * gain i ^ 2) *
    (3 / 4 * total (one q) i (fun t h₀ _ => sqError q gain step bits val t h₀) T h -
      3 / 4 * total (one q) i (fun t h₀ _ => fee (step j) (gain i) (shift q val val t h₀)) T h -
        step j * gain i / 4 * asked (one q) i T h - gain i / (4 * step j) +
          gain i / step j * if asked (one q) i T h = 0 then 1 / 4 else
            ((market q gain step bits T h i j).1 - lastSeen q val T h i) ^ 2)

/-- What the exponential argument controls: `debt`, less what tracker `j` has won. -/
noncomputable def balance (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (val : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (j : J) (T : ℕ)
    (h : Fin T → Bool) : ℝ :=
  debt q gain step bits val i j T h -
    8 / 5 * Real.log ((market q gain step bits T h i j).2 / (1 / 2) ^ bits j : ℚ)

theorem market_of_not_asked (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) {i : ι} {T : ℕ} {h : Fin T → Bool} (h0 : asked (one q) i T h = 0) (j : J) :
    market q gain step bits T h i j = (1 / 2, (1 / 2) ^ bits j) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    rw [asked_snoc] at h0
    have hq : i ≠ q T h₀ := fun hq => by
      rw [ite_eq_left (Finset.mem_singleton.mpr hq)] at h0
      omega
    rw [market_snoc, ite_eq_right hq]
    exact ih (by omega)

/-- One move of the value: its price is paid from `4 / 5 * B ^ 2` and a fee. -/
private theorem move_le {a g B B' w : ℚ} (ha : 0 < a) (hg : 0 < g) (hB : |B| ≤ 1) (hw : 0 ≤ w)
    (hmove : |B - B'| ≤ w) :
    g / a * B ^ 2 ≤ g / a * B' ^ 2 + (4 / 5 * B ^ 2 + 3 / 4 * fee a g w) := by
  set r := g * w / a with hr
  have hr0 : 0 ≤ r := by positivity
  have h1 : B ^ 2 ≤ B' ^ 2 + 2 * |B| * w := by
    have h2 : 2 * (B * (B - B')) ≤ 2 * (|B| * w) := by
      have := (le_abs_self (B * (B - B'))).trans (abs_mul _ _).le
      have h3 := mul_le_mul_of_nonneg_left hmove (abs_nonneg B)
      linarith
    nlinarith [sq_nonneg (B - B')]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ g / a)
  have h3 : g / a * (2 * |B| * w) = 2 * |B| * r := by
    rw [hr]
    ring
  have h4 : 2 * |B| * r ≤ 4 / 5 * B ^ 2 + 3 / 4 * fee a g w := by
    rw [fee, ← hr, ← sq_abs B]
    rcases min_choice (8 / 3 * r) (5 / 3 * r ^ 2) with h | h <;> rw [h]
    · nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hB), sq_nonneg |B|]
    · nlinarith [sq_nonneg (4 * |B| - 5 * r)]
  linarith

/-- What one answer does to the squared error of a tracker's estimate, for a value `u`. -/
private theorem trade_estimate {s : Holdings J} {g u : ℚ} {step : J → ℚ} {j : J} (ha : 0 < step j)
    (hg : 0 < g) (hu : 0 ≤ u ∧ u ≤ 1) (b : ℚ) :
    g / step j * ((trade g step s b j).1 - u) ^ 2 ≤ g / step j * ((s j).1 - u) ^ 2 -
      (2 * g * (u - price s) * (b - price s) - (u - price s) ^ 2 + ((s j).1 - u) ^ 2 -
        step j / g * (g * (b - price s) - (u - price s + ((s j).1 - u))) ^ 2) +
          (2 * g * ((s j).1 - price s) * (b - price s) - ((s j).1 - price s) ^ 2) := by
  have h1 := clamp_sq_le hu
    ((s j).1 + step j * (b - price s) - step j / g * ((s j).1 - price s))
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ g / step j)).trans (le_of_eq ?_)
  field_simp
  ring

variable [Nonempty J]

/-- What one answer does to the logarithm of a tracker's wealth. -/
private theorem trade_wealth {s : Holdings J} (hs : Sound s) {g b w : ℚ} (hg : 1 ≤ g)
    (hb : 0 ≤ b ∧ b ≤ 1) (hw : 0 < w) (step : J → ℚ) (j : J) :
    Real.log ((s j).2 / w : ℚ) + 5 / 8 * (2 / (5 * g ^ 2) *
      (2 * g * ((s j).1 - price s) * (b - price s) - ((s j).1 - price s) ^ 2) : ℚ) ≤
        Real.log ((trade g step s b j).2 / w : ℚ) := by
  have hp := price_in_unit hs
  set z := ((s j).1 - price s) * (b - price s) / (2 * g) with hz
  have hz1 : |(z : ℝ)| ≤ 1 / 2 := by
    have h : ((|z| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr (stake_bound hs hg hb j)
    rw [Rat.cast_abs] at h
    refine h.trans (le_of_eq (by norm_num))
  have hpos : (0 : ℝ) < ((s j).2 / w : ℚ) := by exact_mod_cast div_pos (hs j).2 hw
  have hpos' : (0 : ℝ) < 1 + z := by linarith [(abs_le.mp hz1).1]
  have hnew : (((trade g step s b j).2 / w : ℚ) : ℝ) = ((s j).2 / w : ℚ) * (1 + (z : ℝ)) := by
    have : (trade g step s b j).2 / w = (s j).2 / w * (1 + z) := by
      rw [trade, ← hz]
      ring
    rw [this]
    push_cast
    ring
  rw [hnew, Real.log_mul hpos.ne' hpos'.ne']
  refine add_le_add_right (le_trans ?_ (log_ge hz1)) _
  have h1 : 5 / 8 * (2 / (5 * g ^ 2) *
      (2 * g * ((s j).1 - price s) * (b - price s) - ((s j).1 - price s) ^ 2)) ≤ z - z ^ 2 := by
    have h2 : (b - price s) ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2, hp.1, hp.2]
    have h3 : z - z ^ 2 - 5 / 8 * (2 / (5 * g ^ 2) *
        (2 * g * ((s j).1 - price s) * (b - price s) - ((s j).1 - price s) ^ 2)) =
          ((s j).1 - price s) ^ 2 * (1 - (b - price s) ^ 2) / (4 * g ^ 2) := by
      rw [hz]
      field_simp
      ring
    have h4 : 0 ≤ ((s j).1 - price s) ^ 2 * (1 - (b - price s) ^ 2) / (4 * g ^ 2) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
    linarith
  have := (Rat.cast_le (K := ℝ)).mpr h1
  push_cast at this ⊢
  exact this

/-- **The Market's Errors Have Bounded Exponential Moments** against the moves of the value, the
count and the winnings of any one tracker. -/
theorem exp_balance_le_one {q : (t : ℕ) → (Fin t → Bool) → ι} {gain α : ι → ℚ} {step : J → ℚ}
    (bits : J → ℕ) {val : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hstep : ∀ j, 0 < step j ∧ step j ≤ 1 / 8) (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q val val α Y) (hval : ∀ t h₀, 0 ≤ val t h₀ ∧ val t h₀ ≤ 1) (i : ι) (j : J)
    (T : ℕ) :
    ∑ h, (law (fun t h₀ => Y t h₀ (quote q gain step bits t h₀)) T h : ℝ) *
      Real.exp (balance q gain step bits val i j T h) ≤ 1 := by
  have hM := fun t h₀ i => market_sound q hg step bits t h₀ i
  have hr : ∀ t h₀, 0 ≤ Y t h₀ (quote q gain step bits t h₀) ∧
      Y t h₀ (quote q gain step bits t h₀) ≤ 1 := fun t h₀ =>
    hY t h₀ _ (price_in_unit (hM t h₀ _)).1 (price_in_unit (hM t h₀ _)).2
  obtain ⟨ha0, ha1⟩ := hstep j
  have hgi := hg i
  have hg0 : 0 < gain i := by linarith
  have hw0 : (0 : ℚ) < (1 / 2) ^ bits j := by positivity
  induction T with
  | zero =>
    rw [Fintype.sum_unique]
    have h0 : ∀ h : Fin 0 → Bool, balance q gain step bits val i j 0 h = 0 := fun h => by
      have h1 : debt q gain step bits val i j 0 h = 0 := by
        simp only [debt, asked, total, adaptQueryMartSum, Finset.univ_eq_empty, Finset.sum_empty,
          ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero, zero_sub]
        field_simp
        ring
      rw [balance, h1, market, div_self hw0.ne']
      simp
    simp [h0, law]
  | succ T ih =>
    rw [sum_law_succ_real]
    refine (Finset.sum_le_sum fun h₀ _ => mul_le_mul_of_nonneg_left ?_
      (Rat.cast_nonneg.mpr (law_nonneg hr T h₀))).trans ih
    by_cases hq : i = q T h₀
    · set s := market q gain step bits T h₀ i with hs
      have hsound : Sound s := hM T h₀ i
      set p := price s with hp
      have hpu : 0 ≤ p ∧ p ≤ 1 := price_in_unit hsound
      have hquote : quote q gain step bits T h₀ = p := by rw [quote, ← hq]
      obtain ⟨u, hu, hYu⟩ := hanch T h₀ p hpu.1 hpu.2
      have huv : u = val T h₀ := le_antisymm hu.2 hu.1
      rw [← hq] at hYu
      set ρ := Y T h₀ (quote q gain step bits T h₀) with hρdef
      have hρ : ρ = (1 - α i) * u + α i * p := by rw [hρdef, hquote, hYu]
      set δ := 1 - α i with hδ
      have hδ1 : 1 ≤ gain i * δ := by
        have := mul_le_mul_of_nonneg_left (hα i).1 hg0.le
        rwa [mul_one_div_cancel hg0.ne'] at this
      have hδ2 : gain i * δ ≤ 2 * gain i := by nlinarith [(hα i).2]
      set x := (s j).1 with hx
      set A := u - p with hA
      set B := x - u with hB
      have huu : 0 ≤ u ∧ u ≤ 1 := huv ▸ hval T h₀
      have hB1 : |B| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hsound j).1.1, huu.2], by linarith [(hsound j).1.2, huu.1]⟩
      set n : ℕ := asked (one q) i T h₀ with hndef
      set S := total (one q) i (fun t h₀ _ => sqError q gain step bits val t h₀) T h₀ with hS
      set w := shift q val val T h₀ with hw
      set W := total (one q) i
        (fun t h₀ _ => fee (step j) (gain i) (shift q val val t h₀)) T h₀ with hW
      set X : ℚ := if n = 0 then 1 / 4 else (x - lastSeen q val T h₀ i) ^ 2 with hX
      have hpay : gain i / step j * B ^ 2 ≤
          gain i / step j * X + (4 / 5 * B ^ 2 + 3 / 4 * fee (step j) (gain i) w) := by
        by_cases h0 : n = 0
        · have hw' : w = 0 := by rw [hw, shift, ← hq, ← hndef, ite_eq_left h0]
          have hx0 : x = 1 / 2 := by
            rw [hx, hs, market_of_not_asked q gain step bits h0]
          have hhalf : B ^ 2 ≤ 1 / 4 := by
            rw [hB, hx0]
            nlinarith [huu.1, huu.2]
          rw [hX, ite_eq_left h0, hw']
          have h3 := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ gain i / step j)
          have h4 : fee (step j) (gain i) 0 = 0 := by simp [fee]
          rw [h4]
          linarith [sq_nonneg B]
        · have hw' : w = |u - lastSeen q val T h₀ i| := by
            rw [hw, shift, ← hq, ← hndef, ite_eq_right h0, max_self, huv]
          rw [hX, ite_eq_right h0]
          refine move_le ha0 hg0 hB1 (shift_nonneg _ _ _ _ _) ?_
          rw [hw', abs_sub_comm u, hB]
          exact le_of_eq (congrArg abs (by ring))
      have hmem : i ∈ one q T h₀ := Finset.mem_singleton.mpr hq
      set β : ℚ := step j / gain i with hβ
      have hβ0 : 0 < β := by positivity
      have hβg : β * gain i = step j := div_mul_cancel₀ _ hg0.ne'
      set c : ℚ := 2 / (5 * gain i ^ 2) with hc
      have hc0 : 0 < c := by positivity
      -- The part of the exponent that the answer does not change.
      set K : ℚ := c * (3 / 4 * (S + A ^ 2) - 3 / 4 * (W + fee (step j) (gain i) w) -
        step j * gain i / 4 * (n + 1) - gain i / (4 * step j) + gain i / step j * B ^ 2) with hK
      set L : ℝ := Real.log ((s j).2 / (1 / 2) ^ bits j : ℚ) with hL
      set V : ℚ → ℚ := fun b => 2 * gain i * A * (b - p) - A ^ 2 + B ^ 2 -
        β * (gain i * (b - p) - (A + B)) ^ 2 with hV
      -- What the bet on answer `b` brings.
      set G : ℚ → ℚ := fun b => 2 * gain i * (x - p) * (b - p) - (x - p) ^ 2 with hG
      have hnew : ∀ b, market q gain step bits (T + 1) (Fin.snoc h₀ b) i =
          trade (gain i) step s (boolToRat b) := fun b => by rw [market_snoc, ite_eq_left hq]
      have hdebt : ∀ b, debt q gain step bits val i j (T + 1) (Fin.snoc h₀ b) ≤
          K - c * V (boolToRat b) + c * G (boolToRat b) := fun b => by
        have h1 : gain i / step j * ((trade (gain i) step s (boolToRat b) j).1 - u) ^ 2 ≤
            gain i / step j * B ^ 2 - V (boolToRat b) + G (boolToRat b) :=
          trade_estimate ha0 hg0 huu (boolToRat b)
        rw [debt, asked_snoc, total_snoc, total_snoc, lastSeen_snoc, hnew, ite_eq_left hq,
          ite_eq_left hmem, ite_eq_left hmem, ite_eq_left hmem, ite_eq_right (Nat.succ_ne_zero _),
          ← hS, ← hW, ← hndef, ← hw, sqError, hquote, ← huv, hK, ← hc]
        have h4 : (p - u) ^ 2 = A ^ 2 := by rw [hA]; ring
        refine (mul_le_mul_of_nonneg_left (c := 3 / 4 * (S + A ^ 2) -
          3 / 4 * (W + fee (step j) (gain i) w) - step j * gain i / 4 * (n + 1) -
            gain i / (4 * step j) + gain i / step j * B ^ 2 - V (boolToRat b) + G (boolToRat b))
              ?_ hc0.le).trans (le_of_eq (by ring))
        rw [h4]
        push_cast
        linarith
      have hwin : ∀ b, L + 5 / 8 * (c * G (boolToRat b) : ℚ) ≤ Real.log
          ((market q gain step bits (T + 1) (Fin.snoc h₀ b) i j).2 / (1 / 2) ^ bits j : ℚ) :=
        fun b => by
        rw [hnew]
        exact trade_wealth hsound hgi (boolToRat_in_unit b) hw0 step j
      have hbound : ∀ b, balance q gain step bits val i j (T + 1) (Fin.snoc h₀ b) ≤
          (K - 8 / 5 * L) - (c * V (boolToRat b) : ℚ) := fun b => by
        have h1 := (Rat.cast_le (K := ℝ)).mpr (hdebt b)
        have h2 := hwin b
        rw [balance]
        push_cast at h1 h2 ⊢
        linarith
      have hround := exp_round_le (g := gain i) (β := β) (κ := gain i * δ) (A := A) (B := B)
        (p := p) (ρ := ρ) (by exact_mod_cast hβ0) (by
          have := (Rat.cast_le (K := ℝ)).mpr (hβg.le.trans ha1)
          push_cast at this
          exact this) (by exact_mod_cast hgi) ⟨by exact_mod_cast hδ1, by exact_mod_cast hδ2⟩
        ⟨by exact_mod_cast (hr T h₀).1, by exact_mod_cast (hr T h₀).2⟩ (by
          have h1 : ρ - p = gain i * δ * A / gain i := by
            rw [hρ, hA]
            field_simp
            ring
          exact_mod_cast h1) (K - 8 / 5 * L)
      have hfinal : K - c * (3 / 4 * A ^ 2 + 4 / 5 * B ^ 2 - β * gain i ^ 2 / 4) ≤
          debt q gain step bits val i j T h₀ := by
        rw [debt, ← hs, ← hx, ← hndef, ← hX, ← hS, ← hW, hK, ← hc]
        refine (le_of_eq (mul_sub _ _ _).symm).trans (mul_le_mul_of_nonneg_left ?_ hc0.le)
        have h1 : β * gain i ^ 2 = step j * gain i := by rw [pow_two, ← mul_assoc, hβg]
        rw [h1]
        linarith
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (Rat.cast_nonneg.mpr (hr T h₀).1)) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (by exact_mod_cast sub_nonneg.mpr (hr T h₀).2)))
            (hround.trans (Real.exp_le_exp.mpr ?_))
      · have := hbound true
        simp only [boolToRat, ↓reduceIte, hV, hc] at this
        push_cast at this ⊢
        exact this
      · have := hbound false
        simp only [boolToRat, Bool.false_eq_true, ↓reduceIte, hV, hc] at this
        push_cast at this ⊢
        exact this
      · have := (Rat.cast_le (K := ℝ)).mpr hfinal
        rw [balance, ← hs, ← hL]
        rw [hc] at this
        push_cast at this ⊢
        linarith
    · have hne : i ∉ one q T h₀ := fun h => hq (Finset.mem_singleton.mp h)
      have hsame : ∀ b, balance q gain step bits val i j (T + 1) (Fin.snoc h₀ b) =
          balance q gain step bits val i j T h₀ := fun b => by
        rw [balance, debt, asked_snoc, total_snoc, total_snoc, lastSeen_snoc, market_snoc,
          ite_eq_right hq, ite_eq_right hq, ite_eq_right hne, ite_eq_right hne, ite_eq_right hne,
          add_zero, add_zero, add_zero, balance, debt]
      rw [hsame, hsame]
      linarith

variable [Fintype ι]

/-- Answers for which every question's errors are controlled against every tracker at once, with
`ℓ i` bits of confidence for question `i`. -/
noncomputable def orderly (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (val : (t : ℕ) → (Fin t → Bool) → ℚ) (ℓ : ι → ℕ) (T : ℕ) :
    Finset (Fin T → Bool) :=
  Finset.univ.filter fun h => ∀ x : ι × J,
    balance q gain step bits val x.1 x.2 T h ≤ 7 / 10 * (ℓ x.1 + bits x.2 : ℕ)

/-- **As Good as the Best Tracker**: one question is asked per round, possibly chosen from the
answers so far. Its value may have moved since it was last asked, for any reason, including the
asking itself. Forecast by the market of trackers with steps `step j`, whose starting wealths
`(1 / 2) ^ bits j` add up to at most `1`. With probability at least `1 - ∑ i, (1 / 2) ^ ℓ i`, the
following holds for every question `i`, asked `n` times, and every tracker `j`. With `a = step j`
and `g = gain i`, the squared errors of the forecasts add up to at most the sum of
1. `a * g * n / 3` for noise,
2. a `fee` for each move of the value,
3. `g / (3 * a)` for starting out,
4. `5 / 2 * g ^ 2` for each bit of confidence and `25 / 4 * g ^ 2` for each bit of `bits j`.

The forecasts do not depend on `j`. So the bound is about the one that `tracking_error_le` gives for
the best step for each question, which nobody has to know, plus a term that does not grow with `n`.
The noise term has a factor `1 / 3` here and `1 / 4` there. -/
theorem market_error_le {q : (t : ℕ) → (Fin t → Bool) → ι} {gain α : ι → ℚ} {step : J → ℚ}
    {bits : J → ℕ} {val : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hstep : ∀ j, 0 < step j ∧ step j ≤ 1 / 8) (hbits : ∑ j, (1 / 2 : ℚ) ^ bits j ≤ 1)
    (hg : ∀ i, 1 ≤ gain i) (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q val val α Y) (hval : ∀ t h₀, 0 ≤ val t h₀ ∧ val t h₀ ≤ 1) (ℓ : ι → ℕ)
    (T : ℕ) :
    let F := quote q gain step bits
    let good := orderly q gain step bits val ℓ T
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ good, law (fun t h₀ => Y t h₀ (F t h₀)) T h ∧
    ∀ h ∈ good, ∀ i j,
      ∑ t ∈ rounds (one q) i T h, (F t (before h t) - val t (before h t)) ^ 2 ≤
        step j * gain i * asked (one q) i T h / 3 +
          ∑ t ∈ rounds (one q) i T h, fee (step j) (gain i) (shift q val val t (before h t)) +
            gain i / (3 * step j) + 5 / 2 * gain i ^ 2 * (ℓ i + 5 / 2 * bits j) := by
  intro F good
  have hM := fun t h₀ i => market_sound q hg step bits t h₀ i
  have hr : ∀ t h₀, 0 ≤ Y t h₀ (F t h₀) ∧ Y t h₀ (F t h₀) ≤ 1 := fun t h₀ =>
    hY t h₀ _ (price_in_unit (hM t h₀ _)).1 (price_in_unit (hM t h₀ _)).2
  refine ⟨le_trans ?_ (all_le_of_exp_le_log_two (J := ι × J) hr
    (fun x => exp_balance_le_one bits hstep hg hα hY hanch hval x.1 x.2 T)
      fun x => ℓ x.1 + bits x.2), fun h hh i j => ?_⟩
  · have h1 : ∑ x : ι × J, (1 / 2 : ℚ) ^ (ℓ x.1 + bits x.2) =
        (∑ i, (1 / 2) ^ ℓ i) * ∑ j, (1 / 2) ^ bits j := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => pow_add _ _ _
    rw [h1]
    exact sub_le_sub_left (mul_le_of_le_one_right
      (Finset.sum_nonneg fun i _ => by positivity) hbits) 1
  · obtain ⟨ha0, ha1⟩ := hstep j
    have hg0 : 0 < gain i := by linarith [hg i]
    have h1 : (debt q gain step bits val i j T h : ℝ) -
        8 / 5 * Real.log ((market q gain step bits T h i j).2 / (1 / 2) ^ bits j : ℚ) ≤
          7 / 10 * (ℓ i + bits j : ℕ) := (Finset.mem_filter.mp hh).2 (i, j)
    rw [Nat.cast_add] at h1
    -- A tracker's wealth is at most `1`, so it has won at most `bits j` doublings.
    have hlog : Real.log ((market q gain step bits T h i j).2 / (1 / 2) ^ bits j : ℚ) ≤
        7 / 10 * bits j := by
      have hpos : 0 < (market q gain step bits T h i j).2 := (hM T h i j).2
      have h2 : (market q gain step bits T h i j).2 / (1 / 2) ^ bits j ≤ 2 ^ bits j := by
        rw [div_le_iff₀ (by positivity), ← mul_pow]
        norm_num
        exact (wealth_le q hg step bits T h i j).trans hbits
      have h3 : (((market q gain step bits T h i j).2 / (1 / 2) ^ bits j : ℚ) : ℝ) ≤
          2 ^ bits j := by exact_mod_cast h2
      refine (Real.log_le_log (by exact_mod_cast div_pos hpos (by positivity)) h3).trans ?_
      rw [Real.log_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg _)
    have h2 : debt q gain step bits val i j T h ≤ 7 / 10 * ℓ i + 91 / 50 * bits j := by
      have : (debt q gain step bits val i j T h : ℝ) ≤ 7 / 10 * ℓ i + 91 / 50 * bits j := by
        linarith
      exact_mod_cast (show ((debt q gain step bits val i j T h : ℚ) : ℝ) ≤
        ((7 / 10 * ℓ i + 91 / 50 * bits j : ℚ) : ℝ) by push_cast; exact this)
    rw [debt, total_eq_sum_rounds, total_eq_sum_rounds, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)] at h2
    have h3 : 0 ≤ gain i / step j * if asked (one q) i T h = 0 then 1 / 4 else
        ((market q gain step bits T h i j).1 - lastSeen q val T h i) ^ 2 := by
      refine mul_nonneg (by positivity) ?_
      split_ifs <;> positivity
    have h4 : gain i / (3 * step j) = 4 / 3 * (gain i / (4 * step j)) := by
      field_simp
    have h5 : 0 ≤ gain i ^ 2 * (ℓ i : ℚ) := by positivity
    have h6 : 0 ≤ gain i ^ 2 * (bits j : ℚ) := by positivity
    change ∑ t ∈ rounds (one q) i T h, sqError q gain step bits val t (before h t) ≤ _
    rw [h4]
    linarith

end Guarantee

/-! ## §3. All speeds at once -/

section AllSpeeds

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Steps `1 / 8, 1 / 16, …`, down to `1 / 2 ^ (m + 3)`. -/
def halving (m : ℕ) (j : Fin (m + 1)) : ℚ := (1 / 2) ^ (j.1 + 3)

/-- Starting wealths `1 / 2, 1 / 4, …`: slower trackers start with less. -/
def headStart (m : ℕ) (j : Fin (m + 1)) : ℕ := j.1 + 1

theorem headStart_sum_le (m : ℕ) : ∑ j, (1 / 2 : ℚ) ^ headStart m j ≤ 1 := by
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℚ) ^ (j + 1) = 1 - (1 / 2) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  simp only [headStart]
  rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℚ) ^ (j + 1)), h]
  linarith [show (0 : ℚ) ≤ (1 / 2) ^ (m + 1) by positivity]

/-- **Every Speed at Once**: forecast by the market of trackers with steps `1 / 8, 1 / 16, …`,
without any knowledge of how fast values change. With probability at least `1 - ∑ i, (1 / 2) ^ ℓ i`,
the following holds for all questions `i` and all `ε` together. If the value of question `i` moves
at most `2 * ε ^ 3 / (3 * gain i ^ 2)` between consecutive askings, then the squared errors of its
forecasts add up to at most `ε ^ 2 * n`, plus a term that does not depend on the number `n` of
askings.

The speed `speed_limit` allows a tracker that is told `ε` in advance is `ε ^ 3 / gain i ^ 2`. The
condition `gain i ≤ 20 * 2 ^ m * ε ^ 2` says that the slowest tracker is slow enough for `ε`. -/
theorem follows_every_speed {q : (t : ℕ) → (Fin t → Bool) → ι} {gain α : ι → ℚ} (m : ℕ)
    {val : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hg : ∀ i, 1 ≤ gain i) (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q val val α Y) (hval : ∀ t h₀, 0 ≤ val t h₀ ∧ val t h₀ ≤ 1) (ℓ : ι → ℕ)
    (T : ℕ) :
    let F := quote q gain (halving m) (headStart m)
    let good := orderly q gain (halving m) (headStart m) val ℓ T
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ good, law (fun t h₀ => Y t h₀ (F t h₀)) T h ∧
    ∀ h ∈ good, ∀ i (ε : ℚ), 0 < ε → 10 * ε ^ 2 ≤ gain i → gain i ≤ 20 * 2 ^ m * ε ^ 2 →
      (∀ t ∈ rounds (one q) i T h,
        shift q val val t (before h t) ≤ 2 * ε ^ 3 / (3 * gain i ^ 2)) →
      ∑ t ∈ rounds (one q) i T h, (F t (before h t) - val t (before h t)) ^ 2 ≤
        ε ^ 2 * asked (one q) i T h + 4 * gain i ^ 2 / (15 * ε ^ 2) +
          5 / 2 * gain i ^ 2 * (ℓ i + 5 / 2 * Nat.log 2 ⌈gain i / (5 * ε ^ 2)⌉₊) := by
  intro F good
  have hhalf : ∀ j : Fin (m + 1), 0 < halving m j ∧ halving m j ≤ 1 / 8 := fun j => by
    refine ⟨by unfold halving; positivity, ?_⟩
    rw [halving, pow_add]
    have := pow_le_one₀ (n := j.1) (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num)
    linarith
  obtain ⟨hprob, hgood⟩ := market_error_le hhalf (headStart_sum_le m) hg hα hY hanch hval ℓ T
  refine ⟨hprob, fun h hh i ε hε hfast hslow hmove => ?_⟩
  have hg0 : 0 < gain i := by linarith [hg i]
  have hε2 : 0 < ε ^ 2 := by positivity
  -- The slowest tracker whose step is at least `5 / 4 * ε ^ 2 / gain i`.
  obtain ⟨j, hlow, hhigh⟩ : ∃ j : Fin (m + 1), 5 / 4 * ε ^ 2 ≤ halving m j * gain i ∧
      halving m j * gain i ≤ 5 / 2 * ε ^ 2 := by
    by_contra hcon
    push Not at hcon
    have key : ∀ j, (hj : j < m + 1) → 5 / 4 * ε ^ 2 ≤ halving m ⟨j, hj⟩ * gain i := fun j => by
      induction j with
      | zero =>
        intro _
        simp only [halving]
        norm_num
        linarith
      | succ j ih =>
        intro hj
        have h1 := hcon ⟨j, by omega⟩ (ih (by omega))
        have h2 : halving m ⟨j + 1, hj⟩ = halving m ⟨j, by omega⟩ / 2 := by
          simp only [halving]
          rw [show j + 1 + 3 = j + 3 + 1 by ring, pow_succ]
          ring
        rw [h2]
        linarith
    have h1 := hcon ⟨m, by omega⟩ (key m (by omega))
    have h2 : halving m ⟨m, by omega⟩ * 2 ^ m = 1 / 8 := by
      simp only [halving]
      rw [pow_add, mul_right_comm, ← mul_pow]
      norm_num
    have h3 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℚ) < 2 ^ m)
    nlinarith
  refine (hgood h hh i j).trans ?_
  set a := halving m j with ha
  have ha0 : 0 < a := (hhalf j).1
  set y := a * gain i with hy
  have hy0 : 0 < y := by positivity
  set n : ℚ := (asked (one q) i T h : ℚ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hfee : ∑ t ∈ rounds (one q) i T h, fee a (gain i) (shift q val val t (before h t)) ≤
      n * (20 / 27 * ε ^ 6 / y ^ 2) := by
    rw [hn, ← card_rounds, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t ht => (min_le_right _ _).trans ?_
    have h1 : gain i * shift q val val t (before h t) / a ≤ 2 / 3 * ε ^ 3 / y := by
      rw [div_le_div_iff₀ ha0 hy0]
      calc _ ≤ gain i * (2 * ε ^ 3 / (3 * gain i ^ 2)) * y := by
            gcongr
            exact hmove t ht
        _ = _ := by
            rw [hy]
            field_simp
    have h2 := pow_le_pow_left₀
      (div_nonneg (mul_nonneg hg0.le (shift_nonneg q val val t (before h t))) ha0.le) h1 2
    calc _ ≤ 5 / 3 * (2 / 3 * ε ^ 3 / y) ^ 2 := by linarith
      _ = _ := by
          field_simp
          ring
  have hmain : y / 3 + 20 / 27 * ε ^ 6 / y ^ 2 ≤ ε ^ 2 := by
    obtain ⟨z, hz⟩ : ∃ z, y = z * ε ^ 2 := ⟨y / ε ^ 2, by field_simp⟩
    have hz1 : 5 / 4 ≤ z := by
      rw [hz] at hlow
      exact le_of_mul_le_mul_right hlow hε2
    have hz2 : z ≤ 5 / 2 := by
      rw [hz] at hhigh
      exact le_of_mul_le_mul_right hhigh hε2
    have hz0 : 0 < z := by linarith
    have h1 : 20 / 27 * ε ^ 6 / y ^ 2 = 20 / (27 * z ^ 2) * ε ^ 2 := by
      rw [hz]
      field_simp
    have h2 : z / 3 + 20 / (27 * z ^ 2) ≤ 1 := by
      rw [div_add_div _ _ (by norm_num) (by positivity), div_le_one (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hz2)) hz0.le,
        mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hz2)]
    rw [h1, hz]
    nlinarith
  have hstart : gain i / (3 * a) ≤ 4 * gain i ^ 2 / (15 * ε ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hbit : (headStart m j : ℚ) ≤ Nat.log 2 ⌈gain i / (5 * ε ^ 2)⌉₊ := by
    have h1 : (2 : ℚ) ^ headStart m j ≤ gain i / (5 * ε ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : a * 2 ^ headStart m j = 1 / 4 := by
        rw [ha, halving, headStart, show j.1 + 3 = j.1 + 1 + 2 by ring, pow_add, mul_right_comm,
          ← mul_pow]
        norm_num
      have h3 := mul_le_mul_of_nonneg_right hlow (by positivity : (0 : ℚ) ≤ 2 ^ headStart m j)
      nlinarith
    have h2 : 2 ^ headStart m j ≤ ⌈gain i / (5 * ε ^ 2)⌉₊ := by
      exact_mod_cast h1.trans (Nat.le_ceil _)
    exact_mod_cast Nat.le_log_of_pow_le one_lt_two h2
  have h1 := mul_le_mul_of_nonneg_left hmain hn0
  have h2 := mul_le_mul_of_nonneg_left hbit (by positivity : 0 ≤ 25 / 4 * gain i ^ 2)
  linarith

end AllSpeeds

end Rati.Values.TrackerMarket
