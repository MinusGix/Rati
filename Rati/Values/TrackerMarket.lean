/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.DriftingValues

/-!
# Following Values Whose Speed Is Unknown and Changes

`DriftingValues` follows a changing value by moving a fixed fraction towards each answer. The best
fraction depends on how fast the value changes. Nobody may know that, and it may itself change: a
long calm, then a busy time. Here many trackers with different fractions run side by side and trade
with each other. Each one starts with some wealth. The forecast is the average of their estimates,
weighted by wealth. When an answer arrives, each tracker bets on the surprise, with a stake
proportional to its wealth and to its disagreement with the forecast. Afterwards a small share of
all wealth is handed out again, so that nobody becomes too poor to come back.

## Results

* **`wealth_conserved`**: what some trackers win others lose, exactly, and the sharing only moves
  wealth around. So all trackers together always hold what they held at the start.
* **`purse_le_wealth`**: with the share `1 / (n + 2) ^ 2` after asking number `n`, each tracker
  always holds at least what a virtual tracker would hold that copies it but starts betting at
  asking `m` with a fraction `1 / ((m + 1) * (m + 2))` of its starting wealth. These fractions add
  up to `1`.
* **`stretch_error_le`**: so for every stretch of a question's askings, and every tracker, the
  squared errors of the forecasts have about the bound that `tracking_error_le` gives for that
  tracker, plus a constant for each bit it takes to name the tracker and the start of the stretch.
  All stretches, trackers and questions are covered at once, with one failure probability.
* **`follows_changing_speeds`**: with steps `1 / 8, 1 / 16, …` one method follows every value to
  within about `ε` during every stretch in which it moves at most `2 * ε ^ 3 / (3 * gain ^ 2)`
  between consecutive askings. The method is told neither `ε`, nor the speed, nor when the speed
  changes.

`CalmThenChange` shows that the sharing is needed.

The argument for a stretch has two parts. A tracker that knows better than the forecast wins from
it, and its winnings are bounded. A tracker with a suitable step does know better unless the
forecast is already good. `DriftingValues.exp_round_le` adds the two up for one round.

## What is not covered

* Values are single numbers here, while `tracking_error_le` also covers intervals.
* As in `tracking_error_le`, the bound is on the sum of a question's squared errors.
* Each stretch pays for its start, of the order of `gain ^ 2 / ε ^ 2`. So a stretch has to be long
  before its own speed sets the accuracy. The constants in this part are not tight.
-/

namespace Rati.Values.TrackerMarket

open scoped BigOperators
open Rati.LogicalInduction.AdaptiveBanditOmniprediction Rati.LogicalInduction.BanditDefensiveLI
open Rati.LogicalInduction.PerformativeOmniprediction
open Rati.Values.RareQuestions Rati.Values.RunningAverage Rati.Values.DriftingValues

/-! ## §1. The market -/

section Market

variable {J : Type*} [Fintype J]

/-- What each tracker holds: its estimate and its wealth. -/
abbrev Holdings (J : Type*) := J → ℚ × ℚ

/-- The forecast of the market: the average of the estimates, weighted by wealth. -/
def price (s : Holdings J) : ℚ := (∑ j, (s j).2 * (s j).1) / ∑ j, (s j).2

/-- The bet of tracker `j` on the surprise `b - p`, where `p` is the forecast, as a share of its
wealth. The stake is proportional to its disagreement with the forecast. -/
def bet (g : ℚ) (s : Holdings J) (b : ℚ) (j : J) : ℚ :=
  ((s j).1 - price s) * (b - price s) / (2 * g)

/-- The estimate of tracker `j` after the answer `b`. It moves towards the answer by `step j` times
the surprise, and back towards the forecast by `step j / g` times its disagreement. Estimates are
kept in the unit interval. -/
def moved (g : ℚ) (step : J → ℚ) (s : Holdings J) (b : ℚ) (j : J) : ℚ :=
  max 0 (min 1 ((s j).1 + step j * (b - price s) - step j / g * ((s j).1 - price s)))

/-- One answer `b`, for a question with gain `g`. All trackers bet and move their estimates. Then a
share `tax` of all wealth is collected and handed out again in proportion to the starting wealths
`(1 / 2) ^ bits j`. -/
def trade (g : ℚ) (step : J → ℚ) (bits : J → ℕ) (tax : ℚ) (s : Holdings J) (b : ℚ) : Holdings J :=
  fun j => (moved g step s b j,
    (1 - tax) * ((s j).2 * (1 + bet g s b j)) + tax * (1 / 2) ^ bits j)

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
theorem abs_bet_le {s : Holdings J} (hs : Sound s) {g b : ℚ} (hg : 1 ≤ g) (hb : 0 ≤ b ∧ b ≤ 1)
    (j : J) : |bet g s b j| ≤ 1 / 2 := by
  have hp := price_in_unit hs
  have h1 : |(s j).1 - price s| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hs j).1.1], by linarith [(hs j).1.2]⟩
  have h2 : |b - price s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [bet, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 2 * g),
    div_le_div_iff₀ (by linarith) two_pos]
  have h3 := mul_le_of_le_one_right (abs_nonneg ((s j).1 - price s)) h2
  linarith

theorem Sound.trade {s : Holdings J} (hs : Sound s) {g b tax : ℚ} (hg : 1 ≤ g)
    (hb : 0 ≤ b ∧ b ≤ 1) (htax : 0 ≤ tax ∧ tax < 1) (step : J → ℚ) (bits : J → ℕ) :
    Sound (trade g step bits tax s b) := fun j => by
  refine ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  have h1 : 0 < (s j).2 * (1 + bet g s b j) :=
    mul_pos (hs j).2 (by linarith [(abs_le.mp (abs_bet_le hs hg hb j)).1])
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h1) (mul_nonneg htax.1 (by positivity))

/-- **Bets Cancel**: the disagreements with the forecast, weighted by wealth, add up to zero, so
what some trackers win others lose. -/
theorem bets_cancel {s : Holdings J} (hs : Sound s) (g b : ℚ) :
    ∑ j, (s j).2 * (1 + bet g s b j) = ∑ j, (s j).2 := by
  have h : ∑ j, (s j).2 * ((s j).1 - price s) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [price, mul_div_cancel₀ _ (wealth_pos hs).ne', sub_self]
  calc _ = ∑ j, ((s j).2 + (b - price s) / (2 * g) * ((s j).2 * ((s j).1 - price s))) :=
        Finset.sum_congr rfl fun j _ => by
          rw [bet]
          ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, add_zero]

variable {ι : Type*} [DecidableEq ι]

/-- A separate market for each question. Every tracker starts at the estimate `1 / 2`, and tracker
`j` starts with wealth `(1 / 2) ^ bits j`. After the asking number `n` of a question, counted from
`0`, the share `tax n` of the wealth in its market is handed out again. -/
def market (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (tax : ℕ → ℚ) : (t : ℕ) → (Fin t → Bool) → ι → Holdings J
  | 0, _ => fun _ j => (1 / 2, (1 / 2) ^ bits j)
  | t + 1, h =>
    let M := market q gain step bits tax t (Fin.init h)
    fun i => if i = q t (Fin.init h) then
      trade (gain i) step bits (tax (asked (one q) i t (Fin.init h))) (M i)
        (boolToRat (h (Fin.last t))) else M i

/-- The forecast is the price in the market of the question being asked. -/
def quote (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (tax : ℕ → ℚ) (t : ℕ) (h : Fin t → Bool) : ℚ :=
  price (market q gain step bits tax t h (q t h))

omit [Nonempty J] in
theorem market_snoc (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (tax : ℕ → ℚ) (t : ℕ) (h₀ : Fin t → Bool) (b : Bool) (i : ι) :
    market q gain step bits tax (t + 1) (Fin.snoc h₀ b) i = if i = q t h₀ then
      trade (gain i) step bits (tax (asked (one q) i t h₀)) (market q gain step bits tax t h₀ i)
        (boolToRat b) else market q gain step bits tax t h₀ i := by
  conv_lhs => unfold market
  simp only [Fin.init_snoc, Fin.snoc_last]

theorem market_sound (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) {tax : ℕ → ℚ} (htax : ∀ n, 0 ≤ tax n ∧ tax n < 1) (t : ℕ)
    (h : Fin t → Bool) (i : ι) : Sound (market q gain step bits tax t h i) := by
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
    · exact (ih h₀).trade (hg i) (boolToRat_in_unit b) (htax _) step bits
    · exact ih h₀

/-- **Wealth Is Conserved**: however long the market runs and whatever the answers are, all trackers
together hold what they held at the start. -/
theorem wealth_conserved (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) {tax : ℕ → ℚ} (htax : ∀ n, 0 ≤ tax n ∧ tax n < 1) (t : ℕ)
    (h : Fin t → Bool) (i : ι) :
    ∑ j, (market q gain step bits tax t h i j).2 = ∑ j, (1 / 2) ^ bits j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [market_snoc]
    split_ifs
    · simp only [trade, Finset.sum_add_distrib, ← Finset.mul_sum,
        bets_cancel (market_sound q hg step bits htax t h₀ i), ih h₀]
      ring
    · exact ih h₀

theorem wealth_le (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) {tax : ℕ → ℚ} (htax : ∀ n, 0 ≤ tax n ∧ tax n < 1) (t : ℕ)
    (h : Fin t → Bool) (i : ι) (j : J) :
    (market q gain step bits tax t h i j).2 ≤ ∑ j, (1 / 2) ^ bits j := by
  rw [← wealth_conserved q hg step bits htax t h i]
  exact Finset.single_le_sum (f := fun j => (market q gain step bits tax t h i j).2)
    (fun j _ => (market_sound q hg step bits htax t h i j).2.le) (Finset.mem_univ j)

omit [Nonempty J] in
theorem market_of_not_asked (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (tax : ℕ → ℚ) {i : ι} {T : ℕ} {h : Fin T → Bool}
    (h0 : asked (one q) i T h = 0) (j : J) :
    market q gain step bits tax T h i j = (1 / 2, (1 / 2) ^ bits j) := by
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

end Market

/-! ## §2. One round for one tracker -/

section Round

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

/-- What a move of the value by `w` costs, compared with the tracker with step `a`. That tracker
follows a value that moves by `w` per asking at a distance of about `r = g * w / a`. -/
def fee (a g w : ℚ) : ℚ := min (8 / 3 * (g * w / a)) (5 / 3 * (g * w / a) ^ 2)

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

variable {J : Type*} [Fintype J] [Nonempty J]

/-- One bet of tracker `j`, for a value `u`. The exponent pays the tracker for a lower squared error
and charges it for its winnings. On average it falls by what the errors of the forecast and of the
tracker were before the answer, up to noise. -/
private theorem bet_round {s : Holdings J} (hs : Sound s) {g α u ρ : ℚ} {step : J → ℚ} {j : J}
    (hg : 1 ≤ g) (ha : 0 < step j ∧ step j ≤ 1 / 8) (hα : 1 / g ≤ 1 - α ∧ 1 - α ≤ 2)
    (hu : 0 ≤ u ∧ u ≤ 1) (hρ : ρ = (1 - α) * u + α * price s) (hρ1 : 0 ≤ ρ ∧ ρ ≤ 1) {V : ℚ}
    (hV : 0 < V) (K : ℚ) {Ψ : Bool → ℝ}
    (hΨ : ∀ b, Ψ b = ((K + 2 / (5 * g ^ 2) * (g / step j * (moved g step s (boolToRat b) j - u) ^ 2)
      : ℚ) : ℝ) - 8 / 5 * Real.log (V * (1 + bet g s (boolToRat b) j) : ℚ)) :
    (ρ : ℝ) * Real.exp (Ψ true) + (1 - ρ) * Real.exp (Ψ false) ≤
      Real.exp (((K + 2 / (5 * g ^ 2) * (g / step j * ((s j).1 - u) ^ 2 -
        3 / 4 * (price s - u) ^ 2 - 4 / 5 * ((s j).1 - u) ^ 2 + step j * g / 4) : ℚ) : ℝ) -
          8 / 5 * Real.log (V : ℚ)) := by
  obtain ⟨ha0, ha1⟩ := ha
  have hg0 : 0 < g := by linarith
  have hp := price_in_unit hs
  set p := price s with hpdef
  set x := (s j).1 with hx
  set δ := 1 - α with hδ
  have hδ1 : 1 ≤ g * δ := by
    have := mul_le_mul_of_nonneg_left hα.1 hg0.le
    rwa [mul_one_div_cancel hg0.ne'] at this
  have hδ2 : g * δ ≤ 2 * g := by nlinarith [hα.2]
  set A := u - p with hA
  set B := x - u with hB
  set β := step j / g with hβ
  have hβ0 : 0 < β := by positivity
  have hβg : β * g = step j := div_mul_cancel₀ _ hg0.ne'
  set c : ℚ := 2 / (5 * g ^ 2) with hc
  have hc0 : 0 < c := by positivity
  set W : ℚ → ℚ := fun b => 2 * g * A * (b - p) - A ^ 2 + B ^ 2 -
    β * (g * (b - p) - (A + B)) ^ 2 with hW
  -- What the bet on answer `b` brings.
  set G : ℚ → ℚ := fun b => 2 * g * (x - p) * (b - p) - (x - p) ^ 2 with hG
  have hest : ∀ b, g / step j * (moved g step s b j - u) ^ 2 ≤
      g / step j * B ^ 2 - W b + G b := fun b => by
    have h1 := clamp_sq_le hu (x + step j * (b - p) - step j / g * (x - p))
    refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ g / step j)).trans (le_of_eq ?_)
    simp only [hW, hG, hA, hB, hβ]
    field_simp
    ring
  have hwin : ∀ b, 0 ≤ b ∧ b ≤ 1 → Real.log (V : ℚ) + 5 / 8 * (c * G b : ℚ) ≤
      Real.log (V * (1 + bet g s b j) : ℚ) := fun b hb => by
    set z := bet g s b j with hz
    have hz1 : |(z : ℝ)| ≤ 1 / 2 := by
      have h : ((|z| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr (abs_bet_le hs hg hb j)
      rw [Rat.cast_abs] at h
      refine h.trans (le_of_eq (by norm_num))
    have hpos : (0 : ℝ) < (V : ℚ) := by exact_mod_cast hV
    have hpos' : (0 : ℝ) < 1 + z := by linarith [(abs_le.mp hz1).1]
    rw [show ((V * (1 + z) : ℚ) : ℝ) = (V : ℚ) * (1 + (z : ℝ)) by push_cast; ring,
      Real.log_mul hpos.ne' hpos'.ne']
    refine add_le_add_right (le_trans ?_ (log_ge hz1)) _
    have h1 : 5 / 8 * (c * G b) ≤ z - z ^ 2 := by
      have h2 : (b - p) ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2, hp.1, hp.2]
      have h3 : z - z ^ 2 - 5 / 8 * (c * G b) =
          (x - p) ^ 2 * (1 - (b - p) ^ 2) / (4 * g ^ 2) := by
        rw [hz, bet, ← hpdef, ← hx]
        simp only [hG, hc]
        field_simp
        ring
      have h4 : 0 ≤ (x - p) ^ 2 * (1 - (b - p) ^ 2) / (4 * g ^ 2) :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
      linarith
    have := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at this ⊢
    exact this
  set K' : ℝ := ((K + c * (g / step j * B ^ 2) : ℚ) : ℝ) - 8 / 5 * Real.log (V : ℚ) with hK'
  have hbound : ∀ b, Ψ b ≤ K' - (c * W (boolToRat b) : ℚ) := fun b => by
    have h1 := (Rat.cast_le (K := ℝ)).mpr
      (mul_le_mul_of_nonneg_left (hest (boolToRat b)) hc0.le)
    have h2 := hwin (boolToRat b) (boolToRat_in_unit b)
    rw [hΨ, hK']
    push_cast at h1 h2 ⊢
    linarith
  have hround := exp_round_le (g := g) (β := β) (κ := g * δ) (A := A) (B := B)
    (p := p) (ρ := ρ) (by exact_mod_cast hβ0) (by
      have := (Rat.cast_le (K := ℝ)).mpr (hβg.le.trans ha1)
      push_cast at this
      exact this) (by exact_mod_cast hg) ⟨by exact_mod_cast hδ1, by exact_mod_cast hδ2⟩
    ⟨by exact_mod_cast hρ1.1, by exact_mod_cast hρ1.2⟩ (by
      have h1 : ρ - p = g * δ * A / g := by
        rw [hρ, hA]
        field_simp
        ring
      exact_mod_cast h1) K'
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (Rat.cast_nonneg.mpr hρ1.1)) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by exact_mod_cast sub_nonneg.mpr hρ1.2))) (hround.trans (le_of_eq (congrArg Real.exp ?_)))
  · have := hbound true
    simp only [boolToRat, ↓reduceIte, hW, hc] at this ⊢
    push_cast at this ⊢
    exact this
  · have := hbound false
    simp only [boolToRat, Bool.false_eq_true, ↓reduceIte, hW, hc] at this ⊢
    push_cast at this ⊢
    exact this
  · have h1 : β * g ^ 2 = step j * g := by rw [pow_two, ← mul_assoc, hβg]
    have h2 : (β : ℝ) * (g : ℝ) ^ 2 = step j * g := by exact_mod_cast h1
    have h3 : (p : ℝ) - u = -A := by
      rw [hA]
      push_cast
      ring
    rw [h2, hK', hc]
    push_cast
    rw [h3]
    ring

end Round

/-! ## §3. A virtual tracker for every starting point -/

section Sharing

/-- The share of wealth handed out again after asking number `n`. -/
def sharing (n : ℕ) : ℚ := 1 / (n + 2) ^ 2

theorem sharing_bounds (n : ℕ) : 0 ≤ sharing n ∧ sharing n < 1 := by
  refine ⟨by unfold sharing; positivity, ?_⟩
  rw [sharing, div_lt_one (by positivity)]
  have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Bits it takes to name the starting point `m`. -/
def dateBits (m : ℕ) : ℕ := Nat.clog 2 ((m + 1) * (m + 2))

theorem dateBits_ge (m : ℕ) : ((m : ℚ) + 1) * (m + 2) ≤ 2 ^ dateBits m := by
  exact_mod_cast Nat.le_pow_clog one_lt_two ((m + 1) * (m + 2))

theorem dateBits_sum_le (M : ℕ) : ∑ m ∈ Finset.range M, (1 / 2 : ℚ) ^ dateBits m ≤ 1 := by
  have h : ∀ M : ℕ, ∑ m ∈ Finset.range M, 1 / (((m : ℚ) + 1) * (m + 2)) = 1 - 1 / (M + 1) :=
    fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  calc _ ≤ ∑ m ∈ Finset.range M, 1 / (((m : ℚ) + 1) * (m + 2)) :=
        Finset.sum_le_sum fun m _ => by
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity) (dateBits_ge m)
    _ ≤ 1 := by
        rw [h]
        have : (0 : ℚ) ≤ 1 / (M + 1) := by positivity
        linarith

variable {J : Type*} [Fintype J] {ι : Type*} [DecidableEq ι]

/-- Wealth of a virtual tracker that follows `j` and starts betting at asking number `m`. -/
def purse (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ) (i : ι)
    (j : J) (m : ℕ) : (t : ℕ) → (Fin t → Bool) → ℚ
  | 0, _ => (1 / 2) ^ bits j / ((m + 1) * (m + 2))
  | t + 1, h =>
    let s := market q gain step bits sharing t (Fin.init h) i
    purse q gain step bits i j m t (Fin.init h) *
      if i = q t (Fin.init h) ∧ m ≤ asked (one q) i t (Fin.init h) then
        1 + bet (gain i) s (boolToRat (h (Fin.last t))) j else 1

theorem purse_snoc (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (i : ι) (j : J) (m t : ℕ) (h₀ : Fin t → Bool) (b : Bool) :
    purse q gain step bits i j m (t + 1) (Fin.snoc h₀ b) = purse q gain step bits i j m t h₀ *
      if i = q t h₀ ∧ m ≤ asked (one q) i t h₀ then
        1 + bet (gain i) (market q gain step bits sharing t h₀ i) (boolToRat b) j else 1 := by
  conv_lhs => unfold purse
  simp only [Fin.init_snoc, Fin.snoc_last]

variable [Nonempty J]

theorem purse_pos (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) (i : ι) (j : J) (m t : ℕ) (h : Fin t → Bool) :
    0 < purse q gain step bits i j m t h := by
  induction t with
  | zero =>
    simp only [purse]
    positivity
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [purse_snoc]
    refine mul_pos (ih h₀) ?_
    split_ifs
    · linarith [(abs_le.mp (abs_bet_le (market_sound q hg step bits sharing_bounds t h₀ i) (hg i)
        (boolToRat_in_unit b) j)).1]
    · exact one_pos

/-- **The Virtual Trackers Fit into the Real Ones**: after `n` askings tracker `j` holds at least
the wealth of each virtual tracker that follows it, times `(n + 2) / (n + 1)`. -/
theorem purse_le_wealth (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) (i : ι) (j : J) (m t : ℕ) (h : Fin t → Bool) :
    let n := asked (one q) i t h
    let w := (market q gain step bits sharing t h i j).2
    (1 / 2) ^ bits j / ((n : ℚ) + 1) ^ 2 ≤ w ∧
      (n < m → purse q gain step bits i j m t h = (1 / 2) ^ bits j / ((m + 1) * (m + 2))) ∧
        (m ≤ n → ((n : ℚ) + 2) / (n + 1) * purse q gain step bits i j m t h ≤ w) := by
  induction t with
  | zero =>
    refine ⟨by simp [asked, market], fun _ => rfl, fun hm => ?_⟩
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    simp only [asked, market, purse]
    norm_num
    linarith
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    intro n w
    obtain ⟨hfloor, hbefore, hafter⟩ := ih h₀
    by_cases hq : i = q t h₀
    · set n₀ := asked (one q) i t h₀ with hn₀
      have hn : n = n₀ + 1 := by
        simp only [n]
        rw [asked_snoc, ite_eq_left (Finset.mem_singleton.mpr hq)]
      set s := market q gain step bits sharing t h₀ i with hs
      have hsound : Sound s := market_sound q hg step bits sharing_bounds t h₀ i
      set π : ℚ := (1 / 2) ^ bits j with hπ
      have hπ0 : 0 < π := by positivity
      have hz : 0 < 1 + bet (gain i) s (boolToRat b) j := by
        linarith [(abs_le.mp (abs_bet_le hsound (hg i) (boolToRat_in_unit b) j)).1]
      have hw : w = (1 - sharing n₀) * ((s j).2 * (1 + bet (gain i) s (boolToRat b) j)) +
          sharing n₀ * π := by
        simp only [w]
        rw [market_snoc, ite_eq_left hq]
        rfl
      have hkeep : 0 < 1 - sharing n₀ := by linarith [(sharing_bounds n₀).2]
      have hwin : 0 < (s j).2 * (1 + bet (gain i) s (boolToRat b) j) := mul_pos (hsound j).2 hz
      have hfloor' : π / ((n : ℚ) + 1) ^ 2 ≤ w := by
        rw [hw, hn, sharing]
        push_cast
        have h1 : π / ((n₀ : ℚ) + 1 + 1) ^ 2 = 1 / ((n₀ : ℚ) + 2) ^ 2 * π := by
          rw [show (n₀ : ℚ) + 1 + 1 = n₀ + 2 by ring]
          ring
        rw [h1]
        have := mul_nonneg hkeep.le hwin.le
        rw [sharing] at this
        linarith
      refine ⟨hfloor', fun hlt => ?_, fun hle => ?_⟩
      · rw [purse_snoc, ite_eq_right (by omega), mul_one]
        exact hbefore (by omega)
      · rcases Nat.lt_or_ge n₀ m with hm | hm
        · -- The virtual tracker starts with the next asking.
          obtain rfl : m = n := by omega
          have h1 : purse q gain step bits i j n (t + 1) (Fin.snoc h₀ b) =
              π / (((n : ℚ) + 1) * (n + 2)) := by
            rw [purse_snoc, ite_eq_right (by omega), mul_one]
            exact hbefore hm
          rw [h1]
          refine le_trans (le_of_eq ?_) hfloor'
          field_simp
        · have h1 := hafter hm
          rw [purse_snoc, ite_eq_left ⟨hq, hm⟩, hw, hn]
          set P := purse q gain step bits i j m t h₀
          have h2 : (((n₀ + 1 : ℕ) : ℚ) + 2) / ((n₀ + 1 : ℕ) + 1) =
              (1 - sharing n₀) * (((n₀ : ℚ) + 2) / (n₀ + 1)) := by
            rw [sharing]
            push_cast
            field_simp
            ring
          have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hz.le) hkeep.le
          have h4 : 0 ≤ sharing n₀ * π := mul_nonneg (sharing_bounds n₀).1 hπ0.le
          rw [h2]
          calc _ = (1 - sharing n₀) * (((n₀ : ℚ) + 2) / (n₀ + 1) * P *
                (1 + bet (gain i) s (boolToRat b) j)) := by ring
            _ ≤ (1 - sharing n₀) * ((s j).2 * (1 + bet (gain i) s (boolToRat b) j)) := h3
            _ ≤ _ := le_add_of_nonneg_right h4
    · have hne : i ∉ one q t h₀ := fun h => hq (Finset.mem_singleton.mp h)
      have hn : n = asked (one q) i t h₀ := by
        simp only [n]
        rw [asked_snoc, ite_eq_right hne, add_zero]
      have hw : w = (market q gain step bits sharing t h₀ i j).2 := by
        simp only [w]
        rw [market_snoc, ite_eq_right hq]
      rw [purse_snoc, ite_eq_right (fun h => hq h.1), mul_one, hn, hw]
      exact ⟨hfloor, hbefore, hafter⟩

theorem purse_le_one (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) {bits : J → ℕ} (hbits : ∑ j, (1 / 2 : ℚ) ^ bits j ≤ 1) (i : ι) (j : J)
    (m t : ℕ) (h : Fin t → Bool) : purse q gain step bits i j m t h ≤ 1 := by
  obtain ⟨-, hbefore, hafter⟩ := purse_le_wealth q hg step bits i j m t h
  rcases Nat.lt_or_ge (asked (one q) i t h) m with hm | hm
  · rw [hbefore hm]
    have h1 : (1 / 2 : ℚ) ^ bits j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [div_le_one (by positivity)]
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    nlinarith
  · set n := asked (one q) i t h
    have hP := purse_pos q hg step bits i j m t h
    have h1 : 1 ≤ ((n : ℚ) + 2) / (n + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc _ ≤ ((n : ℚ) + 2) / (n + 1) * purse q gain step bits i j m t h :=
          le_mul_of_one_le_left hP.le h1
      _ ≤ _ := hafter hm
      _ ≤ _ := (wealth_le q hg step bits sharing_bounds t h i j).trans hbits

end Sharing

/-! ## §4. Every stretch of askings has its own guarantee -/

section Guarantee

variable {ι : Type*} [DecidableEq ι]

/-- The askings of question `i` from number `m` on, counted from `0`, among the rounds before `e`.
-/
def window (q : (t : ℕ) → (Fin t → Bool) → ι) (i : ι) (m e : ℕ) {T : ℕ} (h : Fin T → Bool) :
    Finset (Fin T) :=
  (rounds (one q) i T h).filter fun t => m ≤ asked (one q) i t (before h t) ∧ t.1 < e

/-- Sum of `f` over the askings of question `i` from number `m` on. -/
private def later (q : (t : ℕ) → (Fin t → Bool) → ι) (i : ι) (m : ℕ)
    (f : (t : ℕ) → (Fin t → Bool) → ℚ) (T : ℕ) (h : Fin T → Bool) : ℚ :=
  total (one q) i (fun t h₀ _ => if m ≤ asked (one q) i t h₀ then f t h₀ else 0) T h

private theorem later_prefix (q : (t : ℕ) → (Fin t → Bool) → ι) (i : ι) (m : ℕ)
    (f : (t : ℕ) → (Fin t → Bool) → ℚ) {T e : ℕ} (he : e ≤ T) (h : Fin T → Bool) :
    later q i m f e (pathPrefix he h) = ∑ t ∈ window q i m e h, f t (before h t) := by
  rw [later, total_eq_sum_rounds, ← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ => Fin.castLE he t) (fun t ht => ?_) (fun _ _ _ _ h => ?_)
    (fun t ht => ?_) fun _ _ => rfl
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp h1).2⟩, h2, t.2⟩
  · exact Fin.castLE_injective he h
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ht
    exact ⟨⟨t.1, h3⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp h1).2⟩, h2⟩, rfl⟩

variable {J : Type*} [Fintype J]

/-- Squared error of the round's forecast. -/
def sqError (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (val : (t : ℕ) → (Fin t → Bool) → ℚ) (t : ℕ) (h₀ : Fin t → Bool) : ℚ :=
  (quote q gain step bits sharing t h₀ - val t h₀) ^ 2

/-- Squared error of tracker `j` at asking number `m` of question `i`. -/
def entry (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (val : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (j : J) (m : ℕ) : (T : ℕ) → (Fin T → Bool) → ℚ :=
  total (one q) i fun t h₀ _ => if asked (one q) i t h₀ = m then
    ((market q gain step bits sharing t h₀ i j).1 - val t h₀) ^ 2 else 0

/-- Errors of the forecasts for question `i` from asking number `m` on, and the present error of
tracker `j`, less an allowance for its error at the start, for the moves of the value and for
noise. -/
private def debt (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (val : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (j : J) (m T : ℕ) (h : Fin T → Bool) : ℚ :=
  2 / (5 * gain i ^ 2) * (3 / 4 * later q i m (sqError q gain step bits val) T h -
    3 / 4 * later q i (m + 1) (fun t h₀ => fee (step j) (gain i) (shift q val val t h₀)) T h -
      step j * gain i / 4 * later q i m (fun _ _ => 1) T h -
        gain i / step j * entry q gain step bits val i j m T h +
          gain i / step j * if asked (one q) i T h ≤ m then 0 else
            ((market q gain step bits sharing T h i j).1 - lastSeen q val T h i) ^ 2)

/-- What the exponential argument controls: `debt`, less what the virtual tracker has won. -/
private noncomputable def balance (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (val : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (j : J) (m T : ℕ)
    (h : Fin T → Bool) : ℝ :=
  debt q gain step bits val i j m T h - 8 / 5 * (Real.log (purse q gain step bits i j m T h : ℚ) -
    Real.log ((1 / 2) ^ bits j / ((m + 1) * (m + 2)) : ℚ))

omit [Fintype J] in
private theorem last_error_le {a g B B' w : ℚ} {m n : ℕ} (ha : 0 < a) (hg : 0 < g) (hB : |B| ≤ 1)
    (hw : 0 ≤ w) (hm : m ≤ n) (hmove : m < n → |B - B'| ≤ w) :
    g / a * B ^ 2 ≤ g / a * (if n ≤ m then 0 else B' ^ 2) + g / a * (if n = m then B ^ 2 else 0) +
      (4 / 5 * B ^ 2 + 3 / 4 * if m + 1 ≤ n then fee a g w else 0) := by
  rcases hm.eq_or_lt with h0 | h0
  · subst h0
    simp only [le_refl, ↓reduceIte, add_le_iff_nonpos_right, Nat.not_succ_le_self]
    linarith [sq_nonneg B]
  · have h1 : ¬ n ≤ m := not_le.mpr h0
    have h2 : n ≠ m := h0.ne'
    have h3 : m + 1 ≤ n := h0
    simp only [h1, h2, h3, ↓reduceIte, mul_zero, add_zero]
    exact move_le ha hg hB hw (hmove h0)

/-- Rounds that do not count change nothing. -/
private theorem balance_skip (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (val : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (j : J) (m T : ℕ)
    (h₀ : Fin T → Bool) (b : Bool) (h : i = q T h₀ → asked (one q) i T h₀ < m) :
    balance q gain step bits val i j m (T + 1) (Fin.snoc h₀ b) =
      balance q gain step bits val i j m T h₀ := by
  by_cases hq : i = q T h₀
  · have hmem : i ∈ one q T h₀ := Finset.mem_singleton.mpr hq
    have hm := h hq
    have h1 : ¬ m ≤ asked (one q) i T h₀ := not_le.mpr hm
    have h2 : ¬ m + 1 ≤ asked (one q) i T h₀ := by omega
    have h3 : asked (one q) i T h₀ ≠ m := by omega
    have h4 : asked (one q) i T h₀ + 1 ≤ m := hm
    simp only [balance, debt, later, entry, asked_snoc, total_snoc, purse_snoc,
      ite_eq_left hmem, h1, h2, h3, h4, hm.le, and_false, ↓reduceIte, add_zero, mul_one]
  · have hne : i ∉ one q T h₀ := fun h => hq (Finset.mem_singleton.mp h)
    simp only [balance, debt, later, entry, asked_snoc, total_snoc, lastSeen_snoc, market_snoc,
      purse_snoc, ite_eq_right hne, add_zero, hq, false_and, ↓reduceIte, mul_one]

/-- A round that counts. -/
private theorem debt_next (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (val : (t : ℕ) → (Fin t → Bool) → ℚ) {i : ι} (j : J) {m T : ℕ}
    {h₀ : Fin T → Bool} (b : Bool) (hq : i = q T h₀) (hm : m ≤ asked (one q) i T h₀) :
    debt q gain step bits val i j m (T + 1) (Fin.snoc h₀ b) = 2 / (5 * gain i ^ 2) *
      (3 / 4 * (later q i m (sqError q gain step bits val) T h₀ +
          sqError q gain step bits val T h₀) -
        3 / 4 * (later q i (m + 1) (fun t h₀ => fee (step j) (gain i) (shift q val val t h₀)) T h₀ +
          if m + 1 ≤ asked (one q) i T h₀ then
            fee (step j) (gain i) (shift q val val T h₀) else 0) -
        step j * gain i / 4 * (later q i m (fun _ _ => 1) T h₀ + 1) -
        gain i / step j * (entry q gain step bits val i j m T h₀ + if asked (one q) i T h₀ = m then
          ((market q gain step bits sharing T h₀ i j).1 - val T h₀) ^ 2 else 0) +
        gain i / step j * (moved (gain i) step (market q gain step bits sharing T h₀ i)
          (boolToRat b) j - val T h₀) ^ 2) := by
  have hmem : i ∈ one q T h₀ := Finset.mem_singleton.mpr hq
  have h1 : ¬ asked (one q) i T h₀ + 1 ≤ m := by omega
  have h2 : (market q gain step bits sharing (T + 1) (Fin.snoc h₀ b) i j).1 =
      moved (gain i) step (market q gain step bits sharing T h₀ i) (boolToRat b) j := by
    rw [market_snoc, ite_eq_left hq]
    rfl
  rw [debt, h2, lastSeen_snoc, ite_eq_left hq, asked_snoc, ite_eq_left hmem, ite_eq_right h1]
  simp only [later, entry, total_snoc, ite_eq_left hmem, ite_eq_left hm]

variable [Nonempty J]

private theorem exp_balance_step {q : (t : ℕ) → (Fin t → Bool) → ι} {gain α : ι → ℚ} {step : J → ℚ}
    (bits : J → ℕ) {val : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hstep : ∀ j, 0 < step j ∧ step j ≤ 1 / 8) (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q val val α Y) (hval : ∀ t h₀, 0 ≤ val t h₀ ∧ val t h₀ ≤ 1) (i : ι) (j : J)
    (m T : ℕ) (h₀ : Fin T → Bool) :
    (Y T h₀ (quote q gain step bits sharing T h₀) : ℝ) *
        Real.exp (balance q gain step bits val i j m (T + 1) (Fin.snoc h₀ true)) +
      (1 - Y T h₀ (quote q gain step bits sharing T h₀)) *
        Real.exp (balance q gain step bits val i j m (T + 1) (Fin.snoc h₀ false)) ≤
          Real.exp (balance q gain step bits val i j m T h₀) := by
  by_cases hcount : i = q T h₀ → asked (one q) i T h₀ < m
  · rw [balance_skip q gain step bits val i j m T h₀ true hcount,
      balance_skip q gain step bits val i j m T h₀ false hcount]
    linarith
  push Not at hcount
  obtain ⟨hq, hm⟩ := hcount
  have hsound : Sound (market q gain step bits sharing T h₀ i) :=
    market_sound q hg step bits sharing_bounds T h₀ i
  have hg0 : 0 < gain i := by linarith [hg i]
  have hpu := price_in_unit hsound
  have hquote : quote q gain step bits sharing T h₀ =
      price (market q gain step bits sharing T h₀ i) := by rw [quote, ← hq]
  obtain ⟨u, hu, hYu⟩ := hanch T h₀ _ hpu.1 hpu.2
  have huv : val T h₀ = u := le_antisymm hu.1 hu.2
  rw [← hq] at hYu
  have huu : 0 ≤ u ∧ u ≤ 1 := huv ▸ hval T h₀
  -- The value may have moved since the last asking.
  have hpay := last_error_le (B := (market q gain step bits sharing T h₀ i j).1 - u)
    (B' := (market q gain step bits sharing T h₀ i j).1 - lastSeen q val T h₀ i)
    (w := shift q val val T h₀) (hstep j).1 hg0
    (abs_le.mpr ⟨by linarith [(hsound j).1.1, huu.2], by linarith [(hsound j).1.2, huu.1]⟩)
    (shift_nonneg _ _ _ _ _) hm fun hlt => by
      rw [shift, ← hq, ite_eq_right (by omega), max_self, huv, abs_sub_comm u]
      exact le_of_eq (congrArg abs (by ring))
  have hP0 := purse_pos q hg step bits i j m T h₀
  set V₀ : ℝ := Real.log ((1 / 2) ^ bits j / ((m + 1) * (m + 2)) : ℚ) with hV₀
  set K : ℚ := 2 / (5 * gain i ^ 2) *
    (3 / 4 * (later q i m (sqError q gain step bits val) T h₀ + sqError q gain step bits val T h₀) -
      3 / 4 * (later q i (m + 1) (fun t h₀ => fee (step j) (gain i) (shift q val val t h₀)) T h₀ +
        if m + 1 ≤ asked (one q) i T h₀ then fee (step j) (gain i) (shift q val val T h₀) else 0) -
      step j * gain i / 4 * (later q i m (fun _ _ => 1) T h₀ + 1) -
      gain i / step j * (entry q gain step bits val i j m T h₀ + if asked (one q) i T h₀ = m then
        ((market q gain step bits sharing T h₀ i j).1 - u) ^ 2 else 0)) with hK
  have hround := bet_round hsound (hg i) (hstep j) (hα i) huu hYu
    (hY T h₀ _ hpu.1 hpu.2) hP0 K (Ψ := fun b =>
      balance q gain step bits val i j m (T + 1) (Fin.snoc h₀ b) - 8 / 5 * V₀) fun b => by
    have h1 : debt q gain step bits val i j m (T + 1) (Fin.snoc h₀ b) =
        K + 2 / (5 * gain i ^ 2) * (gain i / step j * (moved (gain i) step
          (market q gain step bits sharing T h₀ i) (boolToRat b) j - u) ^ 2) := by
      rw [debt_next q gain step bits val j b hq hm, huv, hK]
      ring
    have h2 : purse q gain step bits i j m (T + 1) (Fin.snoc h₀ b) =
        purse q gain step bits i j m T h₀ *
          (1 + bet (gain i) (market q gain step bits sharing T h₀ i) (boolToRat b) j) := by
      rw [purse_snoc, ite_eq_left ⟨hq, hm⟩]
    rw [balance, h1, h2, ← hV₀]
    ring
  have hfinal : K + 2 / (5 * gain i ^ 2) * (gain i / step j *
      ((market q gain step bits sharing T h₀ i j).1 - u) ^ 2 -
        3 / 4 * (price (market q gain step bits sharing T h₀ i) - u) ^ 2 -
          4 / 5 * ((market q gain step bits sharing T h₀ i j).1 - u) ^ 2 + step j * gain i / 4) ≤
            debt q gain step bits val i j m T h₀ := by
    rw [debt, hK, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sqError, hquote, huv]
    linarith
  -- Both sides carry the same factor for the starting wealth.
  have hshift : ∀ y : ℝ, Real.exp y = Real.exp (y - 8 / 5 * V₀) * Real.exp (8 / 5 * V₀) :=
    fun y => by rw [← Real.exp_add]; ring_nf
  rw [hquote, hshift (balance _ _ _ _ _ _ _ _ _ (Fin.snoc h₀ true)),
    hshift (balance _ _ _ _ _ _ _ _ _ (Fin.snoc h₀ false)), hshift (balance _ _ _ _ _ _ _ _ _ h₀),
    ← mul_assoc, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right (hround.trans (Real.exp_le_exp.mpr ?_)) (Real.exp_pos _).le
  have h1 := (Rat.cast_le (K := ℝ)).mpr hfinal
  rw [balance, ← hV₀]
  linarith

/-- A tracker starts at most `1` away from the value, and at most `1 / 2` away at the first asking.
-/
theorem entry_le (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) {val : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hval : ∀ t h₀, 0 ≤ val t h₀ ∧ val t h₀ ≤ 1) (i : ι) (j : J) (m T : ℕ) (h : Fin T → Bool) :
    entry q gain step bits val i j m T h ≤ if m = 0 then 1 / 4 else 1 := by
  have key : (asked (one q) i T h ≤ m → entry q gain step bits val i j m T h = 0) ∧
      entry q gain step bits val i j m T h ≤ if m = 0 then 1 / 4 else 1 := by
    induction T with
    | zero =>
      have h0 : entry q gain step bits val i j m 0 h = 0 := by
        simp [entry, total, adaptQueryMartSum]
      refine ⟨fun _ => h0, ?_⟩
      rw [h0]
      split_ifs <;> norm_num
    | succ T ih =>
      obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
        ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
      obtain ⟨ih0, ih1⟩ := ih h₀
      have hnext : entry q gain step bits val i j m (T + 1) (Fin.snoc h₀ b) =
          entry q gain step bits val i j m T h₀ + if i ∈ one q T h₀ then
            if asked (one q) i T h₀ = m then
              ((market q gain step bits sharing T h₀ i j).1 - val T h₀) ^ 2 else 0 else 0 :=
        total_snoc _ _ _ _ _ _
      rw [hnext, asked_snoc]
      by_cases hmem : i ∈ one q T h₀
      · rw [ite_eq_left hmem, ite_eq_left hmem]
        by_cases hm : asked (one q) i T h₀ = m
        · rw [ite_eq_left hm, ih0 hm.le, zero_add]
          refine ⟨fun h => absurd h (by omega), ?_⟩
          have hx := (market_sound q hg step bits sharing_bounds T h₀ i j).1
          have hu := hval T h₀
          split_ifs with h0
          · rw [market_of_not_asked q gain step bits sharing (hm.trans h0)]
            nlinarith [hu.1, hu.2]
          · nlinarith [hx.1, hx.2, hu.1, hu.2]
        · rw [ite_eq_right hm, add_zero]
          exact ⟨fun h => ih0 (by omega), ih1⟩
      · rw [ite_eq_right hmem, ite_eq_right hmem, add_zero, add_zero]
        exact ⟨ih0, ih1⟩
  exact key.2

variable [Fintype ι]

/-- Answers for which every question's errors are controlled against every tracker, from every
asking on and up to every round, with `ℓ i` bits of confidence for question `i`. -/
noncomputable def orderly (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (val : (t : ℕ) → (Fin t → Bool) → ℚ) (ℓ : ι → ℕ) (T : ℕ) :
    Finset (Fin T → Bool) :=
  Finset.univ.filter fun h => ∀ (x : ι × J × Fin (T + 1)) e, ∀ he : e ≤ T,
    balance q gain step bits val x.1 x.2.1 x.2.2 e (pathPrefix he h) ≤
      7 / 10 * (ℓ x.1 + bits x.2.1 + dateBits x.2.2 : ℕ)

/-- **As Good as the Best Tracker, Over Every Stretch**: one question is asked per round, possibly
chosen from the answers so far. Its value may have moved since it was last asked, for any reason,
including the asking itself. Forecast by the market of trackers with steps `step j`, whose starting
wealths `(1 / 2) ^ bits j` add up to at most `1`, with `sharing` as the tax. With probability at
least `1 - ∑ i, (1 / 2) ^ ℓ i`, the following holds for every question `i`, every tracker `j`, every
asking number `m` and every round `e` at once. Let `n` be the number of askings of `i` from number
`m` on and before round `e`, and let `a = step j` and `g = gain i`. The squared errors of these
`n` forecasts add up to at most the sum of
1. `a * g * n / 3` for noise,
2. a `fee` for each move of the value between two of these askings,
3. `4 * g / (3 * a)` times the squared error of tracker `j` at the start of the stretch, which is at
   most `1`, and at most `1 / 4` for `m = 0`,
4. `5 / 2 * g ^ 2` for each bit of confidence, and `25 / 4 * g ^ 2` for each bit of `bits j` and of
   `dateBits m`, which is about `2 * log₂ m`.

The forecasts depend neither on `j` nor on `m` and `e`. So a run can be cut into stretches
afterwards, wherever the speed changes, with the best step for each. -/
theorem stretch_error_le {q : (t : ℕ) → (Fin t → Bool) → ι} {gain α : ι → ℚ} {step : J → ℚ}
    {bits : J → ℕ} {val : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hstep : ∀ j, 0 < step j ∧ step j ≤ 1 / 8) (hbits : ∑ j, (1 / 2 : ℚ) ^ bits j ≤ 1)
    (hg : ∀ i, 1 ≤ gain i) (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q val val α Y) (hval : ∀ t h₀, 0 ≤ val t h₀ ∧ val t h₀ ≤ 1) (ℓ : ι → ℕ)
    (T : ℕ) :
    let F := quote q gain step bits sharing
    let good := orderly q gain step bits val ℓ T
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ good, law (fun t h₀ => Y t h₀ (F t h₀)) T h ∧
    ∀ h ∈ good, ∀ i j m e, (he : e ≤ T) →
      ∑ t ∈ window q i m e h, (F t (before h t) - val t (before h t)) ^ 2 ≤
        step j * gain i * (window q i m e h).card / 3 +
          ∑ t ∈ window q i (m + 1) e h,
            fee (step j) (gain i) (shift q val val t (before h t)) +
              4 * gain i / (3 * step j) *
                entry q gain step bits val i j m e (pathPrefix he h) +
                  5 / 2 * gain i ^ 2 * (ℓ i + 5 / 2 * (bits j + dateBits m)) := by
  intro F good
  have hM := fun t h₀ i => market_sound q hg step bits sharing_bounds t h₀ i
  have hr : ∀ t h₀, 0 ≤ Y t h₀ (F t h₀) ∧ Y t h₀ (F t h₀) ≤ 1 := fun t h₀ =>
    hY t h₀ _ (price_in_unit (hM t h₀ _)).1 (price_in_unit (hM t h₀ _)).2
  refine ⟨le_trans ?_ (all_times_le_of_exp_le (J := ι × J × Fin (T + 1)) hr
    (Ψ := fun x => balance q gain step bits val x.1 x.2.1 x.2.2) (fun x h => ?_)
      (fun x t h₀ => exp_balance_step bits hstep hg hα hY hanch hval x.1 x.2.1 x.2.2 t h₀)
        (fun x => ℓ x.1 + bits x.2.1 + dateBits x.2.2) T), fun h hh i j m e he => ?_⟩
  · have h1 : ∑ x : ι × J × Fin (T + 1), (1 / 2 : ℚ) ^ (ℓ x.1 + bits x.2.1 + dateBits x.2.2) =
        (∑ i, (1 / 2) ^ ℓ i) * ((∑ j, (1 / 2) ^ bits j) *
          ∑ m ∈ Finset.range (T + 1), (1 / 2) ^ dateBits m) := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => (1 / 2 : ℚ) ^ dateBits m)]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_add, pow_add, mul_assoc]
    rw [h1]
    have h2 := dateBits_sum_le (T + 1)
    have h3 : (0 : ℚ) ≤ ∑ m ∈ Finset.range (T + 1), (1 / 2) ^ dateBits m :=
      Finset.sum_nonneg fun m _ => by positivity
    exact sub_le_sub_left (mul_le_of_le_one_right (Finset.sum_nonneg fun i _ => by positivity)
      ((mul_le_of_le_one_left h3 hbits).trans h2)) 1
  · have h1 : debt q gain step bits val x.1 x.2.1 x.2.2 0 h = 0 := by
      simp [debt, later, entry, total, adaptQueryMartSum, asked]
    simp only [balance, h1, purse, Rat.cast_zero, sub_self, mul_zero, le_refl]
  · obtain ⟨ha0, ha1⟩ := hstep j
    have hg0 : 0 < gain i := by linarith [hg i]
    have hfee : 0 ≤ ∑ t ∈ window q i (m + 1) e h,
        fee (step j) (gain i) (shift q val val t (before h t)) := Finset.sum_nonneg fun t _ => by
      have := div_nonneg (mul_nonneg hg0.le (shift_nonneg q val val t (before h t))) ha0.le
      exact le_min (by positivity) (by positivity)
    have hentry : 0 ≤ entry q gain step bits val i j m e (pathPrefix he h) := by
      rw [entry, total_eq_sum_rounds]
      exact Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
    by_cases hmT : T < m
    · -- There is no such asking.
      have hempty : window q i m e h = ∅ := Finset.filter_eq_empty_iff.mpr fun t _ ht =>
        absurd (ht.1.trans ((asked_le _ _ _ _).trans t.2.le)) (not_le.mpr hmT)
      rw [hempty, Finset.sum_empty, Finset.card_empty]
      positivity
    have h1 := (Finset.mem_filter.mp hh).2 (i, j, ⟨m, by omega⟩) e he
    simp only [balance] at h1
    set P := purse q gain step bits i j m e (pathPrefix he h) with hP
    -- The virtual tracker never holds more than `1`, so its winnings are limited by its start.
    have hP0 : Real.log (P : ℚ) ≤ 0 :=
      Real.log_nonpos (by exact_mod_cast (purse_pos q hg step bits i j m e _).le)
        (by exact_mod_cast purse_le_one q hg step hbits i j m e _)
    have hstart : -(7 / 10 * ((bits j : ℝ) + dateBits m)) ≤
        Real.log ((1 / 2) ^ bits j / ((m + 1) * (m + 2)) : ℚ) := by
      have h2 : (1 / 2 : ℚ) ^ (bits j + dateBits m) ≤ (1 / 2) ^ bits j / ((m + 1) * (m + 2)) := by
        rw [pow_add, one_div_pow 2 (dateBits m), mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (dateBits_ge m)
      have h3 : ((1 / 2 : ℝ)) ^ (bits j + dateBits m) ≤
          ((1 / 2) ^ bits j / ((m + 1) * (m + 2)) : ℚ) := by
        have := (Rat.cast_le (K := ℝ)).mpr h2
        push_cast at this ⊢
        exact this
      refine le_trans ?_ (Real.log_le_log (by positivity) h3)
      rw [Real.log_pow, one_div, Real.log_inv]
      push_cast
      have h4 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] :
        Real.log 2 ≤ 7 / 10) (by positivity : (0 : ℝ) ≤ (bits j : ℝ) + dateBits m)
      linarith
    have h2 : debt q gain step bits val i j m e (pathPrefix he h) ≤
        7 / 10 * ℓ i + 91 / 50 * (bits j + dateBits m) := by
      have h3 : (debt q gain step bits val i j m e (pathPrefix he h) : ℝ) ≤
          7 / 10 * ℓ i + 91 / 50 * (bits j + dateBits m) := by
        push_cast at h1
        push_cast at hstart
        linarith
      exact_mod_cast (show ((debt q gain step bits val i j m e (pathPrefix he h) : ℚ) : ℝ) ≤
        ((7 / 10 * ℓ i + 91 / 50 * (bits j + dateBits m) : ℚ) : ℝ) by push_cast; exact h3)
    rw [debt, later_prefix, later_prefix, later_prefix, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity), Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    have h3 : 0 ≤ gain i / step j * if asked (one q) i e (pathPrefix he h) ≤ m then 0 else
        ((market q gain step bits sharing e (pathPrefix he h) i j).1 -
          lastSeen q val e (pathPrefix he h) i) ^ 2 := by
      refine mul_nonneg (by positivity) ?_
      split_ifs <;> positivity
    have h4 : 4 * gain i / (3 * step j) = 4 / 3 * (gain i / step j) := by
      field_simp
    have h5 : 0 ≤ gain i ^ 2 * (ℓ i : ℚ) := by positivity
    have h6 : 0 ≤ gain i ^ 2 * ((bits j : ℚ) + dateBits m) := by positivity
    change ∑ t ∈ window q i m e h, sqError q gain step bits val t (before h t) ≤ _
    rw [h4]
    linarith

end Guarantee

/-! ## §5. All speeds at once -/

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

/-- **Changing Speeds**: forecast by the market of trackers with steps `1 / 8, 1 / 16, …` and
`sharing`, without any knowledge of how fast values change, or when that changes. With probability
at least `1 - ∑ i, (1 / 2) ^ ℓ i`, the following holds for all questions `i`, all stretches of
askings of `i` and all `ε` together. If during the stretch the value moves at most
`2 * ε ^ 3 / (3 * gain i ^ 2)` between consecutive askings, then the squared errors of the forecasts
in it add up to at most `ε ^ 2` for each asking, plus a term that depends on the length of the
stretch not at all, and on its starting point `m` only through `dateBits m`.

So every calm or busy stretch is followed at the accuracy that its own speed allows. The speed
`speed_limit` allows a tracker that is told `ε` in advance is `ε ^ 3 / gain i ^ 2`. The condition
`gain i ≤ 20 * 2 ^ M * ε ^ 2` says that the slowest tracker is slow enough for `ε`. -/
theorem follows_changing_speeds {q : (t : ℕ) → (Fin t → Bool) → ι} {gain α : ι → ℚ} (M : ℕ)
    {val : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hg : ∀ i, 1 ≤ gain i) (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q val val α Y) (hval : ∀ t h₀, 0 ≤ val t h₀ ∧ val t h₀ ≤ 1) (ℓ : ι → ℕ)
    (T : ℕ) :
    let F := quote q gain (halving M) (headStart M) sharing
    let good := orderly q gain (halving M) (headStart M) val ℓ T
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ good, law (fun t h₀ => Y t h₀ (F t h₀)) T h ∧
    ∀ h ∈ good, ∀ i m e (ε : ℚ), e ≤ T → 0 < ε → 10 * ε ^ 2 ≤ gain i →
      gain i ≤ 20 * 2 ^ M * ε ^ 2 →
      (∀ t ∈ window q i (m + 1) e h,
        shift q val val t (before h t) ≤ 2 * ε ^ 3 / (3 * gain i ^ 2)) →
      ∑ t ∈ window q i m e h, (F t (before h t) - val t (before h t)) ^ 2 ≤
        ε ^ 2 * (window q i m e h).card + 16 * gain i ^ 2 / (15 * ε ^ 2) + 5 / 2 * gain i ^ 2 *
          (ℓ i + 5 / 2 * (Nat.log 2 ⌈gain i / (5 * ε ^ 2)⌉₊ + dateBits m)) := by
  intro F good
  have hhalf : ∀ j : Fin (M + 1), 0 < halving M j ∧ halving M j ≤ 1 / 8 := fun j => by
    refine ⟨by unfold halving; positivity, ?_⟩
    rw [halving, pow_add]
    have := pow_le_one₀ (n := j.1) (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num)
    linarith
  obtain ⟨hprob, hgood⟩ := stretch_error_le hhalf (headStart_sum_le M) hg hα hY hanch hval ℓ T
  refine ⟨hprob, fun h hh i m e ε he hε hfast hslow hmove => ?_⟩
  have hg0 : 0 < gain i := by linarith [hg i]
  have hε2 : 0 < ε ^ 2 := by positivity
  -- The slowest tracker whose step is at least `5 / 4 * ε ^ 2 / gain i`.
  obtain ⟨j, hlow, hhigh⟩ : ∃ j : Fin (M + 1), 5 / 4 * ε ^ 2 ≤ halving M j * gain i ∧
      halving M j * gain i ≤ 5 / 2 * ε ^ 2 := by
    by_contra hcon
    push Not at hcon
    have key : ∀ j, (hj : j < M + 1) → 5 / 4 * ε ^ 2 ≤ halving M ⟨j, hj⟩ * gain i := fun j => by
      induction j with
      | zero =>
        intro _
        simp only [halving]
        norm_num
        linarith
      | succ j ih =>
        intro hj
        have h1 := hcon ⟨j, by omega⟩ (ih (by omega))
        have h2 : halving M ⟨j + 1, hj⟩ = halving M ⟨j, by omega⟩ / 2 := by
          simp only [halving]
          rw [show j + 1 + 3 = j + 3 + 1 by ring, pow_succ]
          ring
        rw [h2]
        linarith
    have h1 := hcon ⟨M, by omega⟩ (key M (by omega))
    have h2 : halving M ⟨M, by omega⟩ * 2 ^ M = 1 / 8 := by
      simp only [halving]
      rw [pow_add, mul_right_comm, ← mul_pow]
      norm_num
    have h3 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℚ) < 2 ^ M)
    nlinarith
  refine (hgood h hh i j m e he).trans ?_
  set a := halving M j with ha
  have ha0 : 0 < a := (hhalf j).1
  set y := a * gain i with hy
  have hy0 : 0 < y := by positivity
  set n : ℚ := ((window q i m e h).card : ℚ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hfee : ∑ t ∈ window q i (m + 1) e h, fee a (gain i) (shift q val val t (before h t)) ≤
      n * (20 / 27 * ε ^ 6 / y ^ 2) := by
    have hsub : ((window q i (m + 1) e h).card : ℚ) ≤ n := by
      rw [hn]
      exact_mod_cast Finset.card_le_card fun t ht => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨h1, (Nat.le_succ m).trans h2, h3⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsub (by positivity))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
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
  have hstart : 4 * gain i / (3 * a) * entry q gain (halving M) (headStart M) val i j m e
      (pathPrefix he h) ≤ 16 * gain i ^ 2 / (15 * ε ^ 2) := by
    have h1 : entry q gain (halving M) (headStart M) val i j m e (pathPrefix he h) ≤ 1 :=
      (entry_le q hg _ _ hval i j m e _).trans (by split_ifs <;> norm_num)
    refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hbit : (headStart M j : ℚ) ≤ Nat.log 2 ⌈gain i / (5 * ε ^ 2)⌉₊ := by
    have h1 : (2 : ℚ) ^ headStart M j ≤ gain i / (5 * ε ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : a * 2 ^ headStart M j = 1 / 4 := by
        rw [ha, halving, headStart, show j.1 + 3 = j.1 + 1 + 2 by ring, pow_add, mul_right_comm,
          ← mul_pow]
        norm_num
      have h3 := mul_le_mul_of_nonneg_right hlow (by positivity : (0 : ℚ) ≤ 2 ^ headStart M j)
      nlinarith
    have h2 : 2 ^ headStart M j ≤ ⌈gain i / (5 * ε ^ 2)⌉₊ := by
      exact_mod_cast h1.trans (Nat.le_ceil _)
    exact_mod_cast Nat.le_log_of_pow_le one_lt_two h2
  have h1 := mul_le_mul_of_nonneg_left hmain hn0
  have h2 := mul_le_mul_of_nonneg_left hbit (by positivity : 0 ≤ 25 / 4 * gain i ^ 2)
  linarith

end AllSpeeds

end Rati.Values.TrackerMarket
