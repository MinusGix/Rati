/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.TrackerMarket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# How Well the Market of Trackers Forecasts

`TrackerMarket` lets trackers of different speeds bet against each other and forecasts by the
average of their estimates, weighted by wealth. This file compares the forecasts with every single
tracker.

* **`stretch_error_le`**: for every stretch of a question's askings, and every tracker, the squared
  errors of the forecasts have about the bound that `tracking_error_le` gives for that tracker, plus
  a constant for each bit it takes to name the tracker and the start of the stretch. All stretches,
  trackers and questions are covered at once, with one failure probability.
* **`stretch_mean_error_le`**: for the expected squared errors the same holds with smaller
  constants. A bit costs `7 / 5 * gain ^ 2` instead of `17 / 4 * gain ^ 2`.

The argument has two parts. A tracker that knows better than the forecast wins from it, and its
winnings are bounded. A tracker with a suitable step does know better unless the forecast is
already good. `one_answer` adds the two up for one answer.

## What is not covered

* Values are single numbers here, while `tracking_error_le` also covers intervals.
* As in `tracking_error_le`, the bounds are on the sum of a question's squared errors.
-/

namespace Rati.Values.TrackerMarket

open scoped BigOperators
open Rati.LogicalInduction.AdaptiveBanditOmniprediction Rati.LogicalInduction.BanditDefensiveLI
open Rati.LogicalInduction.PerformativeOmniprediction
open Rati.Values.RareQuestions Rati.Values.RunningAverage Rati.Values.DriftingValues

/-! ## §1. One round for one tracker -/

section Round

/-- The logarithm of what a losing bet leaves. -/
private theorem log_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    -y - y ^ 2 / (2 * (1 - y)) ≤ Real.log (1 - y) := by
  have hpos : 0 < 1 - y := by linarith
  have h := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr (Real.log_nonpos hpos.le (by linarith)))
  rw [Real.sinh_neg, Real.sinh_log hpos] at h
  have h2 : (1 - y - (1 - y)⁻¹) / 2 = -y - y ^ 2 / (2 * (1 - y)) := by
    field_simp
    ring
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

/-- What a bet brings, on a logarithmic scale: at least the surprise it was placed on, less the
square of the disagreement. -/
private theorem log_bet_ge {s : Holdings J} (hs : Sound s) {g b : ℚ} (hg : 1 ≤ g)
    (hb : 0 ≤ b ∧ b ≤ 1) (j : J) :
    ((2 * g * ((s j).1 - price s) * (b - price s) - ((s j).1 - price s) ^ 2 : ℚ) : ℝ) ≤
      2 * g ^ 2 * Real.log (1 + bet g s b j : ℚ) := by
  have hg0 : 0 < g := by linarith
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  have hp := price_in_unit hs
  have hge := bet_ge hs hg hb j
  set d := (s j).1 - price s with hd
  set c := b - price s with hc
  have hz : bet g s b j = d * c / g := rfl
  have hc2 : c ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2, hp.1, hp.2]
  rcases le_total 0 (d * c) with h | h
  · have hz0 : (0 : ℝ) ≤ (bet g s b j : ℚ) := by
      rw [hz]
      exact_mod_cast div_nonneg h hg0.le
    have h1 := Real.le_log_one_add_of_nonneg hz0
    have h2 : (bet g s b j : ℝ) - (bet g s b j : ℝ) ^ 2 / 2 ≤
        2 * (bet g s b j : ℝ) / (bet g s b j + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_nonneg hz0 3]
    have h3 : 2 * g * d * c - d ^ 2 ≤ 2 * g ^ 2 * (bet g s b j - bet g s b j ^ 2 / 2) := by
      have h4 : 2 * g ^ 2 * (bet g s b j - bet g s b j ^ 2 / 2) =
          2 * g * d * c - d ^ 2 * c ^ 2 := by
        rw [hz]
        field_simp
      rw [h4]
      nlinarith [sq_nonneg d]
    have h5 := (Rat.cast_le (K := ℝ)).mpr h3
    push_cast at h5 ⊢
    refine h5.trans (mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity))
  · set y := -(d * c / g) with hy
    have hy0 : 0 ≤ y := by
      rw [hy, ← neg_div]
      exact div_nonneg (neg_nonneg.mpr h) hg0.le
    have hy1 : y ≤ 1 / 4 := by
      rw [hz] at hge
      linarith
    have hyc : c ^ 2 ≤ 1 - y := by
      have h1 := loser_near hs hb j h
      rw [← hd, ← hc, ← abs_mul, abs_of_nonpos h] at h1
      have h2 : y ≤ -(d * c) := by
        rw [hy, ← neg_div]
        exact div_le_self (neg_nonneg.mpr h) hg
      have h3 : |c| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1, hp.2], by linarith [hb.2, hp.1]⟩
      nlinarith [sq_abs c]
    have h1 := log_ge (y := (y : ℝ)) (by exact_mod_cast hy0) (by
      have : (y : ℝ) ≤ (1 / 4 : ℚ) := by exact_mod_cast hy1
      push_cast at this
      linarith)
    have h3 : 2 * g * d * c - d ^ 2 ≤ 2 * g ^ 2 * (-y - y ^ 2 / (2 * (1 - y))) := by
      have hpos : 0 < 1 - y := by linarith
      have h4 : 2 * g ^ 2 * (-y - y ^ 2 / (2 * (1 - y))) =
          2 * g * d * c - d ^ 2 * (c ^ 2 / (1 - y)) := by
        have h5 : g * y = -(d * c) := by
          rw [hy]
          field_simp
        have h6 : g ^ 2 * y ^ 2 = d ^ 2 * c ^ 2 := by rw [← mul_pow, h5]; ring
        field_simp
        linear_combination (-(1 - y)) * 2 * g * h5 - h6
      rw [h4]
      have h5 : c ^ 2 / (1 - y) ≤ 1 := (div_le_one hpos).mpr hyc
      nlinarith [sq_nonneg d]
    have h5 := (Rat.cast_le (K := ℝ)).mpr h3
    rw [show (1 + bet g s b j : ℚ) = 1 - y by rw [hz, hy]; ring]
    push_cast at h5 ⊢
    exact h5.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

/-- One answer `b`, for a value `u`: the change in the squared error of tracker `j` and its winnings
together. With `A` the error of the forecast and `B` that of the tracker, they are at least the
quantity that `exp_round_le` is about. -/
private theorem one_answer {s : Holdings J} (hs : Sound s) {g u : ℚ} {step : J → ℚ} {j : J}
    (hg : 1 ≤ g) (ha : 0 < step j) (hu : 0 ≤ u ∧ u ≤ 1) {b : ℚ} (hb : 0 ≤ b ∧ b ≤ 1) {V : ℚ}
    (hV : 0 < V) :
    ((g / step j * (moved g step s b j - u) ^ 2 : ℚ) : ℝ) -
        2 * g ^ 2 * Real.log (V * (1 + bet g s b j) : ℚ) ≤
      ((g / step j * ((s j).1 - u) ^ 2 - (2 * g * (u - price s) * (b - price s) -
        (u - price s) ^ 2 + ((s j).1 - u) ^ 2 - step j / g *
          (g * (b - price s) - (u - price s + ((s j).1 - u))) ^ 2) : ℚ) : ℝ) -
        2 * g ^ 2 * Real.log (V : ℚ) := by
  have hg0 : 0 < g := by linarith
  have h1 := clamp_sq_le hu
    ((s j).1 + step j * (b - price s) - step j / g * ((s j).1 - price s))
  have h2 : g / step j * (moved g step s b j - u) ^ 2 ≤ g / step j * ((s j).1 - u) ^ 2 -
      (2 * g * (u - price s) * (b - price s) - (u - price s) ^ 2 + ((s j).1 - u) ^ 2 -
        step j / g * (g * (b - price s) - (u - price s + ((s j).1 - u))) ^ 2) +
          (2 * g * ((s j).1 - price s) * (b - price s) - ((s j).1 - price s) ^ 2) := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ g / step j)).trans (le_of_eq ?_)
    field_simp
    ring
  have h3 := (Rat.cast_le (K := ℝ)).mpr h2
  have h4 := log_bet_ge hs hg hb j
  have hpos : (0 : ℝ) < (V : ℚ) := by exact_mod_cast hV
  have hpos' : (0 : ℝ) < (1 + bet g s b j : ℚ) := by
    have : 0 < 1 + bet g s b j := by linarith [bet_ge hs hg hb j]
    exact_mod_cast this
  rw [Rat.cast_mul V, Real.log_mul hpos.ne' hpos'.ne']
  rw [Rat.cast_add] at h3
  linarith

/-- The answer's chance of being a yes, relative to the forecast. -/
private theorem chance_shift {g α u ρ p : ℚ} (hg : 1 ≤ g)
    (hα : 1 / g ≤ 1 - α ∧ 1 - α ≤ 2) (hρ : ρ = (1 - α) * u + α * p) :
    (1 ≤ g * (1 - α) ∧ g * (1 - α) ≤ 2 * g) ∧ ρ - p = g * (1 - α) * (u - p) / g := by
  have hg0 : 0 < g := by linarith
  refine ⟨⟨?_, by nlinarith [hα.2]⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_left hα.1 hg0.le
    rwa [mul_one_div_cancel hg0.ne'] at this
  · rw [hρ]
    field_simp
    ring

/-- One bet of tracker `j`, for a value `u`, in exponential moments. The exponent charges the
tracker for its squared error and credits it with its winnings. On average it falls by what the
errors of the forecast and of the tracker were before the answer, up to noise. -/
private theorem bet_round {s : Holdings J} (hs : Sound s) {g α u ρ : ℚ} {step : J → ℚ} {j : J}
    (hg : 1 ≤ g) (ha : 0 < step j ∧ step j ≤ 1 / 8) (hα : 1 / g ≤ 1 - α ∧ 1 - α ≤ 2)
    (hu : 0 ≤ u ∧ u ≤ 1) (hρ : ρ = (1 - α) * u + α * price s) (hρ1 : 0 ≤ ρ ∧ ρ ≤ 1) {V : ℚ}
    (hV : 0 < V) (K : ℚ) {Ψ : Bool → ℝ}
    (hΨ : ∀ b, Ψ b = ((K + 2 / (5 * g ^ 2) * (g / step j * (moved g step s (boolToRat b) j - u) ^ 2)
      : ℚ) : ℝ) - 4 / 5 * Real.log (V * (1 + bet g s (boolToRat b) j) : ℚ)) :
    (ρ : ℝ) * Real.exp (Ψ true) + (1 - ρ) * Real.exp (Ψ false) ≤
      Real.exp (((K + 2 / (5 * g ^ 2) * (g / step j * ((s j).1 - u) ^ 2 -
        3 / 4 * (price s - u) ^ 2 - 4 / 5 * ((s j).1 - u) ^ 2 + step j * g / 4) : ℚ) : ℝ) -
          4 / 5 * Real.log (V : ℚ)) := by
  obtain ⟨ha0, ha1⟩ := ha
  have hg0 : 0 < g := by linarith
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  obtain ⟨hκ, hshift⟩ := chance_shift hg hα hρ
  set p := price s with hpdef
  set x := (s j).1 with hx
  set β := step j / g with hβ
  have hβ0 : 0 < β := by positivity
  have hβg : β * g = step j := div_mul_cancel₀ _ hg0.ne'
  set W : ℚ → ℚ := fun b => 2 * g * (u - p) * (b - p) - (u - p) ^ 2 + (x - u) ^ 2 -
    β * (g * (b - p) - (u - p + (x - u))) ^ 2 with hW
  set K' : ℝ := ((K + 2 / (5 * g ^ 2) * (g / step j * (x - u) ^ 2) : ℚ) : ℝ) -
    4 / 5 * Real.log (V : ℚ) with hK'
  have hbound : ∀ b, Ψ b ≤ K' - (2 / (5 * g ^ 2) * W (boolToRat b) : ℚ) := fun b => by
    have h1 : ((g / step j * (moved g step s (boolToRat b) j - u) ^ 2 : ℚ) : ℝ) -
        2 * g ^ 2 * Real.log (V * (1 + bet g s (boolToRat b) j) : ℚ) ≤
          ((g / step j * (x - u) ^ 2 : ℚ) : ℝ) - (W (boolToRat b) : ℚ) -
            2 * g ^ 2 * Real.log (V : ℚ) := by
      rw [← Rat.cast_sub]
      exact one_answer hs hg ha0 hu (boolToRat_in_unit b) hV
    have hc : (0 : ℝ) ≤ (2 / (5 * g ^ 2) : ℚ) := by exact_mod_cast (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    have h3 : ∀ y : ℝ, ((2 / (5 * g ^ 2) : ℚ) : ℝ) * (2 * g ^ 2 * y) = 4 / 5 * y := fun y => by
      push_cast
      field_simp
      ring
    rw [mul_sub, mul_sub, mul_sub, h3, h3] at h2
    rw [hΨ, hK', Rat.cast_add, Rat.cast_add, Rat.cast_mul (2 / (5 * g ^ 2)),
      Rat.cast_mul (2 / (5 * g ^ 2)), Rat.cast_mul (2 / (5 * g ^ 2))]
    linarith
  have hround := exp_round_le (g := g) (β := β) (κ := g * (1 - α)) (A := u - p) (B := x - u)
    (p := p) (ρ := ρ) (by exact_mod_cast hβ0) (by
      have := (Rat.cast_le (K := ℝ)).mpr (hβg.le.trans ha1)
      push_cast at this
      exact this) (by exact_mod_cast hg) ⟨by exact_mod_cast hκ.1, by exact_mod_cast hκ.2⟩
    ⟨by exact_mod_cast hρ1.1, by exact_mod_cast hρ1.2⟩ (by exact_mod_cast hshift) K'
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (Rat.cast_nonneg.mpr hρ1.1)) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by exact_mod_cast sub_nonneg.mpr hρ1.2))) (hround.trans (le_of_eq (congrArg Real.exp ?_)))
  · have := hbound true
    simp only [boolToRat, ↓reduceIte, hW] at this ⊢
    push_cast at this ⊢
    exact this
  · have := hbound false
    simp only [boolToRat, Bool.false_eq_true, ↓reduceIte, hW] at this ⊢
    push_cast at this ⊢
    exact this
  · have h1 : β * g ^ 2 = step j * g := by rw [pow_two, ← mul_assoc, hβg]
    have h2 : (β : ℝ) * (g : ℝ) ^ 2 = step j * g := by exact_mod_cast h1
    rw [h2, hK']
    push_cast
    ring

/-- `exp_round_le` on average. -/
private theorem round_mean {g β κ A B p ρ : ℚ} (hβ : 0 < β) (hβg : β * g ≤ 1 / 8) (hg : 1 ≤ g)
    (hκ : 1 ≤ κ ∧ κ ≤ 2 * g) (hp : ρ - p = κ * A / g) :
    A ^ 2 + 4 / 5 * B ^ 2 - β * g ^ 2 / 4 ≤
      ρ * (2 * g * A * (1 - p) - A ^ 2 + B ^ 2 - β * (g * (1 - p) - (A + B)) ^ 2) +
        (1 - ρ) * (2 * g * A * (0 - p) - A ^ 2 + B ^ 2 - β * (g * (0 - p) - (A + B)) ^ 2) := by
  have hg0 : 0 < g := by linarith
  set r := κ - 1 with hr
  have hr0 : 0 ≤ r := by linarith [hκ.1]
  have hgA : g * (ρ - p) = (r + 1) * A := by
    rw [hp, hr]
    field_simp
    ring
  have hid : ρ * (2 * g * A * (1 - p) - A ^ 2 + B ^ 2 - β * (g * (1 - p) - (A + B)) ^ 2) +
      (1 - ρ) * (2 * g * A * (0 - p) - A ^ 2 + B ^ 2 - β * (g * (0 - p) - (A + B)) ^ 2) =
        (2 * r + 1) * A ^ 2 + B ^ 2 - β * (g ^ 2 * (ρ * (1 - ρ)) + (r * A - B) ^ 2) := by
    have h3 : r * A - B = g * (ρ - p) - (A + B) := by rw [hgA]; ring
    have h4 : (2 * r + 1) * A ^ 2 = 2 * A * (g * (ρ - p)) - A ^ 2 := by rw [hgA]; ring
    rw [h3, h4]
    ring
  have hβ1 : β ≤ 1 / 8 := le_trans (le_mul_of_one_le_right hβ.le hg) hβg
  have h5 : β * (r * A - B) ^ 2 ≤ 2 * r * A ^ 2 + B ^ 2 / 7 := by
    have hβr : β * r ≤ 1 / 4 := by nlinarith [hκ.2]
    have h6 : (r * A - B) ^ 2 ≤ 8 * r ^ 2 * A ^ 2 + 8 / 7 * B ^ 2 := by
      nlinarith [sq_nonneg (7 * (r * A) + B)]
    have h7 := mul_le_mul_of_nonneg_left h6 hβ.le
    have h8 : β * (8 * r ^ 2 * A ^ 2) ≤ 2 * r * A ^ 2 := by
      have : 8 * (β * r) * (r * A ^ 2) ≤ 2 * (r * A ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h9 : β * (8 / 7 * B ^ 2) ≤ B ^ 2 / 7 := by
      have := mul_le_mul_of_nonneg_right hβ1 (by positivity : 0 ≤ 8 / 7 * B ^ 2)
      linarith
    linarith
  have h6 : β * (g ^ 2 * (ρ * (1 - ρ))) ≤ β * g ^ 2 / 4 := by
    have h7 : ρ * (1 - ρ) ≤ 1 / 4 := by nlinarith [sq_nonneg (ρ - 1 / 2)]
    have := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ β * g ^ 2)
    linarith
  rw [hid, mul_add]
  linarith [sq_nonneg B]

/-- The same on average. There is nothing to pay for confidence, so all of the forecast's squared
error is covered. -/
private theorem bet_round_mean {s : Holdings J} (hs : Sound s) {g α u ρ : ℚ} {step : J → ℚ} {j : J}
    (hg : 1 ≤ g) (ha : 0 < step j ∧ step j ≤ 1 / 8) (hα : 1 / g ≤ 1 - α ∧ 1 - α ≤ 2)
    (hu : 0 ≤ u ∧ u ≤ 1) (hρ : ρ = (1 - α) * u + α * price s) (hρ1 : 0 ≤ ρ ∧ ρ ≤ 1) {V : ℚ}
    (hV : 0 < V) (K : ℚ) {Φ : Bool → ℝ}
    (hΦ : ∀ b, Φ b = ((K + g / step j * (moved g step s (boolToRat b) j - u) ^ 2 : ℚ) : ℝ) -
      2 * g ^ 2 * Real.log (V * (1 + bet g s (boolToRat b) j) : ℚ)) :
    (ρ : ℝ) * Φ true + (1 - ρ) * Φ false ≤
      ((K + (g / step j * ((s j).1 - u) ^ 2 - (price s - u) ^ 2 - 4 / 5 * ((s j).1 - u) ^ 2 +
        step j * g / 4) : ℚ) : ℝ) - 2 * g ^ 2 * Real.log (V : ℚ) := by
  obtain ⟨ha0, ha1⟩ := ha
  have hg0 : 0 < g := by linarith
  obtain ⟨hκ, hshift⟩ := chance_shift hg hα hρ
  have hβg : step j / g * g = step j := div_mul_cancel₀ _ hg0.ne'
  have h1 := mul_le_mul_of_nonneg_left (one_answer (u := u) (V := V) hs hg ha0 hu
    ⟨zero_le_one, le_rfl⟩ hV) (Rat.cast_nonneg (K := ℝ).mpr hρ1.1)
  have h2 := mul_le_mul_of_nonneg_left (one_answer (u := u) (V := V) hs hg ha0 hu
    ⟨le_rfl, zero_le_one⟩ hV) (by exact_mod_cast sub_nonneg.mpr hρ1.2 : (0 : ℝ) ≤ 1 - ρ)
  have hmean := round_mean (B := (s j).1 - u) (div_pos ha0 hg0) (hβg.le.trans ha1) hg hκ hshift
  have h3 := (Rat.cast_le (K := ℝ)).mpr hmean
  have h4 : step j / g * g ^ 2 = step j * g := by rw [pow_two, ← mul_assoc, hβg]
  rw [h4] at h3
  rw [hΦ, hΦ]
  simp only [boolToRat, ↓reduceIte, Bool.false_eq_true]
  generalize Real.log (V * (1 + bet g s 1 j) : ℚ) = L₁ at *
  generalize Real.log (V * (1 + bet g s 0 j) : ℚ) = L₀ at *
  generalize Real.log (V : ℚ) = L at *
  generalize g / step j * (moved g step s 1 j - u) ^ 2 = M₁ at *
  generalize g / step j * (moved g step s 0 j - u) ^ 2 = M₀ at *
  generalize g / step j * ((s j).1 - u) ^ 2 = M at *
  generalize 2 * g * (u - price s) * (1 - price s) - (u - price s) ^ 2 + ((s j).1 - u) ^ 2 -
    step j / g * (g * (1 - price s) - (u - price s + ((s j).1 - u))) ^ 2 = W₁ at *
  generalize 2 * g * (u - price s) * (0 - price s) - (u - price s) ^ 2 + ((s j).1 - u) ^ 2 -
    step j / g * (g * (0 - price s) - (u - price s + ((s j).1 - u))) ^ 2 = W₀ at *
  push_cast at h1 h2 h3 ⊢
  linarith

end Round

/-! ## §2. Every stretch of askings has its own guarantee -/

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

/-- Errors of the forecasts for question `i` from asking number `m` on, times `σ`, and the present
error of tracker `j`, less an allowance for its error at the start, for the moves of the value and
for noise. -/
private def account (σ : ℚ) (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (val : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (j : J) (m T : ℕ)
    (h : Fin T → Bool) : ℚ :=
  σ * later q i m (sqError q gain step bits val) T h -
    3 / 4 * later q i (m + 1) (fun t h₀ => fee (step j) (gain i) (shift q val val t h₀)) T h -
      step j * gain i / 4 * later q i m (fun _ _ => 1) T h -
        gain i / step j * entry q gain step bits val i j m T h +
          gain i / step j * if asked (one q) i T h ≤ m then 0 else
            ((market q gain step bits sharing T h i j).1 - lastSeen q val T h i) ^ 2

/-- What the virtual tracker has won, on a logarithmic scale. -/
private noncomputable def won (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (i : ι) (j : J) (m T : ℕ) (h : Fin T → Bool) : ℝ :=
  Real.log (purse q gain step bits i j m T h : ℚ) -
    Real.log ((1 / 2) ^ bits j / ((m + 1) * (m + 2)) : ℚ)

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
private theorem skip_round (σ : ℚ) (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (val : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (j : J) (m T : ℕ)
    (h₀ : Fin T → Bool) (b : Bool) (h : i = q T h₀ → asked (one q) i T h₀ < m) :
    account σ q gain step bits val i j m (T + 1) (Fin.snoc h₀ b) =
        account σ q gain step bits val i j m T h₀ ∧
      won q gain step bits i j m (T + 1) (Fin.snoc h₀ b) = won q gain step bits i j m T h₀ := by
  by_cases hq : i = q T h₀
  · have hmem : i ∈ one q T h₀ := Finset.mem_singleton.mpr hq
    have hm := h hq
    have h1 : ¬ m ≤ asked (one q) i T h₀ := not_le.mpr hm
    have h2 : ¬ m + 1 ≤ asked (one q) i T h₀ := by omega
    have h3 : asked (one q) i T h₀ ≠ m := by omega
    have h4 : asked (one q) i T h₀ + 1 ≤ m := hm
    constructor
    · simp only [account, later, entry, asked_snoc, total_snoc, ite_eq_left hmem, h1, h2, h3, h4,
        hm.le, ↓reduceIte, add_zero]
    · simp only [won, purse_snoc, h1, and_false, ↓reduceIte, mul_one]
  · have hne : i ∉ one q T h₀ := fun h => hq (Finset.mem_singleton.mp h)
    constructor
    · simp only [account, later, entry, asked_snoc, total_snoc, lastSeen_snoc, market_snoc,
        ite_eq_right hne, add_zero, hq, ↓reduceIte]
    · simp only [won, purse_snoc, hq, false_and, ↓reduceIte, mul_one]

/-- What a round that counts adds before the answer is known, for a value `u`. -/
private def before_answer (σ : ℚ) (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (val : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (j : J) (m T : ℕ)
    (h₀ : Fin T → Bool) (u : ℚ) : ℚ :=
  σ * (later q i m (sqError q gain step bits val) T h₀ + sqError q gain step bits val T h₀) -
    3 / 4 * (later q i (m + 1) (fun t h₀ => fee (step j) (gain i) (shift q val val t h₀)) T h₀ +
      if m + 1 ≤ asked (one q) i T h₀ then fee (step j) (gain i) (shift q val val T h₀) else 0) -
    step j * gain i / 4 * (later q i m (fun _ _ => 1) T h₀ + 1) -
    gain i / step j * (entry q gain step bits val i j m T h₀ + if asked (one q) i T h₀ = m then
      ((market q gain step bits sharing T h₀ i j).1 - u) ^ 2 else 0)

/-- A round that counts. -/
private theorem count_round (σ : ℚ) (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (val : (t : ℕ) → (Fin t → Bool) → ℚ) {i : ι} (j : J) {m T : ℕ}
    {h₀ : Fin T → Bool} (b : Bool) (hq : i = q T h₀) (hm : m ≤ asked (one q) i T h₀) {u : ℚ}
    (hu : val T h₀ = u) :
    account σ q gain step bits val i j m (T + 1) (Fin.snoc h₀ b) =
        before_answer σ q gain step bits val i j m T h₀ u +
          gain i / step j * (moved (gain i) step (market q gain step bits sharing T h₀ i)
            (boolToRat b) j - u) ^ 2 ∧
      won q gain step bits i j m (T + 1) (Fin.snoc h₀ b) =
        Real.log (purse q gain step bits i j m T h₀ * (1 + bet (gain i)
          (market q gain step bits sharing T h₀ i) (boolToRat b) j) : ℚ) -
            Real.log ((1 / 2) ^ bits j / ((m + 1) * (m + 2)) : ℚ) := by
  have hmem : i ∈ one q T h₀ := Finset.mem_singleton.mpr hq
  have h1 : ¬ asked (one q) i T h₀ + 1 ≤ m := by omega
  have h2 : (market q gain step bits sharing (T + 1) (Fin.snoc h₀ b) i j).1 =
      moved (gain i) step (market q gain step bits sharing T h₀ i) (boolToRat b) j := by
    rw [market_snoc, ite_eq_left hq]
    rfl
  constructor
  · rw [account, before_answer, h2, lastSeen_snoc, ite_eq_left hq, asked_snoc, ite_eq_left hmem,
      ite_eq_right h1, ← hu]
    simp only [later, entry, total_snoc, ite_eq_left hmem, ite_eq_left hm]
  · rw [won, purse_snoc, ite_eq_left ⟨hq, hm⟩]

variable [Nonempty J]

/-- What is known before the answer in a round that counts: the value `u`, the chance of a yes, and
that the moves of the value have been paid for. -/
private theorem before_round {q : (t : ℕ) → (Fin t → Bool) → ι} {gain α : ι → ℚ} {step : J → ℚ}
    (bits : J → ℕ) {val : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hstep : ∀ j, 0 < step j ∧ step j ≤ 1 / 8) (hg : ∀ i, 1 ≤ gain i)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q val val α Y) (hval : ∀ t h₀, 0 ≤ val t h₀ ∧ val t h₀ ≤ 1) {i : ι} (j : J)
    {m T : ℕ} {h₀ : Fin T → Bool} (hq : i = q T h₀) (hm : m ≤ asked (one q) i T h₀) (σ : ℚ) :
    let s := market q gain step bits sharing T h₀ i
    let ρ := Y T h₀ (quote q gain step bits sharing T h₀)
    let u := val T h₀
    ρ = (1 - α i) * u + α i * price s ∧ (0 ≤ ρ ∧ ρ ≤ 1) ∧
      before_answer σ q gain step bits val i j m T h₀ u + (gain i / step j * ((s j).1 - u) ^ 2 -
        σ * (price s - u) ^ 2 - 4 / 5 * ((s j).1 - u) ^ 2 + step j * gain i / 4) ≤
          account σ q gain step bits val i j m T h₀ := by
  intro s ρ u
  have hsound : Sound s := market_sound q hg step bits sharing_bounds T h₀ i
  have hg0 : 0 < gain i := by linarith [hg i]
  have hpu := price_in_unit hsound
  have hquote : quote q gain step bits sharing T h₀ = price s := by rw [quote, ← hq]
  obtain ⟨u', hu', hYu⟩ := hanch T h₀ _ hpu.1 hpu.2
  have huv : u' = u := le_antisymm hu'.2 hu'.1
  rw [huv, ← hq] at hYu
  have huu : 0 ≤ u ∧ u ≤ 1 := hval T h₀
  have hpay := last_error_le (B := (s j).1 - u) (B' := (s j).1 - lastSeen q val T h₀ i)
    (w := shift q val val T h₀) (hstep j).1 hg0
    (abs_le.mpr ⟨by linarith [(hsound j).1.1, huu.2], by linarith [(hsound j).1.2, huu.1]⟩)
    (shift_nonneg _ _ _ _ _) hm fun hlt => by
      rw [shift, ← hq, ite_eq_right (by omega), max_self, abs_sub_comm (val T h₀)]
      exact le_of_eq (congrArg abs (by ring))
  refine ⟨?_, ?_, ?_⟩
  · simp only [ρ]
    rw [hquote, hYu]
  · simp only [ρ]
    rw [hquote]
    exact hY T h₀ _ hpu.1 hpu.2
  · rw [account, before_answer, sqError, hquote]
    change _ ≤ _ + gain i / step j * if asked (one q) i T h₀ ≤ m then 0 else
      ((s j).1 - lastSeen q val T h₀ i) ^ 2
    change _ - gain i / step j * (_ + if asked (one q) i T h₀ = m then ((s j).1 - u) ^ 2 else 0) +
      _ ≤ _
    linarith

/-- What the exponential argument controls. -/
private noncomputable def balance (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (val : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (j : J) (m T : ℕ)
    (h : Fin T → Bool) : ℝ :=
  (2 / (5 * gain i ^ 2) * account (3 / 4) q gain step bits val i j m T h : ℚ) -
    4 / 5 * won q gain step bits i j m T h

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
  · have hskip := fun b => skip_round (3 / 4) q gain step bits val i j m T h₀ b hcount
    simp only [balance, (hskip true).1, (hskip true).2, (hskip false).1, (hskip false).2]
    linarith
  push Not at hcount
  obtain ⟨hq, hm⟩ := hcount
  have hsound : Sound (market q gain step bits sharing T h₀ i) :=
    market_sound q hg step bits sharing_bounds T h₀ i
  obtain ⟨hρ, hρ1, hfinal⟩ := before_round bits hstep hg hY hanch hval j hq hm (3 / 4)
  have hP0 := purse_pos q hg step bits i j m T h₀
  set V₀ : ℝ := Real.log ((1 / 2) ^ bits j / ((m + 1) * (m + 2)) : ℚ) with hV₀
  set c : ℚ := 2 / (5 * gain i ^ 2) with hc
  have hround := bet_round hsound (hg i) (hstep j) (hα i) (hval T h₀) hρ hρ1 hP0
    (c * before_answer (3 / 4) q gain step bits val i j m T h₀ (val T h₀)) (Ψ := fun b =>
      balance q gain step bits val i j m (T + 1) (Fin.snoc h₀ b) - 4 / 5 * V₀) fun b => by
    obtain ⟨h1, h2⟩ := count_round (3 / 4) q gain step bits val j b hq hm (u := val T h₀) rfl
    simp only [balance]
    rw [h1, h2, ← hV₀, ← hc, mul_add]
    ring
  -- Both sides carry the same factor for the starting wealth.
  have hshift : ∀ y : ℝ, Real.exp y = Real.exp (y - 4 / 5 * V₀) * Real.exp (4 / 5 * V₀) :=
    fun y => by rw [← Real.exp_add]; ring_nf
  rw [hshift (balance _ _ _ _ _ _ _ _ _ (Fin.snoc h₀ true)),
    hshift (balance _ _ _ _ _ _ _ _ _ (Fin.snoc h₀ false)), hshift (balance _ _ _ _ _ _ _ _ _ h₀),
    ← mul_assoc, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right (hround.trans (Real.exp_le_exp.mpr ?_)) (Real.exp_pos _).le
  have h1 := (Rat.cast_le (K := ℝ)).mpr
    (mul_le_mul_of_nonneg_left hfinal (by positivity : 0 ≤ c))
  rw [mul_add] at h1
  rw [balance, won, ← hV₀, ← hc]
  linarith

/-- The virtual tracker never holds more than `1`, so its winnings are limited by its start. -/
private theorem won_le {q : (t : ℕ) → (Fin t → Bool) → ι} {gain : ι → ℚ} {step : J → ℚ}
    {bits : J → ℕ} (hbits : ∑ j, (1 / 2 : ℚ) ^ bits j ≤ 1) (hg : ∀ i, 1 ≤ gain i) (i : ι) (j : J)
    (m T : ℕ) (h : Fin T → Bool) :
    won q gain step bits i j m T h ≤ 7 / 10 * ((bits j : ℝ) + dateBits m) := by
  have h1 : Real.log (purse q gain step bits i j m T h : ℚ) ≤ 0 :=
    Real.log_nonpos (by exact_mod_cast (purse_pos q hg step bits i j m T h).le)
      (by exact_mod_cast purse_le_one q hg step hbits i j m T h)
  have h2 : (1 / 2 : ℚ) ^ (bits j + dateBits m) ≤ (1 / 2) ^ bits j / ((m + 1) * (m + 2)) := by
    rw [pow_add, one_div_pow 2 (dateBits m), mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (dateBits_ge m)
  have h3 : ((1 / 2 : ℝ)) ^ (bits j + dateBits m) ≤
      ((1 / 2) ^ bits j / ((m + 1) * (m + 2)) : ℚ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h2
    push_cast at this ⊢
    exact this
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow, one_div, Real.log_inv] at h4
  push_cast at h4
  have h5 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] :
    Real.log 2 ≤ 7 / 10) (by positivity : (0 : ℝ) ≤ (bits j : ℝ) + dateBits m)
  rw [won]
  push_cast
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

omit [Nonempty J] in
private theorem account_zero (σ : ℚ) (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ)
    (step : J → ℚ) (bits : J → ℕ) (val : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (j : J) (m : ℕ)
    (h : Fin 0 → Bool) : account σ q gain step bits val i j m 0 h = 0 := by
  simp [account, later, entry, total, adaptQueryMartSum, asked]

omit [Nonempty J] in
private theorem won_zero (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (i : ι) (j : J) (m : ℕ) (h : Fin 0 → Bool) :
    won q gain step bits i j m 0 h = 0 := by
  rw [won, purse, sub_self]

/-- **The Average Error Over Every Stretch**: the setting of `stretch_error_le`, but for the
expected squared errors of the forecasts for question `i` from asking number `m` on. With
`a = step j` and `g = gain i` they add up to at most the expected sum of
1. `a * g / 4` for each asking, for noise,
2. three quarters of a `fee` for each move of the value between two of these askings,
3. `g / a` times the squared error of tracker `j` at the start of the stretch,

plus `7 / 5 * g ^ 2` for each bit of `bits j` and of `dateBits m`. There is no price for confidence.
-/
theorem stretch_mean_error_le {q : (t : ℕ) → (Fin t → Bool) → ι} {gain α : ι → ℚ} {step : J → ℚ}
    {bits : J → ℕ} {val : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hstep : ∀ j, 0 < step j ∧ step j ≤ 1 / 8) (hbits : ∑ j, (1 / 2 : ℚ) ^ bits j ≤ 1)
    (hg : ∀ i, 1 ≤ gain i) (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q val val α Y) (hval : ∀ t h₀, 0 ≤ val t h₀ ∧ val t h₀ ≤ 1) (i : ι) (j : J)
    (m T : ℕ) :
    let F := quote q gain step bits sharing
    let P := law (fun t h₀ => Y t h₀ (F t h₀)) T
    ∑ h, P h * ∑ t ∈ window q i m T h, (F t (before h t) - val t (before h t)) ^ 2 ≤
      ∑ h, P h * (step j * gain i * (window q i m T h).card / 4 +
        3 / 4 * ∑ t ∈ window q i (m + 1) T h,
          fee (step j) (gain i) (shift q val val t (before h t)) +
            gain i / step j * entry q gain step bits val i j m T h) +
              7 / 5 * gain i ^ 2 * (bits j + dateBits m) := by
  intro F P
  have hM := fun t h₀ i => market_sound q hg step bits sharing_bounds t h₀ i
  have hr : ∀ t h₀, 0 ≤ Y t h₀ (F t h₀) ∧ Y t h₀ (F t h₀) ≤ 1 := fun t h₀ =>
    hY t h₀ _ (price_in_unit (hM t h₀ _)).1 (price_in_unit (hM t h₀ _)).2
  have hg0 : 0 < gain i := by linarith [hg i]
  let ledger : (t : ℕ) → (Fin t → Bool) → ℝ := fun t h =>
    (account 1 q gain step bits val i j m t h : ℚ) -
      2 * (gain i : ℝ) ^ 2 * won q gain step bits i j m t h
  -- On average the ledger never rises.
  have hround : ∀ t (h₀ : Fin t → Bool), (Y t h₀ (F t h₀) : ℝ) * ledger (t + 1) (Fin.snoc h₀ true) +
      (1 - Y t h₀ (F t h₀)) * ledger (t + 1) (Fin.snoc h₀ false) ≤ ledger t h₀ := fun t h₀ => by
    by_cases hcount : i = q t h₀ → asked (one q) i t h₀ < m
    · have hskip := fun b => skip_round 1 q gain step bits val i j m t h₀ b hcount
      simp only [ledger, (hskip true).1, (hskip true).2, (hskip false).1, (hskip false).2]
      linarith
    push Not at hcount
    obtain ⟨hq, hm⟩ := hcount
    obtain ⟨hρ, hρ1, hfinal⟩ := before_round bits hstep hg hY hanch hval j hq hm 1
    have hP0 := purse_pos q hg step bits i j m t h₀
    set V₀ : ℝ := Real.log ((1 / 2) ^ bits j / ((m + 1) * (m + 2)) : ℚ) with hV₀
    have h1 := bet_round_mean (hM t h₀ i) (hg i) (hstep j) (hα i) (hval t h₀) hρ hρ1 hP0
      (before_answer 1 q gain step bits val i j m t h₀ (val t h₀)) (Φ := fun b =>
        ledger (t + 1) (Fin.snoc h₀ b) - 2 * (gain i : ℝ) ^ 2 * V₀) fun b => by
      obtain ⟨h1, h2⟩ := count_round 1 q gain step bits val j b hq hm (u := val t h₀) rfl
      simp only [ledger]
      rw [h1, h2, ← hV₀]
      ring
    have h2 := (Rat.cast_le (K := ℝ)).mpr hfinal
    rw [one_mul] at h2
    have h3 : ledger t h₀ = (account 1 q gain step bits val i j m t h₀ : ℚ) -
        2 * (gain i : ℝ) ^ 2 * (Real.log (purse q gain step bits i j m t h₀ : ℚ) - V₀) := rfl
    rw [h3]
    linarith
  have hmean : ∀ t, ∑ h, (law (fun t h₀ => Y t h₀ (F t h₀)) t h : ℝ) * ledger t h ≤ 0 := fun t => by
    induction t with
    | zero =>
      rw [Fintype.sum_unique]
      simp [ledger, account_zero, won_zero]
    | succ t ih =>
      rw [sum_law_succ_real]
      exact (Finset.sum_le_sum fun h₀ _ => mul_le_mul_of_nonneg_left (hround t h₀)
        (Rat.cast_nonneg.mpr (law_nonneg hr t h₀))).trans ih
  have hlater : ∀ m' f (h : Fin T → Bool), later q i m' f T h =
      ∑ t ∈ window q i m' T h, f t (before h t) := fun m' f h => by
    have := later_prefix q i m' f (le_refl T) h
    rwa [pathPrefix_refl] at this
  have hpoint : ∀ h : Fin T → Bool,
      ((∑ t ∈ window q i m T h, (F t (before h t) - val t (before h t)) ^ 2 : ℚ) : ℝ) ≤
        ((step j * gain i * (window q i m T h).card / 4 + 3 / 4 * ∑ t ∈ window q i (m + 1) T h,
          fee (step j) (gain i) (shift q val val t (before h t)) +
            gain i / step j * entry q gain step bits val i j m T h +
              7 / 5 * gain i ^ 2 * (bits j + dateBits m) : ℚ) : ℝ) + ledger T h := fun h => by
    have hacc : ∑ t ∈ window q i m T h, (F t (before h t) - val t (before h t)) ^ 2 ≤
        step j * gain i * (window q i m T h).card / 4 + 3 / 4 * ∑ t ∈ window q i (m + 1) T h,
          fee (step j) (gain i) (shift q val val t (before h t)) +
            gain i / step j * entry q gain step bits val i j m T h +
              account 1 q gain step bits val i j m T h := by
      have h1 : 0 ≤ gain i / step j * if asked (one q) i T h ≤ m then 0 else
          ((market q gain step bits sharing T h i j).1 - lastSeen q val T h i) ^ 2 := by
        refine mul_nonneg (div_nonneg hg0.le (hstep j).1.le) ?_
        split_ifs <;> positivity
      rw [account, hlater, hlater, hlater, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul]
      change ∑ t ∈ window q i m T h, sqError q gain step bits val t (before h t) ≤ _
      linarith
    have h2 := (Rat.cast_le (K := ℝ)).mpr hacc
    have h3 := mul_le_mul_of_nonneg_left (won_le (step := step) hbits hg i j m T h (q := q))
      (by positivity : (0 : ℝ) ≤ 2 * (gain i : ℝ) ^ 2)
    simp only [ledger]
    push_cast at h2 ⊢
    linarith
  -- Average over all answers.
  have havg : ∀ L R : (Fin T → Bool) → ℚ, (∀ h, (L h : ℝ) ≤ R h + ledger T h) →
      ∑ h, P h * L h ≤ ∑ h, P h * R h := fun L R hLR => by
    have h1 := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hLR h) (Rat.cast_nonneg (K := ℝ).mpr (law_nonneg hr T h))
    simp only [mul_add, Finset.sum_add_distrib] at h1
    have h2 := h1.trans (add_le_add_right (hmean T) _)
    rw [add_zero] at h2
    exact_mod_cast h2
  refine (havg _ _ hpoint).trans (le_of_eq ?_)
  calc _ = ∑ h, (P h * (step j * gain i * (window q i m T h).card / 4 +
        3 / 4 * ∑ t ∈ window q i (m + 1) T h,
          fee (step j) (gain i) (shift q val val t (before h t)) +
            gain i / step j * entry q gain step bits val i j m T h) +
              P h * (7 / 5 * gain i ^ 2 * (bits j + dateBits m))) :=
        Finset.sum_congr rfl fun h _ => mul_add _ _ _
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, show ∑ h, P h = 1 from law_sum_one _ T,
          one_mul]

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
4. `5 / 2 * g ^ 2` for each bit of confidence, and `17 / 4 * g ^ 2` for each bit of `bits j` and of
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
                  5 / 2 * gain i ^ 2 * (ℓ i + 17 / 10 * (bits j + dateBits m)) := by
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
  · simp only [balance, account_zero, won_zero, mul_zero, Rat.cast_zero, sub_self, le_refl]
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
    have hwon := won_le (step := step) hbits hg i j m e (pathPrefix he h) (q := q)
    have h2 : 2 / (5 * gain i ^ 2) * account (3 / 4) q gain step bits val i j m e
        (pathPrefix he h) ≤ 7 / 10 * ℓ i + 63 / 50 * (bits j + dateBits m) := by
      rw [← Rat.cast_le (K := ℝ)]
      simp only [balance] at h1
      push_cast at h1 ⊢
      linarith
    rw [account, later_prefix, later_prefix, later_prefix, div_mul_eq_mul_div,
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

end Rati.Values.TrackerMarket
