/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.RunningAverage

/-!
# Following Values That Change

`RunningAverage` learns a value that stays put. A learner's values may change while they are being
taught, also because of the teaching. A running average then falls behind, since it gives old
answers as much weight as new ones. Here each question is forecast by an average that moves a fixed
fraction towards every answer and so forgets old ones.

## Results

* **`tracking_error_le`**: with adaptively chosen questions, the squared errors of a question's
  forecasts add up to at most a noise term proportional to the step, a `toll` for each move of the
  value, and constants for starting out and for confidence. A move may depend on earlier answers
  and forecasts. Steady drift and sudden jumps are charged differently, whichever is cheaper.
* **`speed_limit`**: to follow a value to within about `ε`, it is enough that it moves at most
  `ε ^ 3 / gain ^ 2` between consecutive askings.
* **`error_at_any_moment`**: when the questions follow a schedule fixed in advance, a bound on the
  expected squared error of every question at every moment, asked or not.
* **`following_beats_averaging`**: when a value jumps, the errors of a running average grow with the
  length of the run, and those of a tracker do not.

One inequality for a single round, `exp_round_le`, is behind `tracking_error_le` here and behind the
market in `TrackerMarket`. `QuestionBudget` shows that a speed of order `ε ^ 3` is the most that
following to within `ε` allows.

## What is not covered

The step has to be chosen with the speed of change in mind. `TrackerMarket` removes this for values
that are single numbers, also when the speed itself changes. When the questions are chosen from the
answers, the bounds concern the sum of a question's squared errors, not its error at one chosen
moment.
-/

namespace Rati.Values.DriftingValues

open scoped BigOperators
open Rati.LogicalInduction.AdaptiveBanditOmniprediction
open Rati.LogicalInduction.PerformativeOmniprediction
open Rati.Values.RareQuestions Rati.Values.RunningAverage

/-! ## §1. A tracker for each question, and how much the values move -/

section Track

variable {ι : Type*} [DecidableEq ι]

/-- Estimates of all questions' current values. Each starts at `1 / 2`, and an answer to question
`i` moves its estimate the fixed fraction `step i` of the way towards the answer. Old answers are
forgotten geometrically, over about `1 / step i` askings. -/
def tracked (q : (t : ℕ) → (Fin t → Bool) → ι) (step : ι → ℚ) :
    (t : ℕ) → (Fin t → Bool) → ι → ℚ
  | 0, _ => fun _ => 1 / 2
  | t + 1, h =>
    let P := tracked q step t (Fin.init h)
    fun i => P i + if i = q t (Fin.init h) then
      step i * (boolToRat (h (Fin.last t)) - P i) else 0

/-- The forecast is the current estimate of the question being asked. -/
def follow (q : (t : ℕ) → (Fin t → Bool) → ι) (step : ι → ℚ) (t : ℕ) (h : Fin t → Bool) : ℚ :=
  tracked q step t h (q t h)

theorem tracked_snoc (q : (t : ℕ) → (Fin t → Bool) → ι) (step : ι → ℚ) (t : ℕ)
    (h₀ : Fin t → Bool) (b : Bool) (i : ι) :
    tracked q step (t + 1) (Fin.snoc h₀ b) i = tracked q step t h₀ i +
      if i = q t h₀ then step i * (boolToRat b - tracked q step t h₀ i) else 0 := by
  conv_lhs => unfold tracked
  simp only [Fin.init_snoc, Fin.snoc_last]

theorem tracked_in_unit (q : (t : ℕ) → (Fin t → Bool) → ι) {step : ι → ℚ}
    (ha : ∀ i, 0 < step i ∧ step i ≤ 1 / 2) (t : ℕ) (h : Fin t → Bool) (i : ι) :
    0 ≤ tracked q step t h i ∧ tracked q step t h i ≤ 1 := by
  induction t with
  | zero => simp only [tracked]; norm_num
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [tracked_snoc]
    have hP := ih h₀
    split_ifs
    · have hai := ha i
      have hb := boolToRat_in_unit b
      constructor <;> nlinarith
    · rwa [add_zero]

/-- What `x` was when question `i` was last asked, or `1 / 2` if it has not been asked. -/
def lastSeen (q : (t : ℕ) → (Fin t → Bool) → ι) (x : (t : ℕ) → (Fin t → Bool) → ℚ) :
    (t : ℕ) → (Fin t → Bool) → ι → ℚ
  | 0, _ => fun _ => 1 / 2
  | t + 1, h => fun i =>
    if i = q t (Fin.init h) then x t (Fin.init h) else lastSeen q x t (Fin.init h) i

theorem lastSeen_snoc (q : (t : ℕ) → (Fin t → Bool) → ι) (x : (t : ℕ) → (Fin t → Bool) → ℚ)
    (t : ℕ) (h₀ : Fin t → Bool) (b : Bool) (i : ι) :
    lastSeen q x (t + 1) (Fin.snoc h₀ b) i =
      if i = q t h₀ then x t h₀ else lastSeen q x t h₀ i := by
  conv_lhs => unfold lastSeen
  simp only [Fin.init_snoc]

/-- How far the value interval `[lo, hi]` of the question asked has moved since that question was
last asked. The first time it is `0`. -/
def shift (q : (t : ℕ) → (Fin t → Bool) → ι) (lo hi : (t : ℕ) → (Fin t → Bool) → ℚ) (t : ℕ)
    (h₀ : Fin t → Bool) : ℚ :=
  if asked (one q) (q t h₀) t h₀ = 0 then 0 else
    max |lo t h₀ - lastSeen q lo t h₀ (q t h₀)| |hi t h₀ - lastSeen q hi t h₀ (q t h₀)|

/-- What a move of size `w` costs with step `a` and gain `g`. The tracker follows a value that moves
by `w` per asking at a distance of about `r = g * w / a`, and pays `2 * r ^ 2` for each such move. A
sudden large move costs at most `2 * r`. -/
def toll (a g w : ℚ) : ℚ := 2 * min (g * w / a) ((g * w / a) ^ 2)

/-- The response is anchored to an interval that may change from round to round: at round `t` a yes
has chance `(1 - α) * u + α * p` for some `u` in `[lo t h₀, hi t h₀]`, where `p` is the forecast and
`α` belongs to the question asked. The interval may depend on earlier answers, so the asking itself
may change it. -/
def AnchoredNow (q : (t : ℕ) → (Fin t → Bool) → ι) (lo hi : (t : ℕ) → (Fin t → Bool) → ℚ)
    (α : ι → ℚ) (Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ) : Prop :=
  ∀ t h₀ p, 0 ≤ p → p ≤ 1 → ∃ u, (lo t h₀ ≤ u ∧ u ≤ hi t h₀) ∧
    Y t h₀ p = (1 - α (q t h₀)) * u + α (q t h₀) * p

/-- Squared distance of the round's forecast to the current value interval. -/
def lag (q : (t : ℕ) → (Fin t → Bool) → ι) (step : ι → ℚ)
    (lo hi : (t : ℕ) → (Fin t → Bool) → ℚ) (t : ℕ) (h₀ : Fin t → Bool) : ℚ :=
  distToInterval (lo t h₀) (hi t h₀) (follow q step t h₀) ^ 2

theorem dist_shift (lo hi lo' hi' x : ℚ) : distToInterval lo' hi' x ≤
    distToInterval lo hi x + max |lo' - lo| |hi' - hi| := by
  have h1 := le_max_left |lo' - lo| |hi' - hi|
  have h2 := le_max_right |lo' - lo| |hi' - hi|
  have h3 := distToInterval_nonneg lo hi x
  have h4 : lo - x ≤ distToInterval lo hi x := (le_max_left _ _).trans (le_max_right _ _)
  have h5 : x - hi ≤ distToInterval lo hi x := (le_max_right _ _).trans (le_max_right _ _)
  refine max_le (by linarith [abs_nonneg (lo' - lo)]) (max_le ?_ ?_)
  · linarith [le_abs_self (lo' - lo)]
  · linarith [neg_abs_le (hi' - hi)]

theorem tracked_of_not_asked (q : (t : ℕ) → (Fin t → Bool) → ι) (step : ι → ℚ) {i : ι} {T : ℕ}
    {h : Fin T → Bool} (h0 : asked (one q) i T h = 0) : tracked q step T h i = 1 / 2 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    rw [asked_snoc] at h0
    have hq : i ≠ q T h₀ := fun hq => by
      rw [ite_eq_left (Finset.mem_singleton.mpr hq)] at h0
      omega
    rw [tracked_snoc, ite_eq_right hq, add_zero]
    exact ih (by omega)

theorem lastSeen_meets_unit {q : (t : ℕ) → (Fin t → Bool) → ι}
    {lo hi : (t : ℕ) → (Fin t → Bool) → ℚ} (hv : ∀ t h₀, lo t h₀ ≤ 1 ∧ 0 ≤ hi t h₀) (i : ι) (T : ℕ)
    (h : Fin T → Bool) : lastSeen q lo T h i ≤ 1 ∧ 0 ≤ lastSeen q hi T h i := by
  induction T with
  | zero => simp only [lastSeen]; norm_num
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    rw [lastSeen_snoc, lastSeen_snoc]
    split_ifs
    · exact hv T h₀
    · exact ih h₀

private theorem round_quadratic {g β κ A B y : ℝ} (hβ : 0 < β) (hβg : β * g ≤ 1 / 8) (hg : 1 ≤ g)
    (hκ : 1 ≤ κ) (hκg : κ ≤ 2 * g) :
    3 / 4 * A ^ 2 + 4 / 5 * B ^ 2 + β * ((κ - 1) * A - B) ^ 2 +
      1 / 20 * (2 * (A * (1 - β * (κ - 1)) + β * B) - β * y) ^ 2 ≤
        (2 * κ - 1) * A ^ 2 + B ^ 2 + β * y ^ 2 / 4 := by
  set r := κ - 1 with hr
  have hr0 : 0 ≤ r := by linarith
  have hβ1 : β ≤ 1 / 8 := by nlinarith
  have hβr : β * r ≤ 1 / 4 := by nlinarith
  have hβr0 : 0 ≤ β * r := by positivity
  set P := A * (1 - β * r) + β * B with hP
  have h1 : (2 * P - β * y) ^ 2 ≤ 160 / 39 * P ^ 2 + 40 * β ^ 2 * y ^ 2 := by
    nlinarith [sq_nonneg (2 * P + 39 * (β * y))]
  have h2 : β ^ 2 * y ^ 2 ≤ β * y ^ 2 / 8 := by
    nlinarith [mul_nonneg hβ.le (sq_nonneg y)]
  have h3 : P ^ 2 ≤ (1 + β) * (A ^ 2 + β * B ^ 2) := by
    have h4 : (A * (1 - β * r)) ^ 2 ≤ A ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg A) (pow_le_one₀ (by linarith) (by linarith))
    have h5 : P ^ 2 = (1 + β) * ((A * (1 - β * r)) ^ 2 + β * B ^ 2) -
        β * (A * (1 - β * r) - B) ^ 2 := by rw [hP]; ring
    have h6 : 0 ≤ β * (A * (1 - β * r) - B) ^ 2 := by positivity
    nlinarith
  have h4 : (1 + β) * (A ^ 2 + β * B ^ 2) ≤ 9 / 8 * (A ^ 2 + B ^ 2 / 8) := by
    have h5 : A ^ 2 + β * B ^ 2 ≤ A ^ 2 + B ^ 2 / 8 := by nlinarith [sq_nonneg B]
    have h6 : 0 ≤ A ^ 2 + β * B ^ 2 := by positivity
    nlinarith
  have h5 : β * (r * A - B) ^ 2 ≤ 2 * r * A ^ 2 + B ^ 2 / 7 := by
    have h6 : (r * A - B) ^ 2 ≤ 8 * r ^ 2 * A ^ 2 + 8 / 7 * B ^ 2 := by
      nlinarith [sq_nonneg (7 * (r * A) + B)]
    have h7 := mul_le_mul_of_nonneg_left h6 hβ.le
    have h8 : β * (8 * r ^ 2 * A ^ 2) ≤ 2 * r * A ^ 2 := by
      have : 8 * (β * r) * (r * A ^ 2) ≤ 2 * (r * A ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h9 : β * (8 / 7 * B ^ 2) ≤ B ^ 2 / 7 := by nlinarith [sq_nonneg B]
    linarith
  have hκr : κ = r + 1 := by rw [hr]; ring
  rw [hκr]
  nlinarith [sq_nonneg A, sq_nonneg B]

/-- **One Round of Betting on a Surprise**: a yes has chance `ρ`, the forecast is `p`, and the value
lies `A` above the forecast, so `ρ - p = κ * A / g`. Another estimate lies `B` above the value and
takes a step `β`. The quantity `V` is what the round brings it, in lower errors and in winnings
against the forecast. On average, in the exponential sense, this pays for `3 / 4 * A ^ 2` and
`4 / 5 * B ^ 2`, up to a noise term `β * g ^ 2 / 4`.

A single tracker is the case `A = -B`. The market of trackers in `TrackerMarket` uses all of it. -/
theorem exp_round_le {g β κ A B p ρ : ℝ} (hβ : 0 < β) (hβg : β * g ≤ 1 / 8) (hg : 1 ≤ g)
    (hκ : 1 ≤ κ ∧ κ ≤ 2 * g) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hp : ρ - p = κ * A / g) (K : ℝ) :
    let V : ℝ → ℝ := fun b => 2 * g * A * (b - p) - A ^ 2 + B ^ 2 - β * (g * (b - p) - (A + B)) ^ 2
    ρ * Real.exp (K - 2 / (5 * g ^ 2) * V 1) + (1 - ρ) * Real.exp (K - 2 / (5 * g ^ 2) * V 0) ≤
      Real.exp (K - 2 / (5 * g ^ 2) * (3 / 4 * A ^ 2 + 4 / 5 * B ^ 2 - β * g ^ 2 / 4)) := by
  intro V
  have hg0 : 0 < g := by linarith
  have hpρ : p = ρ - κ * A / g := by linarith
  set P := A * (1 - β * (κ - 1)) + β * B with hP
  let D := g * (2 * P - β * (g * (1 - 2 * ρ)))
  set m := (2 * κ - 1) * A ^ 2 + B ^ 2 - β * (g ^ 2 * (ρ * (1 - ρ)) + ((κ - 1) * A - B) ^ 2) with hm
  have hV : ∀ b, b ^ 2 = b → V b = m + D * (b - ρ) := fun b hb => by
    simp only [V, D, hm, hP, hpρ]
    field_simp
    linear_combination (-β * g ^ 2) * hb
  have h := yes_no_mgf_add_le hρ.1 hρ.2 (K - 2 / (5 * g ^ 2) * m) (-(2 / (5 * g ^ 2) * D))
  rw [hV 1 (by norm_num), hV 0 (by norm_num)]
  refine le_trans (le_of_eq ?_) (h.trans (Real.exp_le_exp.mpr ?_))
  · congr 3 <;> ring
  · have hq := round_quadratic (A := A) (B := B) (y := g * (1 - 2 * ρ)) hβ hβg hg hκ.1 hκ.2
    have hs : (-(2 / (5 * g ^ 2) * D)) ^ 2 / 8 =
        2 / (5 * g ^ 2) * (1 / 20 * (2 * P - β * (g * (1 - 2 * ρ))) ^ 2) := by
      simp only [D]
      field_simp
      ring
    rw [hs]
    have hc : 0 ≤ 2 / (5 * g ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left hq hc
    rw [hm]
    nlinarith [this]

/-- What the exponential argument controls for question `i`: the errors of all its forecasts, less
an allowance for the moves of its value and for noise. -/
def overrun (q : (t : ℕ) → (Fin t → Bool) → ι) (step gain : ι → ℚ)
    (lo hi : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (T : ℕ) (h : Fin T → Bool) : ℚ :=
  2 / (5 * gain i ^ 2) * (total (one q) i (fun t h₀ _ => lag q step lo hi t h₀) T h -
    total (one q) i (fun t h₀ _ => toll (step i) (gain i) (shift q lo hi t h₀)) T h -
      step i * gain i / 4 * asked (one q) i T h - gain i / (4 * step i) +
        gain i / step i * if asked (one q) i T h = 0 then 1 / 4 else
          distToInterval (lastSeen q lo T h i) (lastSeen q hi T h i) (tracked q step T h i) ^ 2)

/-- One move: `d` is the distance to the new interval, `D` the distance to the old one and `w` the
move. Its price is paid from half of `d ^ 2` and a toll. -/
theorem move_le {a g d D w : ℚ} (ha : 0 < a) (hg : 0 < g) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hw : 0 ≤ w) (hd : d ≤ D + w) :
    g / a * d ^ 2 ≤ g / a * D ^ 2 + (1 / 2 * d ^ 2 + toll a g w) := by
  have h1 : d ^ 2 ≤ D ^ 2 + 2 * d * w := by
    rcases le_total d w with h | h
    · nlinarith [mul_nonneg hd0 (sub_nonneg.mpr h), sq_nonneg D]
    · nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith : d - w ≤ D) 2, sq_nonneg w]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ g / a)
  set r := g * w / a with hr
  have hr0 : 0 ≤ r := by positivity
  have h3 : g / a * (2 * d * w) = 2 * d * r := by
    rw [hr]
    ring
  have h4 : 2 * d * r ≤ 1 / 2 * d ^ 2 + 2 * min r (r ^ 2) := by
    rcases min_choice r (r ^ 2) with h | h <;> rw [h]
    · nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hd1), sq_nonneg d]
    · nlinarith [sq_nonneg (d - 2 * r)]
  rw [toll]
  linarith

/-- Forecasts and values share the unit interval, so no distance exceeds `1`. -/
theorem dist_le_one {lo hi x : ℚ} (hx : 0 ≤ x ∧ x ≤ 1) (hv : lo ≤ 1 ∧ 0 ≤ hi) :
    distToInterval lo hi x ≤ 1 :=
  max_le zero_le_one (max_le (by linarith [hx.1]) (by linarith [hx.2]))

theorem shift_nonneg (q : (t : ℕ) → (Fin t → Bool) → ι) (lo hi : (t : ℕ) → (Fin t → Bool) → ℚ)
    (t : ℕ) (h₀ : Fin t → Bool) : 0 ≤ shift q lo hi t h₀ := by
  rw [shift]
  split_ifs
  · exact le_rfl
  · exact (abs_nonneg _).trans (le_max_left _ _)

/-- **Tracking Errors Have Bounded Exponential Moments** against the question's own moves and count,
however the questions are chosen and whatever makes the values move. -/
theorem exp_overrun_le_one {q : (t : ℕ) → (Fin t → Bool) → ι} {step gain α : ι → ℚ}
    {lo hi : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (ha : ∀ i, 0 < step i ∧ step i ≤ 1 / 8) (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q lo hi α Y) (hv : ∀ t h₀, lo t h₀ ≤ 1 ∧ 0 ≤ hi t h₀) (i : ι) (T : ℕ) :
    ∑ h, (law (fun t h₀ => Y t h₀ (follow q step t h₀)) T h : ℝ) *
      Real.exp (overrun q step gain lo hi i T h) ≤ 1 := by
  have ha' : ∀ i, 0 < step i ∧ step i ≤ 1 / 2 := fun i => ⟨(ha i).1, by linarith [(ha i).2]⟩
  have hF := fun t h₀ => tracked_in_unit q ha' t h₀ (q t h₀)
  have hr : ∀ t h₀, 0 ≤ Y t h₀ (follow q step t h₀) ∧ Y t h₀ (follow q step t h₀) ≤ 1 :=
    fun t h₀ => hY t h₀ _ (hF t h₀).1 (hF t h₀).2
  obtain ⟨ha0, ha1⟩ := ha i
  have hgi := hg i
  have hg0 : 0 < gain i := by linarith
  induction T with
  | zero =>
    rw [Fintype.sum_unique]
    have h0 : ∀ h : Fin 0 → Bool, overrun q step gain lo hi i 0 h = 0 := fun h => by
      simp only [overrun, asked, total, adaptQueryMartSum, Finset.univ_eq_empty, Finset.sum_empty,
        ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero, zero_sub]
      field_simp
      ring
    simp [h0, law]
  | succ T ih =>
    rw [sum_law_succ_real]
    refine (Finset.sum_le_sum fun h₀ _ => mul_le_mul_of_nonneg_left ?_
      (Rat.cast_nonneg.mpr (law_nonneg hr T h₀))).trans ih
    by_cases hq : i = q T h₀
    · set p := tracked q step T h₀ i with hp
      have hpu := tracked_in_unit q ha' T h₀ i
      have hfol : follow q step T h₀ = p := by rw [follow, ← hq]
      obtain ⟨u, hu, hYu⟩ := hanch T h₀ p hpu.1 hpu.2
      rw [← hq] at hYu
      set ρ := Y T h₀ (follow q step T h₀) with hρdef
      have hρ : ρ = (1 - α i) * u + α i * p := by rw [hρdef, hfol, hYu]
      set δ := 1 - α i with hδ
      have hδ0 : 0 < δ := (by positivity : 0 < 1 / gain i).trans_le (hα i).1
      have hδ1 : 1 ≤ gain i * δ := by
        have := mul_le_mul_of_nonneg_left (hα i).1 hg0.le
        rwa [mul_one_div_cancel hg0.ne'] at this
      have hδ2 : δ ≤ 2 := (hα i).2
      have haα : step i * δ ≤ 1 := by nlinarith
      obtain ⟨e, he, hmove⟩ := answer_moves (p := p) hu hδ0.le ha0.le haα
      rw [← hρ] at hmove
      set d := distToInterval (lo T h₀) (hi T h₀) p with hd
      set w := shift q lo hi T h₀ with hw
      have hd0 : 0 ≤ d := distToInterval_nonneg _ _ _
      have hd1 : d ≤ 1 := dist_le_one hpu (hv T h₀)
      -- The error `B` as a signed number.
      obtain ⟨B, hB, heB⟩ : ∃ B, B ^ 2 = d ^ 2 ∧ e = (1 - step i * δ) * B := by
        rcases (abs_eq (mul_nonneg (by linarith) hd0)).mp he with h | h
        · exact ⟨d, rfl, h⟩
        · exact ⟨-d, by ring, by rw [h]; ring⟩
      set n : ℕ := asked (one q) i T h₀ with hndef
      set P := total (one q) i (fun t h₀ _ => lag q step lo hi t h₀) T h₀ with hP
      set W := total (one q) i (fun t h₀ _ => toll (step i) (gain i) (shift q lo hi t h₀)) T h₀
        with hW
      -- The squared distance before this round, or its allowance before the first asking.
      set X : ℚ := if n = 0 then 1 / 4 else
        distToInterval (lastSeen q lo T h₀ i) (lastSeen q hi T h₀ i) p ^ 2 with hX
      have hpay : gain i / step i * d ^ 2 ≤
          gain i / step i * X + (1 / 2 * d ^ 2 + toll (step i) (gain i) w) := by
        by_cases h0 : n = 0
        · have hw0 : w = 0 := by rw [hw, shift, ← hq, ← hndef, ite_eq_left h0]
          have hp0 : p = 1 / 2 := tracked_of_not_asked q step h0
          have hhalf : d ≤ 1 / 2 := by
            rw [hd, hp0]
            exact max_le (by norm_num)
              (max_le (by linarith [(hv T h₀).1]) (by linarith [(hv T h₀).2]))
          rw [hX, ite_eq_left h0, hw0]
          have h2 := pow_le_pow_left₀ hd0 hhalf 2
          have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ gain i / step i)
          have h4 : toll (step i) (gain i) 0 = 0 := by simp [toll]
          rw [h4]
          norm_num at h3 ⊢
          nlinarith [sq_nonneg d]
        · have hw' : w = max |lo T h₀ - lastSeen q lo T h₀ i| |hi T h₀ - lastSeen q hi T h₀ i| := by
            rw [hw, shift, ← hq, ← hndef, ite_eq_right h0]
          rw [hX, ite_eq_right h0]
          exact move_le ha0 hg0 hd0 hd1 (shift_nonneg _ _ _ _ _)
            (hw' ▸ dist_shift _ _ _ _ _)
      have hmem : i ∈ one q T h₀ := Finset.mem_singleton.mpr hq
      -- The part of the exponent that the answer does not change.
      set K : ℚ := 2 / (5 * gain i ^ 2) * (P + d ^ 2 - (W + toll (step i) (gain i) w) -
        step i * gain i / 4 * (n + 1) - gain i / (4 * step i) + gain i / step i * B ^ 2) with hK
      set β : ℚ := step i / gain i with hβ
      have hβ0 : 0 < β := by positivity
      have hβg : β * gain i = step i := div_mul_cancel₀ _ hg0.ne'
      set V : ℚ → ℚ := fun b => 2 * gain i * (-B) * (b - (ρ + δ * B)) - (-B) ^ 2 + B ^ 2 -
        β * (gain i * (b - (ρ + δ * B)) - (-B + B)) ^ 2 with hV
      have hbound : ∀ b, overrun q step gain lo hi i (T + 1) (Fin.snoc h₀ b) ≤
          K - 2 / (5 * gain i ^ 2) * V (boolToRat b) := fun b => by
        have h1 : distToInterval (lo T h₀) (hi T h₀) (p + step i * (boolToRat b - p)) ^ 2 ≤
            (B + step i * (boolToRat b - (ρ + δ * B))) ^ 2 := by
          rw [show B + step i * (boolToRat b - (ρ + δ * B)) = e + step i * (boolToRat b - ρ) by
            rw [heB]; ring, ← sq_abs (e + _)]
          exact pow_le_pow_left₀ (distToInterval_nonneg _ _ _) (hmove _) 2
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ gain i / step i)
        have h3 : gain i / step i * (B + step i * (boolToRat b - (ρ + δ * B))) ^ 2 =
            gain i / step i * B ^ 2 - V (boolToRat b) := by
          simp only [hV, hβ]
          field_simp
          ring
        rw [overrun, asked_snoc, total_snoc, total_snoc, lastSeen_snoc, lastSeen_snoc,
          tracked_snoc, ite_eq_left hq, ite_eq_left hq, ite_eq_left hq, ite_eq_left hmem,
          ite_eq_left hmem, ite_eq_left hmem, ite_eq_right (Nat.succ_ne_zero _), ← hp, ← hP, ← hW,
          ← hndef, ← hw, lag, hfol, ← hd, hK, ← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        push_cast
        linarith
      have hstep := exp_round_le (g := gain i) (β := β) (κ := gain i * δ) (A := -B) (B := B)
        (p := ρ + δ * B) (ρ := ρ) (by exact_mod_cast hβ0) (by
          have := (Rat.cast_le (K := ℝ)).mpr (hβg.le.trans ha1)
          push_cast at this
          linarith)
        (by exact_mod_cast hgi) ⟨by exact_mod_cast hδ1, by
          have : gain i * δ ≤ 2 * gain i := by nlinarith
          exact_mod_cast this⟩ ⟨by exact_mod_cast (hr T h₀).1, by exact_mod_cast (hr T h₀).2⟩ (by
          have : (gain i : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
          field_simp
          ring) K
      have hfinal : K - 2 / (5 * gain i ^ 2) *
          (3 / 4 * (-B) ^ 2 + 4 / 5 * B ^ 2 - β * gain i ^ 2 / 4) ≤
            overrun q step gain lo hi i T h₀ := by
        rw [overrun, ← hp, ← hndef, ← hX, ← hP, ← hW, hK, ← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : β * gain i ^ 2 = step i * gain i := by rw [pow_two, ← mul_assoc, hβg]
        rw [h1, neg_sq, hB]
        have h2 := sq_nonneg d
        linarith
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (Rat.cast_nonneg.mpr (hr T h₀).1)) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (by exact_mod_cast sub_nonneg.mpr (hr T h₀).2))) (hstep.trans (Real.exp_le_exp.mpr ?_))
      · have := (Rat.cast_le (K := ℝ)).mpr (hbound true)
        simp only [boolToRat, ↓reduceIte, hV] at this
        push_cast at this ⊢
        exact this
      · have := (Rat.cast_le (K := ℝ)).mpr (hbound false)
        simp only [boolToRat, Bool.false_eq_true, ↓reduceIte, hV] at this
        push_cast at this ⊢
        exact this
      · have := (Rat.cast_le (K := ℝ)).mpr hfinal
        push_cast at this ⊢
        exact this
    · have hne : i ∉ one q T h₀ := fun h => hq (Finset.mem_singleton.mp h)
      have hsame : ∀ b, overrun q step gain lo hi i (T + 1) (Fin.snoc h₀ b) =
          overrun q step gain lo hi i T h₀ := fun b => by
        rw [overrun, asked_snoc, total_snoc, total_snoc, lastSeen_snoc, lastSeen_snoc,
          tracked_snoc, ite_eq_right hq, ite_eq_right hq, ite_eq_right hq, ite_eq_right hne,
          ite_eq_right hne, ite_eq_right hne, add_zero, add_zero, add_zero, add_zero, overrun]
      rw [hsame, hsame]
      linarith

variable [Fintype ι]

/-- Answers for which every question's tracking errors are controlled, with `ℓ i` bits of confidence
for question `i`. -/
def kept (q : (t : ℕ) → (Fin t → Bool) → ι) (step gain : ι → ℚ)
    (lo hi : (t : ℕ) → (Fin t → Bool) → ℚ) (ℓ : ι → ℕ) (T : ℕ) : Finset (Fin T → Bool) :=
  Finset.univ.filter fun h => ∀ i, overrun q step gain lo hi i T h ≤ 7 / 10 * ℓ i

/-- **Following Values That Move**: one question is asked per round, possibly chosen from the
answers so far, and its value interval may have moved since it was last asked, for any reason,
including the asking itself. Forecast each question by a fixed-step average with step `a = step i`,
and let `g = gain i`. With probability at least `1 - ∑ i, (1 / 2) ^ ℓ i`, for every question `i`,
asked `n` times, the squared distances of its forecasts to the interval current at the time add up
to at most the sum of
1. `a * g * n / 4` for noise, which small steps reduce,
2. a `toll` for each move, which large steps reduce,
3. `g / (4 * a)` for starting out, and `7 / 4 * g ^ 2 * ℓ i` for confidence. -/
theorem tracking_error_le {q : (t : ℕ) → (Fin t → Bool) → ι} {step gain α : ι → ℚ}
    {lo hi : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (ha : ∀ i, 0 < step i ∧ step i ≤ 1 / 8) (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q lo hi α Y) (hv : ∀ t h₀, lo t h₀ ≤ 1 ∧ 0 ≤ hi t h₀) (ℓ : ι → ℕ)
    (T : ℕ) :
    let F := follow q step
    let good := kept q step gain lo hi ℓ T
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ good, law (fun t h₀ => Y t h₀ (F t h₀)) T h ∧
    ∀ h ∈ good, ∀ i,
      ∑ t ∈ rounds (one q) i T h,
          distToInterval (lo t (before h t)) (hi t (before h t)) (F t (before h t)) ^ 2 ≤
        step i * gain i * asked (one q) i T h / 4 +
          ∑ t ∈ rounds (one q) i T h, toll (step i) (gain i) (shift q lo hi t (before h t)) +
            gain i / (4 * step i) + 7 / 4 * gain i ^ 2 * ℓ i := by
  intro F good
  have hF := fun t h₀ => tracked_in_unit q
    (fun i => ⟨(ha i).1, by linarith [(ha i).2]⟩ : ∀ i, 0 < step i ∧ step i ≤ 1 / 2) t h₀ (q t h₀)
  have hgood : good = Finset.univ.filter fun h => ∀ i,
      (overrun q step gain lo hi i T h : ℝ) ≤ 7 / 10 * ℓ i :=
    Finset.filter_congr fun h _ => forall_congr' fun i => by
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      rfl
  refine ⟨hgood ▸ all_le_of_exp_le_log_two (fun t h₀ => hY t h₀ _ (hF t h₀).1 (hF t h₀).2)
    (fun i => exp_overrun_le_one ha hg hα hY hanch hv i T) ℓ, fun h hh i => ?_⟩
  obtain ⟨ha0, ha1⟩ := ha i
  have hg0 : 0 < gain i := by linarith [hg i]
  have h1 := (Finset.mem_filter.mp hh).2 i
  rw [overrun, total_eq_sum_rounds, total_eq_sum_rounds, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at h1
  have h2 : 0 ≤ gain i / step i * if asked (one q) i T h = 0 then 1 / 4 else
      distToInterval (lastSeen q lo T h i) (lastSeen q hi T h i) (tracked q step T h i) ^ 2 := by
    refine mul_nonneg (by positivity) ?_
    split_ifs <;> positivity
  change ∑ t ∈ rounds (one q) i T h, lag q step lo hi t (before h t) ≤ _
  linarith

/-- **A Speed Limit for Changing Values**: to follow every question to within a root mean square
error of about `ε`, take steps of `2 * ε ^ 2 / gain i`. This works as long as the value of question
`i` moves at most `ε ^ 3 / gain i ^ 2` between consecutive askings. Then the squared errors of its
forecasts add up to at most `ε ^ 2 * n`, plus a constant for starting out and for confidence.

`QuestionBudget.drifting_parts_limit` shows that no method allows more than `8 * ε ^ 3`. -/
theorem speed_limit {q : (t : ℕ) → (Fin t → Bool) → ι} {gain α : ι → ℚ}
    {lo hi : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ} {ε : ℚ}
    (hε : 0 < ε ∧ ε ≤ 1 / 4) (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q lo hi α Y) (hv : ∀ t h₀, lo t h₀ ≤ 1 ∧ 0 ≤ hi t h₀)
    (hslow : ∀ t h₀, shift q lo hi t h₀ ≤ ε ^ 3 / gain (q t h₀) ^ 2) (ℓ : ι → ℕ) (T : ℕ) :
    let step : ι → ℚ := fun i => 2 * ε ^ 2 / gain i
    let F := follow q step
    let good := kept q step gain lo hi ℓ T
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ good, law (fun t h₀ => Y t h₀ (F t h₀)) T h ∧
    ∀ h ∈ good, ∀ i,
      ∑ t ∈ rounds (one q) i T h,
          distToInterval (lo t (before h t)) (hi t (before h t)) (F t (before h t)) ^ 2 ≤
        ε ^ 2 * asked (one q) i T h + gain i ^ 2 / (8 * ε ^ 2) + 7 / 4 * gain i ^ 2 * ℓ i := by
  intro step F good
  have hε0 := hε.1
  have hstep : ∀ i, 0 < step i ∧ step i ≤ 1 / 8 := fun i => by
    have hgi := hg i
    refine ⟨by positivity, ?_⟩
    simp only [step]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [hε.2]
  obtain ⟨hprob, hgood⟩ := tracking_error_le hstep hg hα hY hanch hv ℓ T
  refine ⟨hprob, fun h hh i => (hgood h hh i).trans ?_⟩
  have hgi : 0 < gain i := by linarith [hg i]
  have hstepi := (hstep i).1
  set n : ℚ := (asked (one q) i T h : ℚ) with hn
  have h1 : ∑ t ∈ rounds (one q) i T h, toll (step i) (gain i) (shift q lo hi t (before h t)) ≤
      ε ^ 2 * n / 2 := by
    calc _ ≤ ∑ _t ∈ rounds (one q) i T h, ε ^ 2 / 2 := Finset.sum_le_sum fun t ht => by
          have hqt : i = q t (before h t) := Finset.mem_singleton.mp (Finset.mem_filter.mp ht).2
          have h2 := hslow t (before h t)
          rw [← hqt] at h2
          have h3 : gain i * shift q lo hi t (before h t) / step i ≤ ε / 2 := by
            rw [div_le_iff₀ hstepi]
            calc _ ≤ gain i * (ε ^ 3 / gain i ^ 2) := mul_le_mul_of_nonneg_left h2 hgi.le
              _ = ε / 2 * step i := by
                  simp only [step]
                  field_simp
          have h4 : 0 ≤ gain i * shift q lo hi t (before h t) / step i :=
            div_nonneg (mul_nonneg hgi.le (shift_nonneg _ _ _ _ _)) hstepi.le
          have h5 := (min_le_right (gain i * shift q lo hi t (before h t) / step i) _).trans
            (pow_le_pow_left₀ h4 h3 2)
          rw [toll]
          linarith
      _ = _ := by rw [Finset.sum_const, card_rounds, nsmul_eq_mul, ← hn]; ring
  have h4 : step i * gain i * n / 4 = ε ^ 2 * n / 2 := by
    simp only [step]
    field_simp
    ring
  have h5 : gain i / (4 * step i) = gain i ^ 2 / (8 * ε ^ 2) := by
    simp only [step]
    field_simp
    ring
  linarith

end Track

section Schedule

variable {ι : Type*} [DecidableEq ι]

/-- Values of all questions, each moving at most `v` per round, whether asked or not. They may
depend on the answers. -/
def Slow (val : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (v : ℚ) : Prop :=
  ∀ i t h₀ b, |val i (t + 1) (Fin.snoc h₀ b) - val i t h₀| ≤ v

/-- Rounds since question `i` was last asked, or since the start, when round `t` asks `s t`. -/
def wait (s : ℕ → ι) (i : ι) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if s t = i then 1 else wait s i t + 1

/-- Moving by at most `w` raises a root mean square by at most `w`. -/
private theorem mean_sq_add_le {T : ℕ} {P D D' : (Fin T → Bool) → ℚ} (hP : ∀ h, 0 ≤ P h)
    (hP1 : ∑ h, P h = 1) {c w : ℚ} (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hD' : ∀ h, 0 ≤ D' h ∧ D' h ≤ D h + w) (h : ∑ h, P h * D h ^ 2 ≤ c ^ 2) :
    ∑ h, P h * D' h ^ 2 ≤ (c + w) ^ 2 := by
  set μ := ∑ h, P h * D h with hμ
  have hvar : ∑ h, P h * (D h - μ) ^ 2 = ∑ h, P h * D h ^ 2 - μ ^ 2 := by
    calc _ = ∑ h, (P h * D h ^ 2 - 2 * μ * (P h * D h) + μ ^ 2 * P h) :=
          Finset.sum_congr rfl fun h _ => by ring
      _ = ∑ h, P h * D h ^ 2 - 2 * μ * μ + μ ^ 2 * 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hP1]
      _ = _ := by ring
  have h0 : 0 ≤ ∑ h, P h * (D h - μ) ^ 2 :=
    Finset.sum_nonneg fun h _ => mul_nonneg (hP h) (sq_nonneg _)
  have hμc : μ ≤ c := le_of_sq_le_sq (by linarith) hc
  calc _ ≤ ∑ h, P h * (D h + w) ^ 2 := Finset.sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hD' h).1 (hD' h).2 2) (hP h)
    _ = ∑ h, P h * D h ^ 2 + 2 * w * μ + w ^ 2 := by
        rw [hμ, Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_one (w ^ 2), ← hP1, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun h _ => by ring
    _ ≤ (c + w) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hμc hw]

/-- **The Error at Any Given Moment**: the questions follow a schedule fixed in advance, and every
value interval moves at most `v` per round, whether its question is asked or not. Then at every
round `T` the root mean square distance of the estimate of question `i` to its current value is at
most `y + v * w + (1 - a / g) ^ n / 2`, where `w` is the number of rounds since `i` was last asked
and `n` how often it was asked. The last term forgets the start.

The conditions say that `ε` is an error that one asking reduces to `y` and that the moves between
two askings raise back to at most `ε`. -/
theorem error_at_any_moment {s : ℕ → ι} {step gain α : ι → ℚ}
    {lo hi : ι → (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    {v ε y : ℚ} {i : ι} (ha : ∀ i, 0 < step i ∧ step i ≤ 1 / 2) (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow (fun t _ => s t) (fun t => lo (s t) t) (fun t => hi (s t) t) α Y)
    (hunit : ∀ i t h₀, lo i t h₀ ≤ 1 ∧ 0 ≤ hi i t h₀) (hv : 0 ≤ v) (hlo : Slow lo v)
    (hhi : Slow hi v) (hy : 0 ≤ y)
    (hask : ((1 - step i / gain i) * ε) ^ 2 + step i ^ 2 / 4 ≤ y ^ 2)
    (hwait : ∀ t, s t = i → y + v * wait s i t ≤ ε) (T : ℕ) :
    let q : (t : ℕ) → (Fin t → Bool) → ι := fun t _ => s t
    ∑ h, law (fun t h₀ => Y t h₀ (follow q step t h₀)) T h *
        distToInterval (lo i T h) (hi i T h) (tracked q step T h i) ^ 2 ≤
      (y + v * wait s i T + (1 - step i / gain i) ^ (T.count fun t => s t = i) / 2) ^ 2 := by
  intro q
  have hF := fun t h₀ => tracked_in_unit q ha t h₀
  have hr : ∀ t h₀, 0 ≤ Y t h₀ (follow q step t h₀) ∧ Y t h₀ (follow q step t h₀) ≤ 1 :=
    fun t h₀ => hY t h₀ _ (hF t h₀ _).1 (hF t h₀ _).2
  obtain ⟨ha0, ha1⟩ := ha i
  have hgi := hg i
  have hg0 : 0 < gain i := by linarith
  set β := step i / gain i with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 2 := by
    rw [hβ, div_le_iff₀ hg0]
    nlinarith
  induction T with
  | zero =>
    rw [Fintype.sum_unique]
    have h1 : ∀ h : Fin 0 → Bool,
        distToInterval (lo i 0 h) (hi i 0 h) (tracked q step 0 h i) ≤ 1 / 2 := fun h => by
      simp only [tracked]
      exact max_le (by norm_num)
        (max_le (by linarith [(hunit i 0 h).1]) (by linarith [(hunit i 0 h).2]))
    have h2 := pow_le_pow_left₀ (distToInterval_nonneg _ _ _) (h1 default) 2
    simp only [law, one_mul, wait, Nat.cast_zero, mul_zero, add_zero, Nat.count_zero, pow_zero]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (by linarith : 1 / 2 ≤ y + 1 / 2) 2)
    convert h2
  | succ T ih =>
    set n := T.count fun t => s t = i with hn
    have hdec : 0 ≤ (1 - β) ^ n := pow_nonneg (by linarith) n
    -- First the answer moves the estimate, then the value moves.
    let D : (Fin (T + 1) → Bool) → ℚ := fun h =>
      distToInterval (lo i T (Fin.init h)) (hi i T (Fin.init h)) (tracked q step (T + 1) h i)
    have hmove : ∀ h, 0 ≤ distToInterval (lo i (T + 1) h) (hi i (T + 1) h)
        (tracked q step (T + 1) h i) ∧ distToInterval (lo i (T + 1) h) (hi i (T + 1) h)
          (tracked q step (T + 1) h i) ≤ D h + v := fun h => by
      obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
        ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
      refine ⟨distToInterval_nonneg _ _ _, ?_⟩
      simp only [D, Fin.init_snoc]
      exact (dist_shift _ _ _ _ _).trans
        (add_le_add_right (max_le (hlo i T h₀ b) (hhi i T h₀ b)) _)
    have hall : ∀ {c : ℚ}, 0 ≤ c → ∑ h, law (fun t h₀ => Y t h₀ (follow q step t h₀)) (T + 1) h *
        D h ^ 2 ≤ c ^ 2 → ∑ h, law (fun t h₀ => Y t h₀ (follow q step t h₀)) (T + 1) h *
          distToInterval (lo i (T + 1) h) (hi i (T + 1) h) (tracked q step (T + 1) h i) ^ 2 ≤
            (c + v) ^ 2 := fun hc h =>
      mean_sq_add_le (law_nonneg hr _) (law_sum_one _ _) hc hv hmove h
    by_cases hq : s T = i
    · have hc : 0 ≤ y + (1 - β) ^ (n + 1) / 2 := by
        have : 0 ≤ (1 - β) ^ (n + 1) := pow_nonneg (by linarith) _
        linarith
      have hw : wait s i (T + 1) = 1 := by simp [wait, hq]
      have hcount : (T + 1).count (fun t => s t = i) = n + 1 := by simp [Nat.count_succ, hq, hn]
      rw [hw, hcount, show y + v * ((1 : ℕ) : ℚ) + (1 - β) ^ (n + 1) / 2 =
        y + (1 - β) ^ (n + 1) / 2 + v by push_cast; ring]
      refine hall hc ?_
      rw [sum_law_succ]
      set c := y + v * wait s i T + (1 - β) ^ n / 2 with hcdef
      have hround : ∀ h₀, Y T h₀ (follow q step T h₀) * D (Fin.snoc h₀ true) ^ 2 +
          (1 - Y T h₀ (follow q step T h₀)) * D (Fin.snoc h₀ false) ^ 2 ≤
            (1 - β) ^ 2 * distToInterval (lo i T h₀) (hi i T h₀) (tracked q step T h₀ i) ^ 2 +
              step i ^ 2 / 4 := fun h₀ => by
        set p := tracked q step T h₀ i with hp
        have hfol : follow q step T h₀ = p := by rw [follow, show q T h₀ = i from hq]
        obtain ⟨u, hu, hYu⟩ := hanch T h₀ p (hF T h₀ i).1 (hF T h₀ i).2
        simp only [hq] at hu hYu
        have hα0 : 0 ≤ 1 - α i := (by positivity : 0 ≤ 1 / gain i).trans (hα i).1
        have haα : step i * (1 - α i) ≤ 1 := by nlinarith [(hα i).2]
        have hstep := answer_step hu (hYu ▸ hY T h₀ p (hF T h₀ i).1 (hF T h₀ i).2) hα0 ha0.le haα
        rw [← hYu] at hstep
        have hD : ∀ b, D (Fin.snoc h₀ b) =
            distToInterval (lo i T h₀) (hi i T h₀) (p + step i * (boolToRat b - p)) := fun b => by
          simp only [D, Fin.init_snoc]
          rw [tracked_snoc, ite_eq_left (show i = q T h₀ from hq.symm), ← hp]
        rw [hD, hD, hfol]
        simp only [boolToRat, ↓reduceIte, Bool.false_eq_true]
        refine hstep.trans (add_le_add_left ?_ _)
        have h1 := mul_le_mul_of_nonneg_left (hα i).1 ha0.le
        rw [mul_one_div] at h1
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2)
          (sq_nonneg _)
      calc _ ≤ ∑ h₀, law (fun t h₀ => Y t h₀ (follow q step t h₀)) T h₀ * ((1 - β) ^ 2 *
            distToInterval (lo i T h₀) (hi i T h₀) (tracked q step T h₀ i) ^ 2 +
              step i ^ 2 / 4) := Finset.sum_le_sum fun h₀ _ =>
            mul_le_mul_of_nonneg_left (hround h₀) (law_nonneg hr T h₀)
        _ = (1 - β) ^ 2 * ∑ h₀, law (fun t h₀ => Y t h₀ (follow q step t h₀)) T h₀ *
              distToInterval (lo i T h₀) (hi i T h₀) (tracked q step T h₀ i) ^ 2 +
                step i ^ 2 / 4 := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, law_sum_one, one_mul]
            rw [Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun h₀ _ => by ring
        _ ≤ (1 - β) ^ 2 * (ε + (1 - β) ^ n / 2) ^ 2 + step i ^ 2 / 4 := by
            have hc0 : 0 ≤ c := by
              rw [hcdef]
              positivity
            have hcε : c ≤ ε + (1 - β) ^ n / 2 := by linarith [hwait T hq]
            exact add_le_add_left (mul_le_mul_of_nonneg_left
              (ih.trans (pow_le_pow_left₀ hc0 hcε 2)) (sq_nonneg _)) _
        _ ≤ (y + (1 - β) ^ (n + 1) / 2) ^ 2 := by
            have h1 : (1 - β) * ε ≤ y := by
              refine le_of_sq_le_sq ?_ hy
              linarith [sq_nonneg (step i)]
            have h2 := mul_le_mul_of_nonneg_right h1
              (mul_nonneg (by linarith : 0 ≤ 1 - β) hdec)
            rw [show (1 - β) ^ (n + 1) = (1 - β) * (1 - β) ^ n by rw [pow_succ, mul_comm]]
            linarith
    · have hw : wait s i (T + 1) = wait s i T + 1 := by simp [wait, hq]
      have hcount : (T + 1).count (fun t => s t = i) = n := by simp [Nat.count_succ, hq, hn]
      rw [hw, hcount, show y + v * ((wait s i T + 1 : ℕ) : ℚ) + (1 - β) ^ n / 2 =
        y + v * wait s i T + (1 - β) ^ n / 2 + v by push_cast; ring]
      refine hall (by positivity) (le_trans (le_of_eq ?_) ih)
      rw [sum_law_succ]
      refine Finset.sum_congr rfl fun h₀ _ => ?_
      have hD : ∀ b, D (Fin.snoc h₀ b) =
          distToInterval (lo i T h₀) (hi i T h₀) (tracked q step T h₀ i) := fun b => by
        simp only [D, Fin.init_snoc]
        rw [tracked_snoc, ite_eq_right (show ¬ i = q T h₀ from fun h => hq h.symm), add_zero]
      rw [hD, hD]
      ring

end Schedule

section Single


/-- **Following Beats Averaging When a Value Jumps**: a value is `1` for `n` rounds and then `0`
for `n` rounds, so the answers are certain. Over the second half the squared errors of the running
average add up to at least `n / 4`, while those of a tracker with step `a` add up to at most
`1 / a`,
however large `n` is. -/
theorem following_beats_averaging (n : ℕ) {a : ℚ} (ha : 0 < a ∧ a ≤ 1 / 2) :
    law (fun t _ => if t < n then 1 else 0) (n + n) (turn n (n + n)) = 1 ∧
    (n : ℚ) / 4 ≤ ∑ k ∈ Finset.range n,
      (estimate (fun _ _ => ()) (fun _ => 1) (n + k) (turn n (n + k)) () - 0) ^ 2 ∧
    ∑ k ∈ Finset.range n,
      (follow (fun _ _ => ()) (fun _ => a) (n + k) (turn n (n + k)) - 0) ^ 2 ≤ 1 / a := by
  obtain ⟨ha0, ha1⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ T, law (fun t _ => if t < n then 1 else 0) T (turn n T) = 1 := fun T => by
      induction T with
      | zero => rfl
      | succ T ih =>
        have hinit : Fin.init (turn n (T + 1)) = turn n T := rfl
        rw [law, hinit, ih, one_mul]
        by_cases h : T < n <;> simp [turn, h]
    exact this _
  · calc (n : ℚ) / 4 = ∑ _k ∈ Finset.range n, (1 / 2 : ℚ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum fun k hk => by
          rw [sub_zero]
          exact pow_le_pow_left₀ (by norm_num)
            (running_average_lags n k (Finset.mem_range.mp hk).le) 2
  · have hunit := fun t => tracked_in_unit (fun _ _ => ()) (step := fun _ : Unit => a)
      (fun _ => ⟨ha0, ha1⟩) t (turn n t) ()
    have hdecay : ∀ k, follow (fun _ _ => ()) (fun _ => a) (n + k) (turn n (n + k)) ≤
        (1 - a) ^ k := fun k => by
      induction k with
      | zero =>
        rw [pow_zero]
        exact (hunit n).2
      | succ k ih =>
        have hinit : Fin.init (turn n (n + k + 1)) = turn n (n + k) := rfl
        have hno : ¬ n + k < n := by omega
        change tracked _ _ (n + k + 1) (turn n (n + k + 1)) () ≤ _
        simp only [tracked, hinit, ↓reduceIte, turn, Fin.val_last, hno, decide_false, boolToRat,
          Bool.false_eq_true]
        have h1 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - a)
        simp only [follow] at h1
        rw [pow_succ]
        linarith
    have hgeom : a * ∑ k ∈ Finset.range n, (1 - a) ^ k ≤ 1 := by
      have := geom_sum_mul (1 - a) n
      have h0 : 0 ≤ (1 - a) ^ n := pow_nonneg (by linarith) n
      nlinarith
    calc _ ≤ ∑ k ∈ Finset.range n, (1 - a) ^ k := Finset.sum_le_sum fun k _ => by
          rw [sub_zero]
          have h0 : 0 ≤ follow (fun _ _ => ()) (fun _ => a) (n + k) (turn n (n + k)) :=
            (hunit (n + k)).1
          have h1 : (1 - a) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have h2 := hdecay k
          nlinarith
      _ ≤ 1 / a := by
          rw [le_div_iff₀ ha0]
          linarith

end Single

end Rati.Values.DriftingValues
