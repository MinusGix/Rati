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
  `ε ^ 3 / (8 * gain ^ 2)` between consecutive askings.
* **`expected_lag_le`**: for one question asked every round, the expected squared error at any given
  moment, not only on average over the run.
* **`following_beats_averaging`**: when a value jumps, the errors of a running average grow with the
  length of the run, and those of a tracker do not.
* **`no_method_follows_faster`**: if a value drifts by `v` per answer, every method has errors of
  order `v ^ (1 / 3)`. So a speed of order `ε ^ 3` is the most that following to within `ε` allows.

## What is not covered

The step has to be chosen with the speed of change in mind. With several adaptively chosen questions
the bounds concern the sum of a question's squared errors, not its error at one chosen moment. The
constants are not tight.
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

/-- What a move of size `w` costs with step `a` and gain `g`. Steady small moves cost
`4 * g ^ 2 * w ^ 2 / a ^ 2` each, and a sudden large one at most `6 * g * w / a`. -/
def toll (a g w : ℚ) : ℚ := min (6 * g * w / a) (4 * g ^ 2 * w ^ 2 / a ^ 2)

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

/-- What the exponential argument controls for question `i`: the errors of all its forecasts, less
an allowance for the moves of its value and for noise. -/
def overrun (q : (t : ℕ) → (Fin t → Bool) → ι) (step gain : ι → ℚ)
    (lo hi : (t : ℕ) → (Fin t → Bool) → ℚ) (i : ι) (T : ℕ) (h : Fin T → Bool) : ℚ :=
  (if asked (one q) i T h = 0 then 1 / 4 else
    distToInterval (lastSeen q lo T h i) (lastSeen q hi T h i) (tracked q step T h i) ^ 2) /
      (2 * step i * gain i) +
    (total (one q) i (fun t h₀ _ => lag q step lo hi t h₀) T h -
      total (one q) i (fun t h₀ _ => toll (step i) (gain i) (shift q lo hi t h₀)) T h -
        gain i / (2 * step i) - step i * gain i * asked (one q) i T h / 2) / (4 * gain i ^ 2)

private theorem shrink_le {β : ℚ} (h0 : 0 < β) (h1 : β ≤ 1) :
    ((1 + β / 2) * (1 - β) ^ 2 + β / 2) * (1 + β / 2) ≤ 1 := by
  nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h1), mul_nonneg (mul_nonneg h0.le h0.le)
    (sub_nonneg.mpr h1), pow_pos h0 3, pow_pos h0 4]

/-- One round of bookkeeping: `d` is the distance to the new interval, `D` the distance to the old
one and `w` the move. The answer shrinks the error enough to pay for a share of `d ^ 2`, and the
move costs the smaller of two prices. -/
private theorem budget_le {β d D w : ℚ} (h0 : 0 < β) (h1 : β ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hD1 : D ≤ 1) (hw : 0 ≤ w) (hd : d ≤ D + w) :
    ((1 + β / 2) * (1 - β) ^ 2 + β / 2) * d ^ 2 ≤ D ^ 2 + min (3 * w) (2 / β * w ^ 2) := by
  have hf0 : 0 ≤ (1 + β / 2) * (1 - β) ^ 2 + β / 2 := by positivity
  have hf := shrink_le h0 h1
  have h2 : d ^ 2 ≤ (D + w) ^ 2 := pow_le_pow_left₀ hd0 hd 2
  rcases min_choice (3 * w) (2 / β * w ^ 2) with h | h <;> rw [h]
  · have hsq : d ^ 2 ≤ D ^ 2 + 3 * w := by
      rcases le_total w 1 with hw1 | hw1
      · nlinarith [mul_nonneg hw (sub_nonneg.mpr hD1), mul_nonneg hw (sub_nonneg.mpr hw1)]
      · nlinarith [sq_nonneg D]
    have hf1 : (1 + β / 2) * (1 - β) ^ 2 + β / 2 ≤ 1 := by nlinarith
    exact (mul_le_of_le_one_left (sq_nonneg d) hf1).trans hsq
  · have hsq : d ^ 2 ≤ (1 + β / 2) * (D ^ 2 + 2 / β * w ^ 2) := by
      have h3 : (1 + β / 2) * (D ^ 2 + 2 / β * w ^ 2) - (D + w) ^ 2 =
          β / 2 * (D - 2 / β * w) ^ 2 := by
        field_simp
        ring
      have h4 : 0 ≤ β / 2 * (D - 2 / β * w) ^ 2 := by positivity
      linarith
    have hR : 0 ≤ D ^ 2 + 2 / β * w ^ 2 := by positivity
    calc _ ≤ ((1 + β / 2) * (1 - β) ^ 2 + β / 2) * ((1 + β / 2) * (D ^ 2 + 2 / β * w ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq hf0
      _ = ((1 + β / 2) * (1 - β) ^ 2 + β / 2) * (1 + β / 2) * (D ^ 2 + 2 / β * w ^ 2) := by ring
      _ ≤ 1 * (D ^ 2 + 2 / β * w ^ 2) := mul_le_mul_of_nonneg_right hf hR
      _ = _ := one_mul _

/-- Forecasts and values share the unit interval, so no distance exceeds `1`. -/
private theorem dist_le_one {lo hi x : ℚ} (hx : 0 ≤ x ∧ x ≤ 1) (hv : lo ≤ 1 ∧ 0 ≤ hi) :
    distToInterval lo hi x ≤ 1 :=
  max_le zero_le_one (max_le (by linarith [hx.1]) (by linarith [hx.2]))

/-- **Tracking Errors Have Bounded Exponential Moments** against the question's own moves and count,
however the questions are chosen and whatever makes the values move. -/
theorem exp_overrun_le_one {q : (t : ℕ) → (Fin t → Bool) → ι} {step gain α : ι → ℚ}
    {lo hi : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (ha : ∀ i, 0 < step i ∧ step i ≤ 1 / 2) (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q lo hi α Y) (hv : ∀ t h₀, lo t h₀ ≤ 1 ∧ 0 ≤ hi t h₀) (i : ι) (T : ℕ) :
    ∑ h, (law (fun t h₀ => Y t h₀ (follow q step t h₀)) T h : ℝ) *
      Real.exp (overrun q step gain lo hi i T h) ≤ 1 := by
  have hF := fun t h₀ => tracked_in_unit q ha t h₀ (q t h₀)
  have hr : ∀ t h₀, 0 ≤ Y t h₀ (follow q step t h₀) ∧ Y t h₀ (follow q step t h₀) ≤ 1 :=
    fun t h₀ => hY t h₀ _ (hF t h₀).1 (hF t h₀).2
  obtain ⟨ha0, ha1⟩ := ha i
  have hgi := hg i
  induction T with
  | zero =>
    rw [Fintype.sum_unique]
    have h0 : ∀ h : Fin 0 → Bool, overrun q step gain lo hi i 0 h = 0 := fun h => by
      simp only [overrun, asked, total, adaptQueryMartSum, Finset.univ_eq_empty, Finset.sum_empty,
        ↓reduceIte, Nat.cast_zero, mul_zero, zero_div, sub_zero, zero_sub]
      field_simp
      ring
    simp [h0, law]
  | succ T ih =>
    rw [sum_law_succ_real]
    refine (Finset.sum_le_sum fun h₀ _ => mul_le_mul_of_nonneg_left ?_
      (Rat.cast_nonneg.mpr (law_nonneg hr T h₀))).trans ih
    by_cases hq : i = q T h₀
    · set p := tracked q step T h₀ i with hp
      have hpu := tracked_in_unit q ha T h₀ i
      have hfol : follow q step T h₀ = p := by rw [follow, ← hq]
      obtain ⟨u, hu, hYu⟩ := hanch T h₀ p hpu.1 hpu.2
      rw [← hq] at hYu
      set ρ := Y T h₀ (follow q step T h₀) with hρdef
      have hρ : ρ = (1 - α i) * u + α i * p := by rw [hρdef, hfol, hYu]
      have hα0 : 0 ≤ 1 - α i := (by positivity : 0 ≤ 1 / gain i).trans (hα i).1
      have haα : step i * (1 - α i) ≤ 1 := by nlinarith [(hα i).2]
      obtain ⟨e, he, hmove⟩ := answer_moves (p := p) hu hα0 ha0.le haα
      rw [← hρ] at hmove
      set d := distToInterval (lo T h₀) (hi T h₀) p with hd
      set w := shift q lo hi T h₀ with hw
      have hd0 : 0 ≤ d := distToInterval_nonneg _ _ _
      have hd1 : d ≤ 1 := dist_le_one hpu (hv T h₀)
      set β : ℚ := step i / gain i with hβ
      have hβ0 : 0 < β := by positivity
      have hβ1 : β ≤ 1 := by
        rw [hβ, div_le_one (by linarith)]
        linarith
      have hshrink : 1 - step i * (1 - α i) ≤ 1 - β := by
        have := mul_le_mul_of_nonneg_left (hα i).1 ha0.le
        rw [mul_one_div] at this
        linarith
      have he2 : e ^ 2 ≤ (1 - β) ^ 2 * d ^ 2 := by
        rw [← sq_abs, he, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (by linarith) hd0)
          (mul_le_mul_of_nonneg_right hshrink hd0) 2
      set n : ℕ := asked (one q) i T h₀ with hndef
      set P := total (one q) i (fun t h₀ _ => lag q step lo hi t h₀) T h₀ with hP
      set W := total (one q) i (fun t h₀ _ => toll (step i) (gain i) (shift q lo hi t h₀)) T h₀
        with hW
      -- The squared distance before this round, or its allowance before the first asking.
      set X : ℚ := if n = 0 then 1 / 4 else
        distToInterval (lastSeen q lo T h₀ i) (lastSeen q hi T h₀ i) p ^ 2 with hX
      have hpay : ((1 + β / 2) * (1 - β) ^ 2 + β / 2) * d ^ 2 ≤
          X + min (3 * w) (2 / β * w ^ 2) := by
        by_cases h0 : n = 0
        · have hw0 : w = 0 := by rw [hw, shift, ← hq, ← hndef, ite_eq_left h0]
          have hp0 : p = 1 / 2 := tracked_of_not_asked q step h0
          have hhalf : d ≤ 1 / 2 := by
            rw [hd, hp0]
            exact max_le (by norm_num)
              (max_le (by linarith [(hv T h₀).1]) (by linarith [(hv T h₀).2]))
          have hf1 : (1 + β / 2) * (1 - β) ^ 2 + β / 2 ≤ 1 := by
            nlinarith [shrink_le hβ0 hβ1]
          rw [hX, ite_eq_left h0, hw0]
          have h2 := pow_le_pow_left₀ hd0 hhalf 2
          have h3 := mul_le_of_le_one_left (sq_nonneg d) hf1
          norm_num at h2 ⊢
          linarith
        · have hw' : w = max |lo T h₀ - lastSeen q lo T h₀ i| |hi T h₀ - lastSeen q hi T h₀ i| := by
            rw [hw, shift, ← hq, ← hndef, ite_eq_right h0]
          rw [hX, ite_eq_right h0]
          exact budget_le hβ0 hβ1 hd0 hd1
            (dist_le_one hpu (lastSeen_meets_unit hv i T h₀))
            (hw' ▸ (abs_nonneg _).trans (le_max_left _ _)) (hw' ▸ dist_shift _ _ _ _ _)
      set M : ℚ := e / step i with hM
      have hmem : i ∈ one q T h₀ := Finset.mem_singleton.mpr hq
      -- The part of the exponent that the answer does not change.
      set K : ℚ := (P + d ^ 2 - (W + toll (step i) (gain i) w) - gain i / (2 * step i) -
        step i * gain i * (n + 1) / 2) / (4 * gain i ^ 2) with hK
      have h2ag : 0 < 2 * step i * gain i := by positivity
      have hbound : ∀ b, overrun q step gain lo hi i (T + 1) (Fin.snoc h₀ b) ≤
          K + β / 2 * (M + (boolToRat b - ρ)) ^ 2 := fun b => by
        have h1 : distToInterval (lo T h₀) (hi T h₀) (p + step i * (boolToRat b - p)) ^ 2 ≤
            (e + step i * (boolToRat b - ρ)) ^ 2 := by
          rw [← sq_abs (e + _)]
          exact pow_le_pow_left₀ (distToInterval_nonneg _ _ _) (hmove _) 2
        have hscale : (e + step i * (boolToRat b - ρ)) ^ 2 / (2 * step i * gain i) =
            β / 2 * (M + (boolToRat b - ρ)) ^ 2 := by
          rw [hM, hβ]
          field_simp
        have h2 := div_le_div_of_nonneg_right h1 h2ag.le
        rw [hscale] at h2
        rw [overrun, asked_snoc, total_snoc, total_snoc, lastSeen_snoc, lastSeen_snoc,
          tracked_snoc, ite_eq_left hq, ite_eq_left hq, ite_eq_left hq, ite_eq_left hmem,
          ite_eq_left hmem, ite_eq_left hmem, ite_eq_right (Nat.succ_ne_zero _), ← hp, ← hP, ← hW,
          ← hndef, ← hw, lag, hfol, ← hd, hK]
        push_cast
        linarith
      have hstep := exp_answer_step (M := M) (ρ := ρ) (u := β)
        (Rat.cast_nonneg.mpr (hr T h₀).1) (by exact_mod_cast (hr T h₀).2)
        (Rat.cast_nonneg.mpr hβ0.le) (by exact_mod_cast hβ1)
      have hfinal : K + (β / 2 * (1 + β / 2) * M ^ 2 + β / 8) ≤
          overrun q step gain lo hi i T h₀ := by
        have h2 := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ 1 + β / 2)
        have h3 : (1 + β / 2) * e ^ 2 + β / 2 * d ^ 2 - min (3 * w) (2 / β * w ^ 2) ≤ X := by
          linarith
        have h4 := div_le_div_of_nonneg_right h3 h2ag.le
        have htoll : min (3 * w) (2 / β * w ^ 2) / (2 * step i * gain i) =
            toll (step i) (gain i) w / (4 * gain i ^ 2) := by
          rw [toll, ← min_div_div_right h2ag.le, ← min_div_div_right (by positivity), hβ]
          congr 1
          · field_simp
            ring
          · field_simp
        have h5 : (1 + β / 2) * e ^ 2 / (2 * step i * gain i) = β / 2 * (1 + β / 2) * M ^ 2 := by
          rw [hM, hβ]
          field_simp
        have h6 : β / 2 * d ^ 2 / (2 * step i * gain i) = d ^ 2 / (4 * gain i ^ 2) := by
          rw [hβ]
          field_simp
          ring
        have h7 : β / 8 = step i * gain i / 2 / (4 * gain i ^ 2) := by
          rw [hβ]
          field_simp
          ring
        rw [sub_div, add_div, h5, h6, htoll] at h4
        rw [overrun, ← hp, ← hndef, ← hX, ← hP, ← hW, hK, h7]
        have h8 : (P + d ^ 2 - (W + toll (step i) (gain i) w) - gain i / (2 * step i) -
            step i * gain i * (n + 1) / 2) / (4 * gain i ^ 2) +
              step i * gain i / 2 / (4 * gain i ^ 2) =
            (P - W - gain i / (2 * step i) - step i * gain i * n / 2) / (4 * gain i ^ 2) +
              d ^ 2 / (4 * gain i ^ 2) - toll (step i) (gain i) w / (4 * gain i ^ 2) := by ring
        linarith
      calc _ ≤ (ρ : ℝ) * Real.exp (K + β / 2 * (M + (1 - ρ)) ^ 2) +
            (1 - ρ) * Real.exp (K + β / 2 * (M + (0 - ρ)) ^ 2) := by
            refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
              (Rat.cast_nonneg.mpr (hr T h₀).1)) (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr ?_) (by
                  have : (ρ : ℝ) ≤ 1 := by exact_mod_cast (hr T h₀).2
                  linarith))
            · have := hbound true
              simp only [boolToRat, ↓reduceIte] at this
              exact_mod_cast this
            · have := hbound false
              simp only [boolToRat, Bool.false_eq_true, ↓reduceIte] at this
              exact_mod_cast this
        _ = Real.exp K * (ρ * Real.exp (β / 2 * (M + (1 - ρ)) ^ 2) +
              (1 - ρ) * Real.exp (β / 2 * (M + (0 - ρ)) ^ 2)) := by
            rw [Real.exp_add, Real.exp_add]
            ring
        _ ≤ Real.exp K * Real.exp (β / 2 * (1 + β / 2) * M ^ 2 + β / 8) :=
            mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
        _ ≤ _ := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by exact_mod_cast hfinal)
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
  Finset.univ.filter fun h => ∀ i, overrun q step gain lo hi i T h ≤ ℓ i

/-- **Following Values That Move**: one question is asked per round, possibly chosen from the
answers so far, and its value interval may have moved since it was last asked, for any reason,
including the asking itself. Forecast each question by a fixed-step average with step `a = step i`,
and let `g = gain i`. With probability at least `1 - ∑ i, (1 / 2) ^ ℓ i`, for every question `i`,
asked `n` times, the squared distances of its forecasts to the interval current at the time add up
to at most the sum of
1. `a * g * n / 2` for noise, which small steps reduce,
2. a `toll` for each move, which large steps reduce,
3. `g / (2 * a)` for starting out, and `4 * g ^ 2 * ℓ i` for confidence. -/
theorem tracking_error_le {q : (t : ℕ) → (Fin t → Bool) → ι} {step gain α : ι → ℚ}
    {lo hi : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (ha : ∀ i, 0 < step i ∧ step i ≤ 1 / 2) (hg : ∀ i, 1 ≤ gain i)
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
        step i * gain i * asked (one q) i T h / 2 +
          ∑ t ∈ rounds (one q) i T h, toll (step i) (gain i) (shift q lo hi t (before h t)) +
            gain i / (2 * step i) + 4 * gain i ^ 2 * ℓ i := by
  intro F good
  have hF := fun t h₀ => tracked_in_unit q ha t h₀ (q t h₀)
  refine ⟨all_le_of_exp_le_bits (fun t h₀ => hY t h₀ _ (hF t h₀).1 (hF t h₀).2)
    (fun i => exp_overrun_le_one ha hg hα hY hanch hv i T) ℓ, fun h hh i => ?_⟩
  obtain ⟨ha0, ha1⟩ := ha i
  have hgi := hg i
  have h1 := (Finset.mem_filter.mp hh).2 i
  rw [overrun, total_eq_sum_rounds, total_eq_sum_rounds] at h1
  have h2 : 0 ≤ (if asked (one q) i T h = 0 then 1 / 4 else
      distToInterval (lastSeen q lo T h i) (lastSeen q hi T h i) (tracked q step T h i) ^ 2) /
        (2 * step i * gain i) := by
    refine div_nonneg ?_ (by positivity)
    split_ifs <;> positivity
  have h3 := (le_add_of_nonneg_left h2).trans h1
  rw [div_le_iff₀ (by positivity)] at h3
  change ∑ t ∈ rounds (one q) i T h, lag q step lo hi t (before h t) ≤ _
  linarith

/-- **A Speed Limit for Changing Values**: to follow every question to within a root mean square
error of about `ε`, take steps of `ε ^ 2 / (2 * gain i)`. This works as long as the value of
question `i` moves at most `ε ^ 3 / (8 * gain i ^ 2)` between consecutive askings. Then the squared
errors of its forecasts add up to at most `ε ^ 2 * n / 2`, plus a constant for starting out and for
confidence.

`no_method_follows_faster` shows that a speed of order `ε ^ 3` is the most any method allows. -/
theorem speed_limit {q : (t : ℕ) → (Fin t → Bool) → ι} {gain α : ι → ℚ}
    {lo hi : (t : ℕ) → (Fin t → Bool) → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ} {ε : ℚ}
    (hε : 0 < ε ∧ ε ≤ 1) (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow q lo hi α Y) (hv : ∀ t h₀, lo t h₀ ≤ 1 ∧ 0 ≤ hi t h₀)
    (hslow : ∀ t h₀, shift q lo hi t h₀ ≤ ε ^ 3 / (8 * gain (q t h₀) ^ 2)) (ℓ : ι → ℕ) (T : ℕ) :
    let step : ι → ℚ := fun i => ε ^ 2 / (2 * gain i)
    let F := follow q step
    let good := kept q step gain lo hi ℓ T
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ good, law (fun t h₀ => Y t h₀ (F t h₀)) T h ∧
    ∀ h ∈ good, ∀ i,
      ∑ t ∈ rounds (one q) i T h,
          distToInterval (lo t (before h t)) (hi t (before h t)) (F t (before h t)) ^ 2 ≤
        ε ^ 2 * asked (one q) i T h / 2 + gain i ^ 2 / ε ^ 2 + 4 * gain i ^ 2 * ℓ i := by
  intro step F good
  have hε0 := hε.1
  have hstep : ∀ i, 0 < step i ∧ step i ≤ 1 / 2 := fun i => by
    have hgi := hg i
    refine ⟨by positivity, ?_⟩
    simp only [step]
    rw [div_le_div_iff₀ (by linarith) two_pos]
    nlinarith [hε.2]
  obtain ⟨hprob, hgood⟩ := tracking_error_le hstep hg hα hY hanch hv ℓ T
  refine ⟨hprob, fun h hh i => (hgood h hh i).trans ?_⟩
  have hgi : 0 < gain i := by linarith [hg i]
  have hstepi := (hstep i).1
  set n : ℚ := (asked (one q) i T h : ℚ) with hn
  have h1 : ∑ t ∈ rounds (one q) i T h, toll (step i) (gain i) (shift q lo hi t (before h t)) ≤
      ε ^ 2 * n / 4 := by
    calc _ ≤ ∑ _t ∈ rounds (one q) i T h, ε ^ 2 / 4 := Finset.sum_le_sum fun t ht => by
          have hqt : i = q t (before h t) := Finset.mem_singleton.mp (Finset.mem_filter.mp ht).2
          have h2 := hslow t (before h t)
          rw [← hqt] at h2
          have h3 : 0 ≤ shift q lo hi t (before h t) := by
            rw [shift]
            split_ifs
            · exact le_rfl
            · exact (abs_nonneg _).trans (le_max_left _ _)
          refine (min_le_right _ _).trans ?_
          refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ h3 h2 2) (by positivity : 0 ≤ 4 * gain i ^ 2))
              (sq_nonneg (step i))).trans (le_of_eq ?_)
          simp only [step]
          field_simp
          ring
      _ = _ := by rw [Finset.sum_const, card_rounds, nsmul_eq_mul, ← hn]; ring
  have h4 : step i * gain i * n / 2 = ε ^ 2 * n / 4 := by
    simp only [step]
    field_simp
    ring
  have h5 : gain i / (2 * step i) = gain i ^ 2 / ε ^ 2 := by
    simp only [step]
    field_simp
  linarith

end Track

section Single

/-- **The Error at One Moment**: a single question is asked every round, and its value interval
moves at most `v` between rounds. After `T` answers the expected squared distance of the next
forecast to the then current interval is at most
`(1 - a / g) ^ T / 4 + 3 / 2 * (a * g / 4 + g ^ 2 * v ^ 2 / a ^ 2)` with step `a` and gain `g`. The
first part forgets the start. The rest is noise and lag. -/
theorem expected_lag_le {a g α v : ℚ} {lo hi : (t : ℕ) → (Fin t → Bool) → ℚ}
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ} (ha : 0 < a ∧ a ≤ 1 / 2) (hg : 1 ≤ g)
    (hα : 1 / g ≤ 1 - α ∧ 1 - α ≤ 2) (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : AnchoredNow (fun _ _ => ()) lo hi (fun _ => α) Y)
    (hv : ∀ t h₀, lo t h₀ ≤ 1 ∧ 0 ≤ hi t h₀)
    (hmove : ∀ t h₀ b, |lo (t + 1) (Fin.snoc h₀ b) - lo t h₀| ≤ v ∧
      |hi (t + 1) (Fin.snoc h₀ b) - hi t h₀| ≤ v) (T : ℕ) :
    let F := follow (fun _ _ => ()) fun _ => a
    ∑ h, law (fun t h₀ => Y t h₀ (F t h₀)) T h * lag (fun _ _ => ()) (fun _ => a) lo hi T h ≤
      (1 - a / g) ^ T / 4 + 3 / 2 * (a * g / 4 + g ^ 2 * v ^ 2 / a ^ 2) := by
  intro F
  obtain ⟨ha0, ha1⟩ := ha
  have hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1 := fun t h₀ =>
    tracked_in_unit _ (fun _ => ⟨ha0, ha1⟩) t h₀ ()
  have hr : ∀ t h₀, 0 ≤ Y t h₀ (F t h₀) ∧ Y t h₀ (F t h₀) ≤ 1 := fun t h₀ =>
    hY t h₀ _ (hF t h₀).1 (hF t h₀).2
  set β : ℚ := a / g with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 2 := by
    rw [hβ, div_le_iff₀ (by linarith)]
    nlinarith
  set K : ℚ := 3 / 2 * (a * g / 4 + g ^ 2 * v ^ 2 / a ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKβ : (1 + β) * (a ^ 2 / 4 + v ^ 2 / β) ≤ β * K := by
    have h1 : β * K = 3 / 2 * (a ^ 2 / 4 + v ^ 2 / β) := by
      rw [hK, hβ]
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- One round, for each past.
  have hround : ∀ t h₀, Y t h₀ (F t h₀) * lag (fun _ _ => ()) (fun _ => a) lo hi (t + 1)
        (Fin.snoc h₀ true) + (1 - Y t h₀ (F t h₀)) *
          lag (fun _ _ => ()) (fun _ => a) lo hi (t + 1) (Fin.snoc h₀ false) ≤
        (1 - β) * lag (fun _ _ => ()) (fun _ => a) lo hi t h₀ + β * K := fun t h₀ => by
    set p := F t h₀ with hp
    obtain ⟨u, hu, hYu⟩ := hanch t h₀ p (hF t h₀).1 (hF t h₀).2
    set d := distToInterval (lo t h₀) (hi t h₀) p with hd
    have hd0 : 0 ≤ d := distToInterval_nonneg _ _ _
    have hα0 : 0 ≤ 1 - α := (by positivity : 0 ≤ 1 / g).trans hα.1
    have haα : a * (1 - α) ≤ 1 := by nlinarith [hα.2]
    have hstep := answer_step hu (hYu ▸ hY t h₀ p (hF t h₀).1 (hF t h₀).2) hα0 ha0.le haα
    rw [← hYu] at hstep
    have hshrink : ((1 - a * (1 - α)) * d) ^ 2 ≤ (1 - β) ^ 2 * d ^ 2 := by
      have := mul_le_mul_of_nonneg_left hα.1 ha0.le
      rw [mul_one_div] at this
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2)
        (sq_nonneg d)
    -- The interval then moves by at most `v`.
    have hafter : ∀ b : Bool, lag (fun _ _ => ()) (fun _ => a) lo hi (t + 1) (Fin.snoc h₀ b) ≤
        (1 + β) * distToInterval (lo t h₀) (hi t h₀) (p + a * (boolToRat b - p)) ^ 2 +
          (1 + β) * (v ^ 2 / β) := fun b => by
      have hest : F (t + 1) (Fin.snoc h₀ b) = p + a * (boolToRat b - p) := by
        simp only [F, follow, tracked_snoc, ↓reduceIte, hp]
      set x := distToInterval (lo t h₀) (hi t h₀) (p + a * (boolToRat b - p))
      have hx0 : 0 ≤ x := distToInterval_nonneg _ _ _
      have h1 : distToInterval (lo (t + 1) (Fin.snoc h₀ b)) (hi (t + 1) (Fin.snoc h₀ b))
          (F (t + 1) (Fin.snoc h₀ b)) ≤ x + v := by
        rw [hest]
        exact (dist_shift _ _ _ _ _).trans
          (add_le_add_right (max_le (hmove t h₀ b).1 (hmove t h₀ b).2) _)
      have h2 := pow_le_pow_left₀ (distToInterval_nonneg _ _ _) h1 2
      have h3 : (1 + β) * x ^ 2 + (1 + β) * (v ^ 2 / β) - (x + v) ^ 2 = (β * x - v) ^ 2 / β := by
        field_simp
        ring
      have h4 : 0 ≤ (β * x - v) ^ 2 / β := by positivity
      exact h2.trans (by linarith)
    have h1 := mul_le_mul_of_nonneg_left (hafter true) (hr t h₀).1
    have h2 := mul_le_mul_of_nonneg_left (hafter false) (sub_nonneg.mpr (hr t h₀).2)
    simp only [boolToRat, ↓reduceIte, Bool.false_eq_true] at h1 h2
    have h3 := mul_le_mul_of_nonneg_left (hstep.trans (add_le_add_left hshrink _))
      (by linarith : 0 ≤ 1 + β)
    have h4 : (1 + β) * ((1 - β) ^ 2 * d ^ 2) ≤ (1 - β) * d ^ 2 := by
      have : (1 + β) * (1 - β) ^ 2 ≤ 1 - β := by nlinarith [mul_nonneg hβ0.le hβ0.le]
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg d)]
    change _ ≤ (1 - β) * d ^ 2 + β * K
    linarith
  induction T with
  | zero =>
    rw [Fintype.sum_unique]
    have h1 : ∀ h : Fin 0 → Bool, lag (fun _ _ => ()) (fun _ => a) lo hi 0 h ≤ 1 / 4 := fun h => by
      have h2 : distToInterval (lo 0 h) (hi 0 h) (1 / 2) ≤ 1 / 2 :=
        max_le (by norm_num) (max_le (by linarith [(hv 0 h).1]) (by linarith [(hv 0 h).2]))
      have := pow_le_pow_left₀ (distToInterval_nonneg _ _ _) h2 2
      simp only [lag, follow, tracked]
      norm_num at this ⊢
      exact this
    simp only [law, one_mul, pow_zero]
    have h2 : (1 : ℚ) / 4 ≤ 1 / 4 + K := by linarith
    exact (h1 _).trans h2
  | succ T ih =>
    rw [sum_law_succ]
    calc _ ≤ ∑ h₀, law (fun t h₀ => Y t h₀ (F t h₀)) T h₀ *
          ((1 - β) * lag (fun _ _ => ()) (fun _ => a) lo hi T h₀ + β * K) :=
          Finset.sum_le_sum fun h₀ _ => mul_le_mul_of_nonneg_left (hround T h₀)
            (law_nonneg hr T h₀)
      _ = (1 - β) * ∑ h₀, law (fun t h₀ => Y t h₀ (F t h₀)) T h₀ *
            lag (fun _ _ => ()) (fun _ => a) lo hi T h₀ + β * K := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, law_sum_one, one_mul,
            Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun h₀ _ => by ring
      _ ≤ (1 - β) * ((1 - β) ^ T / 4 + K) + β * K :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih (by linarith)) _
      _ = _ := by rw [pow_succ]; ring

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

/-! ## §2. No method follows faster -/

section Limit

/-- **Drift Cannot Be Followed Much Better**: suppose a value either stays at `1 / 2` or rises from
there by `v` with every answer. After `n` answers with `40 * v ^ 2 * n ^ 3 ≤ 1`, no estimate of the
current value, however computed, is reliable. In one of the two cases it is off by at least
`v * n / 2` with probability at least `1 / 3`.

The largest such `n` is about `(40 * v ^ 2) ^ (-1 / 3)`, so the unavoidable error is of order
`v ^ (1 / 3)`. `tracking_error_le` achieves this order when `step` is of order `v ^ (2 / 3)`. -/
theorem no_method_follows_faster (n : ℕ) (hn0 : 0 < n) {v : ℚ} (hv : 0 < v) (hvn : v * n ≤ 1 / 2)
    (hn : 40 * v ^ 2 * n ^ 3 ≤ 1) (f : (Fin n → Bool) → ℚ) :
    1 / 3 ≤ ∑ h ∈ Finset.univ.filter (fun h => v * n / 2 ≤ |f h - 1 / 2|),
      law (fun _ _ => 1 / 2) n h ∨
    1 / 3 ≤ ∑ h ∈ Finset.univ.filter (fun h => v * n / 2 ≤ |f h - (1 / 2 + v * n)|),
      law (fun t _ => 1 / 2 + v * (t + 1)) n h := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn0
  have hle : ∀ k < n, (k : ℚ) + 1 ≤ n := fun k hk => by exact_mod_cast hk
  refine no_estimate_spots_change n (fun t => v * (t + 1)) (fun k hk => ⟨by positivity, ?_⟩) ?_ f
  · exact (mul_le_mul_of_nonneg_left (hle k hk) hv.le).trans hvn
  · have h1 : ∑ k ∈ Finset.range n, (v * ((k : ℚ) + 1)) ^ 2 ≤ n * (v * n) ^ 2 := by
      calc _ ≤ ∑ _k ∈ Finset.range n, (v * n) ^ 2 := Finset.sum_le_sum fun k hk =>
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (hle k (Finset.mem_range.mp hk)) hv.le) 2
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    nlinarith

end Limit

end Rati.Values.DriftingValues
