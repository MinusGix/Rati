/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.SharpNoise

/-!
# Rare Questions Need No Forecast Grid

The recovery theorems in `RareQuestions` calibrate forecasts on a grid of `m + 2` points. The grid
costs a rare question twice: an error of `2 / (m + 1)` per asking that no number of answers removes,
and a factor `m + 2` inside the square root. Their guarantee says little until a question has been
asked many more times than there are grid points.

When the response to a question is anchored to a value, or to an interval of values, none of this
is needed. Forecasting each question by the running average of its own answers is enough.

## Results

* **`answer_moves`**: each answer pulls the estimate towards the interval, up to noise that shrinks
  with the step. This holds although the forecast itself influences the answer.
* **`repeated_question_error_le`**: after `T` answers the expected squared error is at most
  `gain ^ 2 / (4 * (T + 2 * gain - 1))`. This matches the lower bound `no_estimate_beats_own_count`
  up to a constant.
* **`rare_questions_without_grid`**: with adaptively chosen questions, every question's final error
  and the errors of all its forecasts are controlled by its own count. A failure probability of
  `(1 / 2) ^ ℓ` costs `2 * ℓ`, and the run length does not enter.
* **`average_promise_of_grid`**: whenever a grid of any size promises an average error of at most
  `ε`, the running average already promises it. A grid cannot promise it before `12 / ε ^ 3`
  askings.
* **`certified_split_without_grid`**: after a certified split a rarely asked part affects an old
  concept only in proportion to its weight.

The coupling between forecast and answer need not be known. It is enough to know a lower bound
`1 / gain` on `1 - α`. `coupling_range` shows that `α` lies between `-1` and `1` anyway unless there
are shocks, and `shock_widens` absorbs shocks into the value intervals.

## What the grid is still for

Anchoring is essential. If answers can change over time without any anchor, a running average lags
behind (`running_average_lags`), while a forecaster calibrated on a grid keeps its guarantee. The
grid also supports groups that overlap, which are not treated here. Values that are anchored at
every moment but change slowly are followed in `DriftingValues`.
-/

namespace Rati.Values.RunningAverage

open scoped BigOperators
open Rati.LogicalInduction.ContextualBanditLI Rati.LogicalInduction.OnlineCalibration
open Rati.LogicalInduction.AdaptiveBanditOmniprediction
open Rati.LogicalInduction.PerformativeOmniprediction
open Rati.Values.RareQuestions

/-! ## §1. One answer -/

section Step

variable {lo hi : ℚ}

theorem dist_le_abs {x y : ℚ} (hy : lo ≤ y ∧ y ≤ hi) : distToInterval lo hi x ≤ |x - y| := by
  have := distToInterval_triangle_sub lo hi x y
  rwa [distToInterval_eq_zero_iff.mpr hy, add_zero] at this

theorem exists_nearest (h : lo ≤ hi) (x : ℚ) :
    ∃ y, (lo ≤ y ∧ y ≤ hi) ∧ |x - y| = distToInterval lo hi x := by
  rcases le_total x lo with h1 | h1
  · refine ⟨lo, ⟨le_rfl, h⟩, ?_⟩
    rw [distToInterval, max_eq_left (by linarith : x - hi ≤ lo - x), max_eq_right (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  rcases le_total x hi with h2 | h2
  · exact ⟨x, ⟨h1, h2⟩, by
      rw [sub_self, abs_zero, distToInterval_eq_zero_iff.mpr ⟨h1, h2⟩]⟩
  · refine ⟨hi, ⟨h, le_rfl⟩, ?_⟩
    rw [distToInterval, max_eq_right (by linarith : lo - x ≤ x - hi), max_eq_right (by linarith),
      abs_of_nonneg (by linarith)]

/-- **One Answer Pulls the Estimate In**: the estimate `p` moves a fraction `a` of the way towards
a yes/no answer `b` whose chance is `(1 - α) * u + α * p` for some `u` in the interval. The new
distance to the interval is at most the size of a shrunken old error `e` plus noise. Both answers
share the same `e`. -/
theorem answer_moves {p u α a : ℚ} (hu : lo ≤ u ∧ u ≤ hi) (hα : 0 ≤ 1 - α) (ha : 0 ≤ a)
    (hαa : a * (1 - α) ≤ 1) :
    ∃ e, |e| = (1 - a * (1 - α)) * distToInterval lo hi p ∧ ∀ b,
      distToInterval lo hi (p + a * (b - p)) ≤ |e + a * (b - ((1 - α) * u + α * p))| := by
  obtain ⟨y, hy, hyp⟩ := exists_nearest (hu.1.trans hu.2) p
  have hc0 : 0 ≤ a * (1 - α) := mul_nonneg ha hα
  refine ⟨(1 - a * (1 - α)) * (p - y), ?_, fun b => ?_⟩
  · rw [abs_mul, abs_of_nonneg (by linarith), hyp]
  · have hy' : lo ≤ (1 - a * (1 - α)) * y + a * (1 - α) * u ∧
        (1 - a * (1 - α)) * y + a * (1 - α) * u ≤ hi := by
      constructor <;> nlinarith [hy.1, hy.2, hu.1, hu.2]
    refine (dist_le_abs hy').trans (le_of_eq (congrArg abs ?_))
    ring

/-- On average the squared distance to the interval shrinks by `(1 - a * (1 - α)) ^ 2`, up to noise
`a ^ 2 / 4`. -/
theorem answer_step {p u α a : ℚ} (hu : lo ≤ u ∧ u ≤ hi) (hρ : 0 ≤ (1 - α) * u + α * p ∧
    (1 - α) * u + α * p ≤ 1) (hα : 0 ≤ 1 - α) (ha : 0 ≤ a) (hαa : a * (1 - α) ≤ 1) :
    ((1 - α) * u + α * p) * distToInterval lo hi (p + a * (1 - p)) ^ 2 +
      (1 - ((1 - α) * u + α * p)) * distToInterval lo hi (p + a * (0 - p)) ^ 2 ≤
        ((1 - a * (1 - α)) * distToInterval lo hi p) ^ 2 + a ^ 2 / 4 := by
  obtain ⟨e, he, hmove⟩ := answer_moves (p := p) hu hα ha hαa
  set ρ : ℚ := (1 - α) * u + α * p
  have hsq : ∀ b, distToInterval lo hi (p + a * (b - p)) ^ 2 ≤ (e + a * (b - ρ)) ^ 2 := fun b => by
    rw [← sq_abs (e + _)]
    exact pow_le_pow_left₀ (distToInterval_nonneg _ _ _) (hmove b) 2
  have h1 := mul_le_mul_of_nonneg_left (hsq 1) hρ.1
  have h2 := mul_le_mul_of_nonneg_left (hsq 0) (sub_nonneg.mpr hρ.2)
  have hvar : a ^ 2 * (ρ * (1 - ρ)) ≤ a ^ 2 * (1 / 4) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (ρ - 1 / 2)]) (sq_nonneg a)
  have hid : ρ * (e + a * (1 - ρ)) ^ 2 + (1 - ρ) * (e + a * (0 - ρ)) ^ 2 =
      e ^ 2 + a ^ 2 * (ρ * (1 - ρ)) := by ring
  rw [← he, sq_abs]
  linarith

/-- Exponential form of one step, for an error `M` measured in units of the step and `u` the inverse
of the new count. -/
theorem exp_answer_step {M ρ u : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ρ * Real.exp (u / 2 * (M + (1 - ρ)) ^ 2) + (1 - ρ) * Real.exp (u / 2 * (M + (0 - ρ)) ^ 2) ≤
      Real.exp (u / 2 * (1 + u / 2) * M ^ 2 + u / 8) := by
  have h := yes_no_mgf_add_le h0 h1 (u / 2 * (M ^ 2 + ρ * (1 - ρ))) (u / 2 * (2 * M + (1 - 2 * ρ)))
  refine le_trans (le_of_eq ?_) (h.trans (Real.exp_le_exp.mpr ?_))
  · congr 3 <;> ring
  · have h2 : (2 * M + (1 - 2 * ρ)) ^ 2 ≤ 8 * M ^ 2 + 2 * (1 - 2 * ρ) ^ 2 := by
      nlinarith [sq_nonneg (2 * M - (1 - 2 * ρ))]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ u ^ 2 / 32)
    have h4 : u ^ 2 * (1 - 2 * ρ) ^ 2 ≤ u * (1 - 2 * ρ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith [mul_nonneg hu0 (sq_nonneg (1 - 2 * ρ))]

end Step

/-! ## §2. A running average for each question -/

section Average

variable {ι : Type*} [DecidableEq ι]

/-- The question asked, as a set of active groups. -/
abbrev one (q : (t : ℕ) → (Fin t → Bool) → ι) (t : ℕ) (h₀ : Fin t → Bool) : Finset ι := {q t h₀}

/-- Estimates of all questions' values after the answers so far. Each starts at `1 / 2`. When
question `i` is answered for the `n + 1`-st time its estimate moves a fraction
`gain i / (n + 2 * gain i)` of the way towards the answer. With `gain i = 1` this is the average of
the answers to `i` together with one extra answer of `1 / 2`. -/
def estimate (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) :
    (t : ℕ) → (Fin t → Bool) → ι → ℚ
  | 0, _ => fun _ => 1 / 2
  | t + 1, h =>
    let h₀ := Fin.init h
    let P := estimate q gain t h₀
    fun i => P i + if i = q t h₀ then
      gain i / (asked (one q) i t h₀ + 2 * gain i) * (boolToRat (h (Fin.last t)) - P i) else 0

/-- The forecast is the current estimate of the question being asked. -/
def average (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (t : ℕ) (h : Fin t → Bool) : ℚ :=
  estimate q gain t h (q t h)

theorem estimate_snoc (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (t : ℕ)
    (h₀ : Fin t → Bool) (b : Bool) (i : ι) :
    estimate q gain (t + 1) (Fin.snoc h₀ b) i = estimate q gain t h₀ i + if i = q t h₀ then
      gain i / (asked (one q) i t h₀ + 2 * gain i) * (boolToRat b - estimate q gain t h₀ i)
        else 0 := by
  conv_lhs => unfold estimate
  simp only [Fin.init_snoc, Fin.snoc_last]

theorem estimate_in_unit (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ}
    (hg : ∀ i, 1 ≤ gain i) (t : ℕ) (h : Fin t → Bool) (i : ι) :
    0 ≤ estimate q gain t h i ∧ estimate q gain t h i ≤ 1 := by
  induction t with
  | zero => simp only [estimate]; norm_num
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [estimate_snoc]
    have hP := ih h₀
    split_ifs
    · have hgi := hg i
      have hn : (0 : ℚ) ≤ asked (one q) i t h₀ := Nat.cast_nonneg _
      have hb := boolToRat_in_unit b
      set a := gain i / (asked (one q) i t h₀ + 2 * gain i) with ha
      have ha0 : 0 ≤ a := by positivity
      have ha1 : a ≤ 1 := by
        rw [ha, div_le_one (by linarith)]
        linarith
      constructor <;> nlinarith
    · rwa [add_zero]

/-- Squared distance of the estimate of `i` to its value interval. -/
def gap (q : (t : ℕ) → (Fin t → Bool) → ι) (gain lo hi : ι → ℚ) (i : ι) (t : ℕ)
    (h : Fin t → Bool) : ℚ :=
  distToInterval (lo i) (hi i) (estimate q gain t h i) ^ 2

/-- The response is anchored: when question `i` is asked and `p` is forecast, a yes has chance
`(1 - α i) * u + α i * p` for some `u` in the value interval of `i`. The point `u` may change from
round to round. -/
def Anchored (q : (t : ℕ) → (Fin t → Bool) → ι) (lo hi α : ι → ℚ)
    (Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ) : Prop :=
  ∀ t h₀ p, 0 ≤ p → p ≤ 1 → ∃ u, (lo (q t h₀) ≤ u ∧ u ≤ hi (q t h₀)) ∧
    Y t h₀ p = (1 - α (q t h₀)) * u + α (q t h₀) * p

/-- One round for the question asked, with `s = n + 2 * gain - 1`: for either answer `b` the new
distance is at most `|e + gain / (s + 1) * (b - ρ)|`. Here `|e|` is at most `s / (s + 1)` times the
old distance and `ρ` is the chance of a yes. -/
theorem gap_moves {q : (t : ℕ) → (Fin t → Bool) → ι} {gain lo hi α : ι → ℚ}
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2) (hanch : Anchored q lo hi α Y)
    (t : ℕ) (h₀ : Fin t → Bool) {i : ι} (hq : i = q t h₀) :
    let s : ℚ := asked (one q) i t h₀ + 2 * gain i - 1
    ∃ e, e ^ 2 ≤ (s / (s + 1)) ^ 2 * gap q gain lo hi i t h₀ ∧ ∀ b,
      gap q gain lo hi i (t + 1) (Fin.snoc h₀ b) ≤
        (e + gain i / (s + 1) * (boolToRat b - Y t h₀ (average q gain t h₀))) ^ 2 := by
  intro s
  have hgi := hg i
  have hn : (0 : ℚ) ≤ asked (one q) i t h₀ := Nat.cast_nonneg _
  have hs : 1 ≤ s := by simp only [s]; linarith
  have hs1 : (asked (one q) i t h₀ : ℚ) + 2 * gain i = s + 1 := by simp only [s]; ring
  set p := estimate q gain t h₀ i with hp
  have hpu := estimate_in_unit q hg t h₀ i
  have hav : average q gain t h₀ = p := by rw [average, ← hq]
  obtain ⟨u, hu, hYu⟩ := hanch t h₀ p hpu.1 hpu.2
  rw [← hq] at hu hYu
  have h1 : 1 ≤ gain i * (1 - α i) := by
    have := mul_le_mul_of_nonneg_left (hα i).1 (by linarith : (0 : ℚ) ≤ gain i)
    rwa [mul_one_div_cancel (by linarith : gain i ≠ 0)] at this
  have haα : gain i / (s + 1) * (1 - α i) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by linarith), ← hs1]
    nlinarith [(hα i).2]
  have hshrink : 1 - gain i / (s + 1) * (1 - α i) ≤ s / (s + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), sub_mul,
      div_mul_cancel₀ _ (by linarith : s + 1 ≠ 0)]
    linarith
  obtain ⟨e, he, hmove⟩ := answer_moves (p := p) hu
    ((by positivity : 0 ≤ 1 / gain i).trans (hα i).1) (by positivity : 0 ≤ gain i / (s + 1)) haα
  have hd := distToInterval_nonneg (lo i) (hi i) p
  refine ⟨e, ?_, fun b => ?_⟩
  · rw [← sq_abs, he, gap, ← hp, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hd)
      (mul_le_mul_of_nonneg_right hshrink hd) 2
  · rw [gap, estimate_snoc, ite_eq_left hq, ← hp, hs1, hav, hYu, ← sq_abs (e + _)]
    exact pow_le_pow_left₀ (distToInterval_nonneg _ _ _) (hmove _) 2

/-- One round on average: the squared distance for the question asked shrinks by
`(s / (s + 1)) ^ 2`, up to noise `gain ^ 2 / (4 * (s + 1) ^ 2)`. -/
theorem gap_step {q : (t : ℕ) → (Fin t → Bool) → ι} {gain lo hi α : ι → ℚ}
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1) (hanch : Anchored q lo hi α Y)
    (t : ℕ) (h₀ : Fin t → Bool) {i : ι} (hq : i = q t h₀) :
    let ρ := Y t h₀ (average q gain t h₀)
    let s : ℚ := asked (one q) i t h₀ + 2 * gain i - 1
    ρ * gap q gain lo hi i (t + 1) (Fin.snoc h₀ true) +
      (1 - ρ) * gap q gain lo hi i (t + 1) (Fin.snoc h₀ false) ≤
        (s / (s + 1)) ^ 2 * gap q gain lo hi i t h₀ + gain i ^ 2 / (4 * (s + 1) ^ 2) := by
  intro ρ s
  have hρ : 0 ≤ ρ ∧ ρ ≤ 1 := hY t h₀ _ (estimate_in_unit q hg t h₀ _).1
    (estimate_in_unit q hg t h₀ _).2
  obtain ⟨e, he, hmove⟩ := gap_moves hg hα hanch t h₀ hq
  have h1 := mul_le_mul_of_nonneg_left (hmove true) hρ.1
  have h2 := mul_le_mul_of_nonneg_left (hmove false) (sub_nonneg.mpr hρ.2)
  simp only [boolToRat, ↓reduceIte, Bool.false_eq_true] at h1 h2
  change _ ≤ ρ * (e + gain i / (s + 1) * (1 - ρ)) ^ 2 at h1
  change _ ≤ (1 - ρ) * (e + gain i / (s + 1) * (0 - ρ)) ^ 2 at h2
  have hvar : (gain i / (s + 1)) ^ 2 * (ρ * (1 - ρ)) ≤ (gain i / (s + 1)) ^ 2 * (1 / 4) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (ρ - 1 / 2)]) (sq_nonneg _)
  have hid : ρ * (e + gain i / (s + 1) * (1 - ρ)) ^ 2 +
      (1 - ρ) * (e + gain i / (s + 1) * (0 - ρ)) ^ 2 =
        e ^ 2 + (gain i / (s + 1)) ^ 2 * (ρ * (1 - ρ)) := by ring
  have hlast : (gain i / (s + 1)) ^ 2 * (1 / 4) = gain i ^ 2 / (4 * (s + 1) ^ 2) := by
    rw [div_pow]
    field_simp
  linarith

theorem gap_nonneg (q : (t : ℕ) → (Fin t → Bool) → ι) (gain lo hi : ι → ℚ) (i : ι) (t : ℕ)
    (h : Fin t → Bool) : 0 ≤ gap q gain lo hi i t h := sq_nonneg _

theorem gap_snoc_other {q : (t : ℕ) → (Fin t → Bool) → ι} {gain lo hi : ι → ℚ} {i : ι} {t : ℕ}
    {h₀ : Fin t → Bool} (hq : i ≠ q t h₀) (b : Bool) :
    gap q gain lo hi i (t + 1) (Fin.snoc h₀ b) = gap q gain lo hi i t h₀ := by
  rw [gap, estimate_snoc, ite_eq_right hq, add_zero, gap]

private theorem start_le {q : (t : ℕ) → (Fin t → Bool) → ι} {gain lo hi : ι → ℚ} {i : ι}
    (hv : lo i ≤ 1 ∧ 0 ≤ hi i) (h : Fin 0 → Bool) : gap q gain lo hi i 0 h ≤ 1 / 4 := by
  have h0 := distToInterval_nonneg (lo i) (hi i) (1 / 2)
  have h1 : distToInterval (lo i) (hi i) (1 / 2) ≤ 1 / 2 :=
    max_le (by norm_num) (max_le (by linarith) (by linarith))
  simp only [gap, estimate]
  nlinarith

/-- **The Error of a Running Average, On Average**: with `s = n + 2 * gain - 1` for a question asked
`n` times, `s ^ 2` times the squared distance of its estimate to its value interval is at most
`((2 * gain - 1) ^ 2 + gain ^ 2 * n) / 4` in expectation. There is no logarithm, although `n` may be
random and depend on the answers. -/
theorem expected_gap_le {q : (t : ℕ) → (Fin t → Bool) → ι} {gain lo hi α : ι → ℚ}
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1) (hanch : Anchored q lo hi α Y)
    {i : ι} (hv : lo i ≤ 1 ∧ 0 ≤ hi i) (T : ℕ) :
    let r : (t : ℕ) → (Fin t → Bool) → ℚ := fun t h₀ => Y t h₀ (average q gain t h₀)
    ∑ h, law r T h * ((asked (one q) i T h + 2 * gain i - 1) ^ 2 * gap q gain lo hi i T h -
      gain i ^ 2 / 4 * asked (one q) i T h) ≤ (2 * gain i - 1) ^ 2 / 4 := by
  intro r
  have hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1 := fun t h₀ =>
    hY t h₀ _ (estimate_in_unit q hg t h₀ _).1 (estimate_in_unit q hg t h₀ _).2
  induction T with
  | zero =>
    rw [Fintype.sum_unique]
    have := mul_le_mul_of_nonneg_left (start_le (q := q) (gain := gain) hv default)
      (sq_nonneg (2 * gain i - 1))
    simp only [law, asked, Nat.cast_zero, one_mul, zero_add, mul_zero, sub_zero]
    exact this.trans (le_of_eq (by ring))
  | succ T ih =>
    rw [sum_law_succ]
    refine (Finset.sum_le_sum fun h₀ _ =>
      mul_le_mul_of_nonneg_left ?_ (law_nonneg hr T h₀)).trans ih
    simp only [asked_snoc, one, Finset.mem_singleton]
    by_cases hq : i = q T h₀
    · have hstep := gap_step hg hα hY hanch T h₀ hq
      dsimp only at hstep
      simp only [ite_eq_left hq]
      have hn : (0 : ℚ) ≤ asked (one q) i T h₀ := Nat.cast_nonneg _
      set n : ℚ := ((asked (one q) i T h₀ : ℕ) : ℚ) with hndef
      set σ : ℚ := n + 2 * gain i - 1 with hσ
      have hσ1 : 0 < σ + 1 := by linarith [hg i]
      have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg (σ + 1))
      rw [show (σ + 1) ^ 2 * ((σ / (σ + 1)) ^ 2 * gap q gain lo hi i T h₀ +
        gain i ^ 2 / (4 * (σ + 1) ^ 2)) = σ ^ 2 * gap q gain lo hi i T h₀ + gain i ^ 2 / 4 by
          field_simp] at hmul
      push_cast
      rw [show n + 1 + 2 * gain i - 1 = σ + 1 by rw [hσ]; ring]
      linarith
    · simp only [ite_eq_right hq, add_zero, gap_snoc_other hq]
      linarith

/-- **A Rare Question Needs No Grid**: a question asked `T` times in a row ends with expected
squared error at most `gain ^ 2 / (4 * (T + 2 * gain - 1))`. By `no_estimate_beats_own_count` no
method improves this by more than a constant factor. -/
theorem repeated_question_error_le {gain lo hi α : ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hg : 1 ≤ gain) (hα : 1 / gain ≤ 1 - α ∧ 1 - α ≤ 2) (hv : lo ≤ 1 ∧ 0 ≤ hi)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → ∃ u, (lo ≤ u ∧ u ≤ hi) ∧
      Y t h₀ p = (1 - α) * u + α * p) (T : ℕ) :
    let q : (t : ℕ) → (Fin t → Bool) → Unit := fun _ _ => ()
    let est := estimate q fun _ => gain
    ∑ h, law (fun t h₀ => Y t h₀ (est t h₀ ())) T h * distToInterval lo hi (est T h ()) ^ 2 ≤
      gain ^ 2 / (4 * (T + 2 * gain - 1)) := by
  intro q est
  have h := expected_gap_le (q := q) (gain := fun _ => gain) (lo := fun _ => lo)
    (hi := fun _ => hi) (α := fun _ => α) (fun _ => hg) (fun _ => hα) hY hanch (i := ()) hv T
  have hask : ∀ (t : ℕ) (h : Fin t → Bool), asked (one q) () t h = t := fun t h => by
    induction t with
    | zero => rfl
    | succ t ih => simp [asked, ih, one]
  simp only [hask, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, law_sum_one, one_mul] at h
  have hT : (0 : ℚ) ≤ T := Nat.cast_nonneg _
  have hs : (0 : ℚ) < T + 2 * gain - 1 := by linarith
  set E := ∑ h, law (fun t h₀ => Y t h₀ (est t h₀ ())) T h *
    distToInterval lo hi (est T h ()) ^ 2 with hE
  have hsum : ∑ h, law (fun t h₀ => Y t h₀ (average q (fun _ => gain) t h₀)) T h *
      ((T + 2 * gain - 1) ^ 2 * gap q (fun _ => gain) (fun _ => lo) (fun _ => hi) () T h) =
        (T + 2 * gain - 1) ^ 2 * E := by
    rw [hE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by simp only [gap, average, est]; ring
  rw [hsum] at h
  rw [le_div_iff₀ (by linarith)]
  have hkey : (T + 2 * gain - 1) ^ 2 * E ≤ (T + 2 * gain - 1) * (gain ^ 2 / 4) := by
    nlinarith [sq_nonneg (gain - 1), mul_nonneg (sq_nonneg (gain - 1)) (by linarith :
      (0 : ℚ) ≤ 2 * gain - 1)]
  have := le_of_mul_le_mul_left (by linarith [hkey, sq (T + 2 * gain - 1 : ℚ)] :
    (T + 2 * gain - 1) * ((T + 2 * gain - 1) * E) ≤ (T + 2 * gain - 1) * (gain ^ 2 / 4)) hs
  linarith

/-- What the exponential argument controls: `n + 2 * gain - 1` times the current squared error of a
question plus a third of the squared errors of all its past forecasts, in units of `2 * gain ^ 2`,
less an eighth of `1 + harmonic n`. -/
def excess (q : (t : ℕ) → (Fin t → Bool) → ι) (gain lo hi : ι → ℚ) (i : ι) (T : ℕ)
    (h : Fin T → Bool) : ℚ :=
  ((asked (one q) i T h + 2 * gain i - 1) * gap q gain lo hi i T h +
    total (one q) i (fun t h₀ _ => gap q gain lo hi i t h₀) T h / 3) / (2 * gain i ^ 2) -
      (1 + harmonic (asked (one q) i T h)) / 8

/-- **The Error of a Running Average Has Bounded Exponential Moments** against the question's own
random count. -/
theorem exp_excess_le_one {q : (t : ℕ) → (Fin t → Bool) → ι} {gain lo hi α : ι → ℚ}
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1) (hanch : Anchored q lo hi α Y)
    {i : ι} (hv : lo i ≤ 1 ∧ 0 ≤ hi i) (T : ℕ) :
    ∑ h, (law (fun t h₀ => Y t h₀ (average q gain t h₀)) T h : ℝ) *
      Real.exp (excess q gain lo hi i T h) ≤ 1 := by
  have hr : ∀ t h₀, 0 ≤ Y t h₀ (average q gain t h₀) ∧ Y t h₀ (average q gain t h₀) ≤ 1 :=
    fun t h₀ => hY t h₀ _ (estimate_in_unit q hg t h₀ _).1 (estimate_in_unit q hg t h₀ _).2
  have hgi := hg i
  have hg2 : 0 < 2 * gain i ^ 2 := by positivity
  induction T with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [law, Rat.cast_one, one_mul, Real.exp_le_one_iff]
    have h0 := start_le (q := q) (gain := gain) hv default
    have : excess q gain lo hi i 0 default ≤ 0 := by
      simp only [excess, asked, total, adaptQueryMartSum, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.cast_zero, zero_add, zero_div, add_zero, harmonic_zero]
      rw [sub_nonpos, div_le_iff₀ hg2]
      nlinarith [sq_nonneg (gain i - 1)]
    exact_mod_cast this
  | succ T ih =>
    rw [sum_law_succ_real]
    refine (Finset.sum_le_sum fun h₀ _ => mul_le_mul_of_nonneg_left ?_
      (Rat.cast_nonneg.mpr (law_nonneg hr T h₀))).trans ih
    by_cases hq : i = q T h₀
    · obtain ⟨e, he, hmove⟩ := gap_moves hg hα hanch T h₀ hq
      set ρ := Y T h₀ (average q gain T h₀) with hρdef
      set n : ℕ := asked (one q) i T h₀ with hndef
      have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
      set σ : ℚ := n + 2 * gain i - 1 with hσ
      have hσ1 : 1 ≤ σ := by linarith
      set G := gap q gain lo hi i T h₀ with hG
      have hG0 : 0 ≤ G := gap_nonneg _ _ _ _ _ _ _
      set P := total (one q) i (fun t h₀ _ => gap q gain lo hi i t h₀) T h₀ with hP
      set M : ℚ := (σ + 1) * e / gain i with hM
      set u : ℚ := (σ + 1)⁻¹ with hu
      have hu0 : 0 < u := by positivity
      have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      -- The part of the exponent that the answer does not change.
      set K : ℚ := (P + G) / 3 / (2 * gain i ^ 2) - (1 + harmonic (n + 1)) / 8 with hK
      have hbound : ∀ b, excess q gain lo hi i (T + 1) (Fin.snoc h₀ b) ≤
          K + u / 2 * (M + (boolToRat b - ρ)) ^ 2 := fun b => by
        have hask : asked (one q) i (T + 1) (Fin.snoc h₀ b) = n + 1 := by
          rw [asked_snoc, ite_eq_left (Finset.mem_singleton.mpr hq)]
        have htot : total (one q) i (fun t h₀ _ => gap q gain lo hi i t h₀) (T + 1)
            (Fin.snoc h₀ b) = P + G := by
          rw [total_snoc, ite_eq_left (Finset.mem_singleton.mpr hq)]
        have hscale : (σ + 1) * (e + gain i / (σ + 1) * (boolToRat b - ρ)) ^ 2 / (2 * gain i ^ 2) =
            u / 2 * (M + (boolToRat b - ρ)) ^ 2 := by
          rw [hM, hu]
          field_simp
        have h1 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmove b) (by linarith : 0 ≤ σ + 1)) hg2.le
        rw [hscale] at h1
        have h2 : ((n + 1 : ℕ) : ℚ) + 2 * gain i - 1 = σ + 1 := by rw [hσ]; push_cast; ring
        rw [excess, hask, htot, h2, add_div]
        linarith
      have hstep := exp_answer_step (M := M) (ρ := ρ) (u := u)
        (Rat.cast_nonneg.mpr (hr T h₀).1) (by exact_mod_cast (hr T h₀).2)
        (Rat.cast_nonneg.mpr hu0.le) (by exact_mod_cast hu1)
      have hfinal : K + (u / 2 * (1 + u / 2) * M ^ 2 + u / 8) ≤ excess q gain lo hi i T h₀ := by
        have hM2 : M ^ 2 ≤ σ ^ 2 * G / gain i ^ 2 := by
          rw [hM, div_pow, mul_pow]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          have := mul_le_mul_of_nonneg_left he (sq_nonneg (σ + 1))
          refine this.trans (le_of_eq ?_)
          field_simp
        have h1 : u / 2 * (1 + u / 2) * M ^ 2 ≤ (σ - 1 / 3) * G / (2 * gain i ^ 2) := by
          have h2 : u * (1 + u / 2) * σ ^ 2 ≤ σ - 1 / 3 := by
            rw [show u * (1 + u / 2) * σ ^ 2 = (σ ^ 2 * (σ + 3 / 2)) / (σ + 1) ^ 2 by
              rw [hu]; field_simp; ring, div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg (by linarith : 0 ≤ σ - 1) (by linarith : 0 ≤ σ)]
          calc u / 2 * (1 + u / 2) * M ^ 2 ≤ u / 2 * (1 + u / 2) * (σ ^ 2 * G / gain i ^ 2) :=
                mul_le_mul_of_nonneg_left hM2 (by positivity)
            _ = u * (1 + u / 2) * σ ^ 2 * (G / (2 * gain i ^ 2)) := by field_simp
            _ ≤ (σ - 1 / 3) * (G / (2 * gain i ^ 2)) :=
                mul_le_mul_of_nonneg_right h2 (div_nonneg hG0 hg2.le)
            _ = _ := by ring
        have h3 : u ≤ ((n + 1 : ℕ) : ℚ)⁻¹ := by
          rw [hu]
          push_cast
          exact inv_anti₀ (by linarith) (by linarith)
        have h4 : (σ - 1 / 3) * G / (2 * gain i ^ 2) + (P + G) / 3 / (2 * gain i ^ 2) =
            (σ * G + P / 3) / (2 * gain i ^ 2) := by ring
        rw [excess, ← hndef, ← hσ, ← hG, ← hP, hK, harmonic_succ]
        linarith
      calc _ ≤ (ρ : ℝ) * Real.exp (K + u / 2 * (M + (1 - ρ)) ^ 2) +
            (1 - ρ) * Real.exp (K + u / 2 * (M + (0 - ρ)) ^ 2) := by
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
        _ = Real.exp K * (ρ * Real.exp (u / 2 * (M + (1 - ρ)) ^ 2) +
              (1 - ρ) * Real.exp (u / 2 * (M + (0 - ρ)) ^ 2)) := by
            rw [Real.exp_add, Real.exp_add]
            ring
        _ ≤ Real.exp K * Real.exp (u / 2 * (1 + u / 2) * M ^ 2 + u / 8) :=
            mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
        _ ≤ _ := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by exact_mod_cast hfinal)
    · have hsame : ∀ b, excess q gain lo hi i (T + 1) (Fin.snoc h₀ b) =
          excess q gain lo hi i T h₀ := fun b => by
        have hne : i ∉ one q T h₀ := fun h => hq (Finset.mem_singleton.mp h)
        rw [excess, asked_snoc, total_snoc, ite_eq_right hne, ite_eq_right hne, add_zero, add_zero,
          gap_snoc_other hq, excess]
      rw [hsame, hsame]
      linarith

variable [Fintype ι]

/-- Answers for which every question's current and past errors are controlled, with `ℓ i` bits of
confidence for question `i`. -/
def settled (q : (t : ℕ) → (Fin t → Bool) → ι) (gain lo hi : ι → ℚ) (ℓ : ι → ℕ) (T : ℕ) :
    Finset (Fin T → Bool) :=
  Finset.univ.filter fun h => ∀ i, excess q gain lo hi i T h ≤ ℓ i

/-- **Rare Questions Without a Grid**: one question is asked per round, possibly chosen from the
answers so far, and each answer is a yes with a chance anchored to the value interval of the
question asked. Forecast each question by the running average of its own answers. With probability
at least `1 - ∑ i, (1 / 2) ^ ℓ i`, for every question `i`, asked `n` times,
1. the final squared distance of its estimate to the interval is at most `B / (n + 1)`, and
2. the distances of all its forecasts add up to at most `√(3 * n * B)`, where
   `B = gain i ^ 2 * ((1 + harmonic n) / 4 + 2 * ℓ i)`. The run length and the other questions do
   not enter, and nothing plays the role of the grid size `m` in `questions_recover_in_bits`. The
   coupling need not be known, only that `1 - α i` is at least `1 / gain i`. -/
theorem rare_questions_without_grid {q : (t : ℕ) → (Fin t → Bool) → ι} {gain lo hi α : ι → ℚ}
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2) (hv : ∀ i, lo i ≤ 1 ∧ 0 ≤ hi i)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1) (hanch : Anchored q lo hi α Y)
    (ℓ : ι → ℕ) (T : ℕ) :
    let F := average q gain
    let good := settled q gain lo hi ℓ T
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ good, law (fun t h₀ => Y t h₀ (F t h₀)) T h ∧
    ∀ h ∈ good, ∀ i,
      let n := asked (one q) i T h
      let B : ℚ := gain i ^ 2 * ((1 + harmonic n) / 4 + 2 * ℓ i)
      (n + 1) * distToInterval (lo i) (hi i) (estimate q gain T h i) ^ 2 ≤ B ∧
      (∑ t ∈ rounds (one q) i T h, distToInterval (lo i) (hi i) (F t (before h t))) ^ 2 ≤
        3 * n * B := by
  intro F good
  have hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1 := fun t h₀ => estimate_in_unit q hg t h₀ _
  refine ⟨all_le_of_exp_le_bits (fun t h₀ => hY t h₀ _ (hF t h₀).1 (hF t h₀).2)
    (fun i => exp_excess_le_one hg hα hY hanch (hv i) T) ℓ, fun h hh i => ?_⟩
  intro n B
  have hgi := hg i
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have hG := gap_nonneg q gain lo hi i T h
  set P := total (one q) i (fun t h₀ _ => gap q gain lo hi i t h₀) T h with hP
  have hP0 : 0 ≤ P := by
    rw [hP, total_eq_sum_rounds]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgood : (n + 2 * gain i - 1) * gap q gain lo hi i T h + P / 3 ≤ B := by
    have := (Finset.mem_filter.mp hh).2 i
    rw [excess, sub_le_iff_le_add, div_le_iff₀ (by positivity)] at this
    refine this.trans (le_of_eq ?_)
    simp only [B, n]
    ring
  constructor
  · refine le_trans ?_ hgood
    change (n + 1) * gap q gain lo hi i T h ≤ _
    have := mul_le_mul_of_nonneg_right (by linarith : (n : ℚ) + 1 ≤ n + 2 * gain i - 1) hG
    linarith
  · have hcs := sq_sum_le_card_mul_sum_sq (rounds (one q) i T h)
      (fun t => distToInterval (lo i) (hi i) (F t (before h t)))
    have hsame : ∑ t ∈ rounds (one q) i T h,
        distToInterval (lo i) (hi i) (F t (before h t)) ^ 2 = P := by
      rw [hP, total_eq_sum_rounds]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hqt : i = q t (before h t) := Finset.mem_singleton.mp (Finset.mem_filter.mp ht).2
      simp only [F, average, gap, ← hqt]
    rw [card_rounds, hsame] at hcs
    have h4 : P ≤ 3 * B := by
      have := mul_nonneg (by linarith : (0 : ℚ) ≤ n + 2 * gain i - 1) hG
      linarith
    calc _ ≤ (n : ℚ) * P := hcs
      _ ≤ n * (3 * B) := mul_le_mul_of_nonneg_left h4 hn
      _ = _ := by ring

end Average

/-! ## §3. What anchoring means, and what the grid is still for -/

section Scope

/-- **A Response Cannot Overreact Throughout**: if a chance `y p` follows `(1 - α) * v + α * p` for
every forecast `p`, up to shocks `δ_s`, then `|α| ≤ 1 + 2 * δ_s`, because `y` stays between `0` and
`1`. So `1 - α ≤ 2` costs nothing without shocks, and couplings `α > 1` do not occur. -/
theorem coupling_range {y : ℚ → ℚ} {v α δ_s : ℚ}
    (hy : ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ y p ∧ y p ≤ 1)
    (h : ∀ p, 0 ≤ p → p ≤ 1 → |y p - ((1 - α) * v + α * p)| ≤ δ_s) : |α| ≤ 1 + 2 * δ_s := by
  have h0 := abs_le.mp (h 0 le_rfl zero_le_one)
  have h1 := abs_le.mp (h 1 zero_le_one le_rfl)
  have y0 := hy 0 le_rfl zero_le_one
  have y1 := hy 1 zero_le_one le_rfl
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, y0.1, y0.2, y1.1, y1.2]

/-- Shocks widen the value interval: a response within `δ_s` of an anchored one is itself anchored
to the interval widened by `gain * δ_s`. -/
theorem shock_widens {y v p α lo hi δ_s gain : ℚ} (hg : 0 < gain) (hα : 1 / gain ≤ 1 - α)
    (hv : lo ≤ v ∧ v ≤ hi) (h : |y - ((1 - α) * v + α * p)| ≤ δ_s) :
    ∃ u, (lo - gain * δ_s ≤ u ∧ u ≤ hi + gain * δ_s) ∧ y = (1 - α) * u + α * p := by
  have hα0 : 0 < 1 - α := (one_div_pos.mpr hg).trans_le hα
  have h1 : 1 ≤ gain * (1 - α) := by
    have := mul_le_mul_of_nonneg_left hα hg.le
    rwa [mul_one_div_cancel hg.ne'] at this
  have hδ : 0 ≤ δ_s := (abs_nonneg _).trans h
  set e := y - ((1 - α) * v + α * p) with he
  have hsmall : |e / (1 - α)| ≤ gain * δ_s := by
    rw [abs_div, abs_of_pos hα0, div_le_iff₀ hα0]
    nlinarith
  obtain ⟨h2, h3⟩ := abs_le.mp hsmall
  refine ⟨v + e / (1 - α), ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
  rw [mul_add, mul_div_cancel₀ _ hα0.ne', he]
  ring

/-- A response that follows two values exactly, at every forecast, follows only one. This is why the
recovery theorems anchor a question only at the rounds that ask it. -/
theorem anchor_unique {y : ℚ → ℚ} {v v' α α' : ℚ} (hα : α ≠ 1)
    (h : ∀ p, 0 ≤ p → p ≤ 1 → y p = (1 - α) * v + α * p)
    (h' : ∀ p, 0 ≤ p → p ≤ 1 → y p = (1 - α') * v' + α' * p) : v = v' ∧ α = α' := by
  have a0 := h 0 le_rfl zero_le_one
  have a1 := h 1 zero_le_one le_rfl
  have b0 := h' 0 le_rfl zero_le_one
  have b1 := h' 1 zero_le_one le_rfl
  have hαα : α = α' := by linarith
  subst hαα
  refine ⟨mul_left_cancel₀ (sub_ne_zero.mpr hα.symm) ?_, rfl⟩
  linarith

/-- What `questions_recover_in_bits` promises per asking for a question asked `n` times, without
shocks and with coupling `0`, on a grid of size `m`. -/
def gridPromise (m n ℓ : ℕ) : ℚ :=
  rate m n (6 + harmonic n / 2 + 2 * ℓ) / n + 2 / (m + 1)

/-- **The Grid Never Promises More**: whenever some grid size promises an average error of at most
`ε ≤ 1` per asking, `rare_questions_without_grid` with `gain = 1` already promises it:
`3 * B ≤ n * ε ^ 2` for its constant `B`. -/
theorem average_promise_of_grid {m n ℓ : ℕ} {ε : ℚ} (hn : 0 < n) (hε : 0 < ε ∧ ε ≤ 1)
    (h : gridPromise m n ℓ ≤ ε) :
    3 * ((1 + harmonic n) / 4 + 2 * ℓ) ≤ n * ε ^ 2 ∧ 12 ≤ ε ^ 3 * n := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hH : 0 ≤ harmonic n := Finset.sum_nonneg fun _ _ => by positivity
  set A : ℚ := 6 + harmonic n / 2 + 2 * ℓ with hA
  have hA6 : 6 ≤ A := by
    have : (0 : ℚ) ≤ ℓ := Nat.cast_nonneg _
    linarith
  have hr0 : 0 < rate m n A := ratCeilSqrt_pos _
  have hgrid0 : (0 : ℚ) < 2 / (m + 1) := by positivity
  have h1 : rate m n A / n ≤ ε := by
    have : rate m n A / n + 2 / (m + 1) ≤ ε := h
    linarith
  have h2 : 2 / ((m : ℚ) + 1) ≤ ε := by
    have : rate m n A / n + 2 / (m + 1) ≤ ε := h
    linarith [div_pos hr0 hnq]
  have hm : 2 ≤ ε * (m + 1) := (div_le_iff₀ (by positivity)).mp h2
  have hsq : ((m : ℚ) + 2) * A ≤ n * ε ^ 2 := by
    have h3 : ((m + 2 : ℕ) : ℚ) * (n * A) ≤ rate m n A ^ 2 := le_ratCeilSqrt_sq _
    have h4 : rate m n A ^ 2 ≤ (ε * n) ^ 2 := pow_le_pow_left₀ hr0.le ((div_le_iff₀ hnq).mp h1) 2
    have h5 : n * (((m : ℚ) + 2) * A) ≤ n * (n * ε ^ 2) := by
      push_cast at h3
      calc _ = ((m : ℚ) + 2) * (n * A) := by ring
        _ ≤ (ε * n) ^ 2 := h3.trans h4
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 hnq
  constructor
  · have hm1 : (3 : ℚ) ≤ m + 2 := by nlinarith [hε.2]
    have := mul_le_mul_of_nonneg_right hm1 (by linarith : 0 ≤ A)
    linarith
  · have h6 : 2 * 6 ≤ ε * ((m : ℚ) + 2) * A := by nlinarith [hε.1]
    have h7 := mul_le_mul_of_nonneg_left hsq hε.1.le
    calc (12 : ℚ) = 2 * 6 := by norm_num
      _ ≤ ε * (((m : ℚ) + 2) * A) := by linarith
      _ ≤ ε * (n * ε ^ 2) := h7
      _ = _ := by ring

/-- `n` answers of yes followed by answers of no. -/
def turn (n t : ℕ) : Fin t → Bool := fun j => decide (j.1 < n)

/-- **What the Grid Is Still For**: anchoring is needed. If a question is answered yes `n` times
and then no `n` times, the running average forecasts at least `1 / 2` before every one of those
no's. A forecaster calibrated on a grid makes a total error of order `√n` in each bin whatever the
answers are (`one_question_miss_le`). -/
theorem running_average_lags (n k : ℕ) (hk : k ≤ n) :
    1 / 2 ≤ estimate (fun _ _ => ()) (fun _ => 1) (n + k) (turn n (n + k)) () := by
  have hask : ∀ (t : ℕ) (h : Fin t → Bool), asked (one fun _ _ => ()) () t h = t := fun t h => by
    induction t with
    | zero => rfl
    | succ t ih => simp [asked, ih, one]
  have hinit : ∀ t, Fin.init (turn n (t + 1)) = turn n t := fun t => rfl
  have hval : ∀ t, estimate (fun _ _ => ()) (fun _ => 1) t (turn n t) () =
      (min (t : ℚ) n + 1 / 2) / (t + 1) := fun t => by
    induction t with
    | zero => simp [estimate]
    | succ t ih =>
      simp only [estimate, hinit, ih, hask, ↓reduceIte, turn, Fin.val_last]
      have ht : (0 : ℚ) < t + 1 := by positivity
      by_cases hlt : t < n
      · have h1 : (t : ℚ) ≤ n := by exact_mod_cast hlt.le
        have h2 : ((t + 1 : ℕ) : ℚ) ≤ n := by exact_mod_cast hlt
        rw [min_eq_left h1, min_eq_left h2]
        simp only [hlt, decide_true, boolToRat, ↓reduceIte]
        push_cast
        field_simp
        ring
      · have h1 : (n : ℚ) ≤ t := by exact_mod_cast not_lt.mp hlt
        have h2 : (n : ℚ) ≤ ((t + 1 : ℕ) : ℚ) := by push_cast; linarith
        rw [min_eq_right h1, min_eq_right h2]
        simp only [hlt, decide_false, boolToRat, Bool.false_eq_true, ↓reduceIte]
        push_cast
        field_simp
        ring
  have hk' : (k : ℚ) ≤ n := by exact_mod_cast hk
  rw [hval, min_eq_right (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]),
    div_le_div_iff₀ two_pos (by positivity)]
  push_cast
  linarith

end Scope

/-! ## §4. After a certified split -/

section Split

/-- **A Certified Split Learned Without a Grid (`ℚ`-exact)**: a helper splits the learner's
concepts under a `ConceptSplitCertificate`, asks about one new concept per round, and estimates each
by the running average of its own answers. Suppose the new commitments permit every judgment in the
learner's value intervals. With probability at least `1 - ∑ z', (1 / 2) ^ ℓ z'`, for any allowances
`err` that are large enough for the number of answers each new concept has had, the estimates
average over each old concept to within `ε_ret` plus the same average of `err` of a judgment the
original commitments permit. So a rarely asked part affects an old concept only in proportion to
its weight.
-/
theorem certified_split_without_grid {Ω Z Z' : Type*} [Fintype Z] [DecidableEq Z] [Fintype Z']
    [DecidableEq Z'] {φ : Ω → Z} {φ' : Ω → Z'} {π : Z' → Z} {C : DiffBounds Z ℚ}
    {C' : DiffBounds Z' ℚ} {ε_ret : ℚ} {w : Z → ℚ} {w' : Z' → ℚ}
    (hcert : ConceptSplitCertificate φ φ' π C C' ε_ret w w') {lo hi : Z' → ℚ}
    (hbox : ∀ z', lo z' ≤ hi z') (hv : ∀ z', lo z' ≤ 1 ∧ 0 ≤ hi z')
    (hcone : ∀ v' : Z' → ℚ, (∀ z', lo z' ≤ v' z' ∧ v' z' ≤ hi z') → C'.Allows v')
    {q : (t : ℕ) → (Fin t → Bool) → Z'} {gain α : Z' → ℚ}
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ} (hg : ∀ z', 1 ≤ gain z')
    (hα : ∀ z', 1 / gain z' ≤ 1 - α z' ∧ 1 - α z' ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1) (hanch : Anchored q lo hi α Y)
    (ℓ : Z' → ℕ) (T : ℕ) :
    let good := settled q gain lo hi ℓ T
    1 - ∑ z', (1 / 2) ^ ℓ z' ≤ ∑ h ∈ good, law (fun t h₀ => Y t h₀ (average q gain t h₀)) T h ∧
    ∀ h ∈ good, ∀ err : Z' → ℚ, (∀ z', 0 ≤ err z') →
      (∀ z', gain z' ^ 2 * ((1 + harmonic (asked (one q) z' T h)) / 4 + 2 * ℓ z') ≤
        (asked (one q) z' T h + 1) * err z' ^ 2) →
      ∃ v : Z → ℚ, C.Allows v ∧
        ∀ z, |fiberAvg π w' (estimate q gain T h) z - v z| ≤ ε_ret + fiberAvg π w' err z := by
  intro good
  obtain ⟨hprob, hgood⟩ := rare_questions_without_grid hg hα hv hY hanch ℓ T
  refine ⟨hprob, fun h hh err herr hlarge => ?_⟩
  have hnear : ∀ z', ∃ v, (lo z' ≤ v ∧ v ≤ hi z') ∧ |estimate q gain T h z' - v| ≤ err z' :=
    fun z' => by
      obtain ⟨v, hv, hd⟩ := exists_nearest (hbox z') (estimate q gain T h z')
      refine ⟨v, hv, hd.le.trans ?_⟩
      have hn : (0 : ℚ) < asked (one q) z' T h + 1 := by positivity
      exact abs_le_of_sq_le_sq' (le_of_mul_le_mul_left
        ((hgood h hh z').1.trans (hlarge z')) hn) (herr z') |>.2
  choose v' hv' hclose using hnear
  obtain ⟨v, hvC, hb⟩ := hcert.binds v' (hcone v' hv')
  refine ⟨v, hvC, fun z => ?_⟩
  have hpos : 0 < ∑ x ∈ Finset.univ.filter (fun x => π x = z), w' x := by
    rw [hcert.conserves z]
    exact hcert.weight_pos z
  have havg : |fiberAvg π w' (estimate q gain T h) z - fiberAvg π w' v' z| ≤
      fiberAvg π w' err z := by
    unfold fiberAvg
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ => ?_)) hpos.le
    rw [← mul_sub, abs_mul, abs_of_nonneg (hcert.weight_nonneg x)]
    exact mul_le_mul_of_nonneg_left (hclose x) (hcert.weight_nonneg x)
  linarith [abs_sub_le (fiberAvg π w' (estimate q gain T h) z) (fiberAvg π w' v' z) (v z), hb z]

end Split

end Rati.Values.RunningAverage
