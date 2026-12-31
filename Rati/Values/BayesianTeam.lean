/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.SharpNoise
import Rati.Learning.Minimax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A Team That Bets by Bayes' Rule

Several forecasting methods work together. Each holds some wealth, and the team forecasts by the
average of their forecasts, weighted by wealth. After an answer, the wealth of a method is
multiplied by the chance it gave to that answer, relative to the chance that the team gave to it.
Then a small share of all wealth is handed out again. The methods can be anything that computes a
chance from the earlier answers, and they may join over time.

## Results

* **`info_blend_le`**: over every stretch of rounds, the answers carry against the team's forecast
  at most the information they carry against any one member, plus the logarithm of one over the
  member's starting wealth times the prior chance of the date at which the stretch starts.
* **`blend_error_le`**: so while the chances are the forecasts of some member, the expected squared
  errors add up to at most half that logarithm. **`blend_error_le_near`** covers members that are
  only nearly right.
* **`log_slowly_le`**: with the prior `slowly`, naming the date `n` costs `log n` and a doubly
  logarithmic term. The share `1 / (n + 2) ^ 2` of `TrackerMarket` costs twice `log n`.
* **`everyone_error_le`**: one team keeps up with every method on an infinite list. Whenever one of
  them becomes right, at round `m` say, this costs about `log m / 2`, plus a constant that depends
  on the method.

`NoticingCost` shows that the factor `1 / 2` cannot be improved.

## What is not covered

* The chances may depend on the earlier answers, but not on the forecast. `TrackerMarket` allows
  forecasts that influence the answers.
* A member that is not exactly right is charged its squared error divided by the variance of its
  forecast. That is a lot when it forecasts nearly `0` or `1`, and there is no bound at all if it
  excludes an answer that then comes.
* The bounds are on expected errors. There is no statement with high probability.
-/

namespace Rati.Values.NoticingCost

open scoped BigOperators
open Rati.LogicalInduction.BanditDefensiveLI Rati.Values.RareQuestions

/-! ## §1. Information in one answer -/

section Information

/-- The information that one answer carries against the chance `b` when a yes has chance `a`, in
natural units: the relative entropy of the two chances. -/
noncomputable def info (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

theorem info_self (a : ℝ) : info a a = 0 := by
  have h : ∀ x : ℝ, x * Real.log (x / x) = 0 := fun x => by
    rcases eq_or_ne x 0 with h | h
    · rw [h, zero_mul]
    · rw [div_self h, Real.log_one, mul_zero]
  rw [info, h, h, add_zero]

/-- Pinsker's inequality: an answer carries at least twice the squared difference. -/
theorem two_sq_le_info {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h0 : b = 0 → a = 0) (h1 : b = 1 → a = 1) : 2 * (a - b) ^ 2 ≤ info a b :=
  Rati.Learning.binary_pinsker_ineq ha.1 ha.2 hb.1 hb.2 (fun h h' => h (h0 h'))
    fun h h' => h (by linarith [h1 (by linarith)])

private theorem mul_log_div_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (a / b) ≤ a * (a / b - 1) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h hb)) ha

/-- An answer carries at most the squared difference over the variance. -/
theorem info_le {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 < b ∧ b < 1) :
    info a b ≤ (a - b) ^ 2 / (b * (1 - b)) := by
  have hb1 : 0 < 1 - b := by linarith [hb.2]
  have h1 := mul_log_div_le ha.1 hb.1
  have h2 := mul_log_div_le (by linarith [ha.2] : 0 ≤ 1 - a) hb1
  have h3 : a * (a / b - 1) + (1 - a) * ((1 - a) / (1 - b) - 1) =
      (a - b) ^ 2 / (b * (1 - b)) := by
    have := hb.1.ne'
    have := hb1.ne'
    field_simp
    ring
  rw [info]
  linarith

private theorem mul_log_shift {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hp : 0 < p) :
    a * Real.log (a / p) - a * (b / p - 1) ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    simp
  · have h1 : Real.log (a / p) = Real.log (a / b) + Real.log (b / p) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb hp)) ha
    rw [h1]
    linarith

/-- The information is convex in the second chance, so it lies above its tangent at `p`. -/
theorem info_tangent {a b p : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 < b ∧ b < 1)
    (hp : 0 < p ∧ p < 1) : info a p - (a - p) * (b - p) / (p * (1 - p)) ≤ info a b := by
  have hb1 : 0 < 1 - b := by linarith [hb.2]
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have h1 := mul_log_shift ha.1 hb.1 hp.1
  have h2 := mul_log_shift (by linarith [ha.2] : 0 ≤ 1 - a) hb1 hp1
  have h3 : a * (b / p - 1) + (1 - a) * ((1 - b) / (1 - p) - 1) =
      (a - p) * (b - p) / (p * (1 - p)) := by
    have := hp.1.ne'
    have := hp1.ne'
    field_simp
    ring
  rw [info, info]
  linarith

/-- Around `1 / 2` the bound of `two_sq_le_info` is nearly exact. -/
theorem info_half_le {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) :
    info (1 / 2 + x) (1 / 2) ≤ 2 * x ^ 2 * ((1 + 4 * x ^ 2) / (1 - 4 * x ^ 2)) := by
  have hm : 0 < 1 - 2 * x := by linarith
  have hq : 0 < 1 - 4 * x ^ 2 := by nlinarith
  have h2 : info (1 / 2 + x) (1 / 2) =
      (Real.log (1 - 4 * x ^ 2) + 2 * x * Real.log ((1 + 2 * x) / (1 - 2 * x))) / 2 := by
    rw [info, show (1 / 2 + x) / (1 / 2) = 1 + 2 * x by ring,
      show (1 - (1 / 2 + x)) / (1 - 1 / 2) = 1 - 2 * x by ring,
      show 1 - 4 * x ^ 2 = (1 + 2 * x) * (1 - 2 * x) by ring,
      Real.log_mul (by positivity) hm.ne', Real.log_div (by positivity) hm.ne']
    ring
  have h3 : Real.log (1 - 4 * x ^ 2) ≤ -(4 * x ^ 2) := by
    linarith [Real.log_le_sub_one_of_pos hq]
  have h4 : Real.log ((1 + 2 * x) / (1 - 2 * x)) ≤ 4 * x / (1 - 4 * x ^ 2) := by
    have hz : 0 < (1 + 2 * x) / (1 - 2 * x) := by positivity
    have hz1 : 1 ≤ (1 + 2 * x) / (1 - 2 * x) := (one_le_div hm).mpr (by linarith)
    have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg hz1)
    rw [Real.sinh_log hz] at h
    refine h.trans (le_of_eq ?_)
    rw [show 1 - 4 * x ^ 2 = (1 + 2 * x) * (1 - 2 * x) by ring]
    field_simp
    ring
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 2 * x)
  rw [h2]
  have h6 : (-(4 * x ^ 2) + 2 * x * (4 * x / (1 - 4 * x ^ 2))) / 2 =
      2 * x ^ 2 * ((1 + 4 * x ^ 2) / (1 - 4 * x ^ 2)) := by
    field_simp
    ring
  linarith

end Information

/-! ## §2. Betting by Bayes' rule -/

section Team

/-- Expected squared error of the forecast `f` at round `t`, when `r` gives the chances. -/
noncomputable def errorAt (r : (t : ℕ) → (Fin t → Bool) → ℚ) (f : (t : ℕ) → (Fin t → Bool) → ℝ)
    (t : ℕ) : ℝ :=
  ∑ h, (law r t h : ℝ) * (f t h - r t h) ^ 2

/-- The chance a forecast `x` gave to the answer `b`. -/
def odds (x : ℚ) (b : Bool) : ℚ := if b then x else 1 - x

/-- Forecasting methods that work together. Method `j` starts with the wealth `weight j`, and
methods may join over time: `members t` are those present at round `t`. `late n` is the prior chance
that a stretch worth following starts at round `n` or later. -/
structure Team (J : Type*) where
  /-- The forecast of each method, given the answers so far. -/
  method : J → (t : ℕ) → (Fin t → Bool) → ℚ
  method_in_unit : ∀ j t h₀, 0 ≤ method j t h₀ ∧ method j t h₀ ≤ 1
  /-- Starting wealth of each method. -/
  weight : J → ℚ
  weight_pos : ∀ j, 0 < weight j
  /-- Methods present at each round. -/
  members : ℕ → Finset J
  members_mono : Monotone members
  weight_sum_le : ∀ t, ∑ j ∈ members t, weight j ≤ 1
  /-- Prior chance of a start at a round or later. -/
  late : ℕ → ℚ
  late_zero : late 0 = 1
  late_anti : StrictAnti late
  late_nonneg : ∀ n, 0 ≤ late n

namespace Team

variable {J : Type*} [DecidableEq J] (A : Team J)

/-- Prior chance that a stretch starts at round `n`. -/
def start (n : ℕ) : ℚ := A.late n - A.late (n + 1)

/-- The share of all wealth handed out again after round `n`. -/
def share (n : ℕ) : ℚ := A.start (n + 1) / (1 - A.late (n + 2))

/-- Wealth of the methods. After each answer the wealth of a method is multiplied by the chance it
gave to that answer, relative to the chance that the forecast gave to it. The forecast is the
average of the methods, weighted by wealth. Then a share of all wealth is handed out again in
proportion to the starting wealths. If the forecast excluded the answer that came, then every member
excluded it, and only the share is left. -/
def wealth : (t : ℕ) → (Fin t → Bool) → J → ℚ
  | 0, _ => fun j => if j ∈ A.members 0 then A.weight j else 0
  | t + 1, h =>
    let W := wealth t (Fin.init h)
    let F := (∑ j ∈ A.members t, W j * A.method j t (Fin.init h)) / ∑ j ∈ A.members t, W j
    fun j => (1 - A.share t) * (W j * (odds (A.method j t (Fin.init h)) (h (Fin.last t)) /
      odds F (h (Fin.last t)))) + if j ∈ A.members (t + 1) then A.share t * A.weight j else 0

/-- The forecast of the team: the average of its members' forecasts, weighted by wealth. -/
def blend (t : ℕ) (h : Fin t → Bool) : ℚ :=
  (∑ j ∈ A.members t, A.wealth t h j * A.method j t h) / ∑ j ∈ A.members t, A.wealth t h j

omit [DecidableEq J] in
theorem start_pos (n : ℕ) : 0 < A.start n := sub_pos.mpr (A.late_anti (Nat.lt_succ_self n))

omit [DecidableEq J] in
theorem late_lt_one (n : ℕ) : A.late (n + 1) < 1 := by
  rw [← A.late_zero]
  exact A.late_anti (Nat.succ_pos n)

omit [DecidableEq J] in
theorem share_pos (n : ℕ) : 0 < A.share n :=
  div_pos (A.start_pos _) (sub_pos.mpr (A.late_lt_one (n + 1)))

omit [DecidableEq J] in
theorem share_lt_one (n : ℕ) : A.share n < 1 := by
  rw [share, div_lt_one (sub_pos.mpr (A.late_lt_one (n + 1))), start]
  linarith [A.late_lt_one n]

omit [DecidableEq J] in
private theorem share_mul (n : ℕ) :
    A.share n * (1 - A.late (n + 2)) = A.late (n + 1) - A.late (n + 2) := by
  rw [share, div_mul_cancel₀ _ (sub_pos.mpr (A.late_lt_one (n + 1))).ne']
  rfl

theorem wealth_snoc (t : ℕ) (h₀ : Fin t → Bool) (b : Bool) (j : J) :
    A.wealth (t + 1) (Fin.snoc h₀ b) j = (1 - A.share t) *
      (A.wealth t h₀ j * (odds (A.method j t h₀) b / odds (A.blend t h₀) b)) +
        if j ∈ A.members (t + 1) then A.share t * A.weight j else 0 := by
  conv_lhs => unfold wealth
  simp only [Fin.init_snoc, Fin.snoc_last]
  rfl

private theorem wealth_zero (h : Fin 0 → Bool) (j : J) :
    A.wealth 0 h j = if j ∈ A.members 0 then A.weight j else 0 := rfl

private theorem mul_le_one {a b : ℚ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by rwa [one_mul])

private theorem odds_nonneg {x : ℚ} (hx : 0 ≤ x ∧ x ≤ 1) (b : Bool) : 0 ≤ odds x b := by
  rw [odds]
  split_ifs <;> linarith [hx.1, hx.2]

omit [DecidableEq J] in
private theorem average_in_unit {s : Finset J} {W y : J → ℚ} (hW : ∀ j, 0 ≤ W j)
    (hy : ∀ j, 0 ≤ y j ∧ y j ≤ 1) :
    0 ≤ (∑ j ∈ s, W j * y j) / ∑ j ∈ s, W j ∧ (∑ j ∈ s, W j * y j) / ∑ j ∈ s, W j ≤ 1 := by
  have h0 := Finset.sum_nonneg fun j (_ : j ∈ s) => hW j
  exact ⟨div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hW j) (hy j).1) h0,
    div_le_one_of_le₀ (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hW j) (hy j).2) h0⟩

theorem wealth_nonneg (t : ℕ) (h : Fin t → Bool) (j : J) : 0 ≤ A.wealth t h j := by
  induction t generalizing j with
  | zero =>
    rw [wealth_zero]
    split_ifs
    exacts [(A.weight_pos j).le, le_rfl]
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [wealth_snoc]
    refine add_nonneg (mul_nonneg (by linarith [A.share_lt_one t]) (mul_nonneg (ih h₀ j)
      (div_nonneg (odds_nonneg (A.method_in_unit j t h₀) b)
        (odds_nonneg (average_in_unit (ih h₀) fun j => A.method_in_unit j t h₀) b)))) ?_
    split_ifs
    exacts [mul_nonneg (A.share_pos t).le (A.weight_pos j).le, le_rfl]

theorem blend_in_unit (t : ℕ) (h : Fin t → Bool) : 0 ≤ A.blend t h ∧ A.blend t h ≤ 1 :=
  average_in_unit (A.wealth_nonneg t h) fun j => A.method_in_unit j t h

private theorem wealth_of_not_member (t : ℕ) (h : Fin t → Bool) {j : J} (hj : j ∉ A.members t) :
    A.wealth t h j = 0 := by
  induction t with
  | zero => rw [wealth_zero, ite_eq_right hj]
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [wealth_snoc, ih h₀ fun h => hj (A.members_mono (Nat.le_succ t) h), ite_eq_right hj]
    ring

/-- All members together never hold more than `1`. -/
theorem wealth_sum_le (t : ℕ) (h : Fin t → Bool) : ∑ j ∈ A.members t, A.wealth t h j ≤ 1 := by
  induction t with
  | zero =>
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (A.weight_sum_le 0)
    rw [wealth_zero, ite_eq_left hj]
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    have h0 := Finset.sum_nonneg fun j (_ : j ∈ A.members t) => A.wealth_nonneg t h₀ j
    -- The bets only move wealth around.
    have h1 : ∑ j ∈ A.members t, A.wealth t h₀ j * odds (A.method j t h₀) b =
        (∑ j ∈ A.members t, A.wealth t h₀ j) * odds (A.blend t h₀) b := by
      rcases h0.eq_or_lt with h2 | h2
      · rw [← h2, zero_mul]
        exact Finset.sum_eq_zero fun j hj => by
          rw [(Finset.sum_eq_zero_iff_of_nonneg fun j _ => A.wealth_nonneg t h₀ j).mp h2.symm j hj,
            zero_mul]
      · have h3 : (∑ j ∈ A.members t, A.wealth t h₀ j) * A.blend t h₀ =
            ∑ j ∈ A.members t, A.wealth t h₀ j * A.method j t h₀ := by
          rw [blend, mul_div_cancel₀ _ h2.ne']
        cases b
        · simp only [odds, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, h3,
            Finset.sum_sub_distrib]
        · simp only [odds, ↓reduceIte, h3]
    have h4 : ∑ j ∈ A.members t, A.wealth t h₀ j * (odds (A.method j t h₀) b /
        odds (A.blend t h₀) b) ≤ 1 := by
      simp only [← mul_div_assoc]
      rw [← Finset.sum_div, h1, mul_div_assoc]
      exact mul_le_one (ih h₀) (div_nonneg (odds_nonneg (A.blend_in_unit t h₀) b)
        (odds_nonneg (A.blend_in_unit t h₀) b)) (div_self_le_one _)
    have h5 : ∑ j ∈ A.members (t + 1), A.wealth t h₀ j * (odds (A.method j t h₀) b /
        odds (A.blend t h₀) b) = ∑ j ∈ A.members t, A.wealth t h₀ j *
          (odds (A.method j t h₀) b / odds (A.blend t h₀) b) :=
      (Finset.sum_subset (A.members_mono (Nat.le_succ t)) fun j _ hj => by
        rw [A.wealth_of_not_member t h₀ hj, zero_mul]).symm
    have h6 : ∑ j ∈ A.members (t + 1), A.wealth (t + 1) (Fin.snoc h₀ b) j =
        (1 - A.share t) * ∑ j ∈ A.members t, A.wealth t h₀ j *
          (odds (A.method j t h₀) b / odds (A.blend t h₀) b) +
            A.share t * ∑ j ∈ A.members (t + 1), A.weight j := by
      rw [← h5, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => by rw [wealth_snoc, ite_eq_left hj]
    rw [h6]
    nlinarith [A.share_pos t, A.share_lt_one t, A.weight_sum_le (t + 1),
      mul_le_mul_of_nonneg_left h4 (by linarith [A.share_lt_one t] : 0 ≤ 1 - A.share t),
      mul_le_mul_of_nonneg_left (A.weight_sum_le (t + 1)) (A.share_pos t).le]

/-- What method `j` holds for stretches that have started by round `t`. -/
private def fund (j : J) (t : ℕ) (h : Fin t → Bool) : ℚ := A.wealth t h j * (1 - A.late (t + 1))

private theorem fund_snoc (t : ℕ) (h₀ : Fin t → Bool) (b : Bool) {j : J}
    (hj : j ∈ A.members (t + 1)) : A.fund j (t + 1) (Fin.snoc h₀ b) =
      A.fund j t h₀ * (odds (A.method j t h₀) b / odds (A.blend t h₀) b) +
        A.weight j * A.start (t + 1) := by
  have h1 := A.share_mul t
  rw [fund, fund, wealth_snoc, ite_eq_left hj, start]
  linear_combination (A.weight j - A.wealth t h₀ j * (odds (A.method j t h₀) b /
    odds (A.blend t h₀) b)) * h1

/-- A stretch that starts at round `t` finds the wealth set aside for it. -/
private theorem le_fund {j : J} {t : ℕ} (hj : j ∈ A.members t) (h : Fin t → Bool) :
    A.weight j * A.start t ≤ A.fund j t h := by
  cases t with
  | zero => rw [fund, wealth_zero, ite_eq_left hj, start, A.late_zero]
  | succ t =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [fund_snoc _ _ _ _ hj]
    refine le_add_of_nonneg_left (mul_nonneg (mul_nonneg (A.wealth_nonneg t h₀ j) ?_)
      (div_nonneg (odds_nonneg (A.method_in_unit j t h₀) b)
        (odds_nonneg (A.blend_in_unit t h₀) b)))
    linarith [A.late_lt_one t]

private theorem fund_pos {j : J} {t : ℕ} (hj : j ∈ A.members t) (h : Fin t → Bool) :
    0 < A.fund j t h :=
  (mul_pos (A.weight_pos j) (A.start_pos t)).trans_le (A.le_fund hj h)

theorem wealth_pos {j : J} {t : ℕ} (hj : j ∈ A.members t) (h : Fin t → Bool) :
    0 < A.wealth t h j :=
  pos_of_mul_pos_left (A.fund_pos hj h) (by linarith [A.late_lt_one t])

private theorem fund_le_one {j : J} {t : ℕ} (hj : j ∈ A.members t) (h : Fin t → Bool) :
    A.fund j t h ≤ 1 := by
  have h1 := (Finset.single_le_sum (fun j _ => A.wealth_nonneg t h j) hj).trans
    (A.wealth_sum_le t h)
  exact mul_le_one h1 (by linarith [A.late_lt_one t]) (by linarith [A.late_nonneg (t + 1)])

/-- The forecast excludes an answer only if every member does. -/
theorem blend_strict {j : J} {t : ℕ} (hj : j ∈ A.members t) (h : Fin t → Bool) :
    (0 < A.method j t h → 0 < A.blend t h) ∧ (A.method j t h < 1 → A.blend t h < 1) := by
  have hW := A.wealth_nonneg t h
  have hx := fun i => A.method_in_unit i t h
  have hsum : 0 < ∑ j ∈ A.members t, A.wealth t h j :=
    Finset.sum_pos' (fun i _ => hW i) ⟨j, hj, A.wealth_pos hj h⟩
  refine ⟨fun h0 => div_pos (Finset.sum_pos' (fun i _ => mul_nonneg (hW i) (hx i).1)
    ⟨j, hj, mul_pos (A.wealth_pos hj h) h0⟩) hsum, fun h1 => ?_⟩
  rw [blend, div_lt_one hsum]
  exact Finset.sum_lt_sum (fun i _ => mul_le_of_le_one_right (hW i) (hx i).2)
    ⟨j, hj, mul_lt_of_lt_one_right (A.wealth_pos hj h) h1⟩

end Team

/-- Expected information that the answer of round `t` carries against the forecast `f`, when `r`
gives the chances. -/
noncomputable def infoAt (r : (t : ℕ) → (Fin t → Bool) → ℚ) (f : (t : ℕ) → (Fin t → Bool) → ℝ)
    (t : ℕ) : ℝ :=
  ∑ h, (law r t h : ℝ) * info (r t h) (f t h)

/-- What one answer does to a fund, on a logarithmic scale. -/
private theorem log_fund_ge {V V' v x F : ℝ} (hV : 0 < V) (hv : 0 ≤ v) (hx : 0 < v → 0 < x)
    (hF : 0 < v → 0 < F) (h : V * (x / F) ≤ V') :
    v * (Real.log V + Real.log (v / F) - Real.log (v / x)) ≤ v * Real.log V' := by
  rcases hv.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · have hx0 := hx h0
    have hF0 := hF h0
    refine mul_le_mul_of_nonneg_left ?_ hv
    refine le_trans (le_of_eq ?_) (Real.log_le_log (by positivity) h)
    rw [Real.log_mul hV.ne' (by positivity), Real.log_div h0.ne' hF0.ne',
      Real.log_div h0.ne' hx0.ne', Real.log_div hx0.ne' hF0.ne']
    ring

variable {J : Type*} [DecidableEq J]

/-- **The Team Learns as Fast as Its Best Member**: take any stretch of rounds, from `m` to `T`, and
any method `j` that is a member at its start. Over the stretch, the answers carry against the
team's forecast at most the information that they carry against method `j`, plus the logarithm of
one over `weight j * start m`. Nothing is assumed about what happened before the stretch. The
method may not exclude an answer that can come. -/
theorem info_blend_le (A : Team J) {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) {j : J} {m T : ℕ} (hj : j ∈ A.members m) (hmT : m ≤ T)
    (hac : ∀ t h₀, m ≤ t → t < T →
      (A.method j t h₀ = 0 → r t h₀ = 0) ∧ (A.method j t h₀ = 1 → r t h₀ = 1)) :
    ∑ t ∈ Finset.Ico m T, infoAt r (fun t h => A.blend t h) t ≤
      Real.log (1 / (A.weight j * A.start m)) +
        ∑ t ∈ Finset.Ico m T, infoAt r (fun t h => A.method j t h) t := by
  have key : ∀ n, m + n ≤ T → ∑ t ∈ Finset.Ico m (m + n), infoAt r (fun t h => A.blend t h) t ≤
      Real.log (1 / (A.weight j * A.start m)) +
        ∑ t ∈ Finset.Ico m (m + n), infoAt r (fun t h => A.method j t h) t +
          ∑ h, (law r (m + n) h : ℝ) * Real.log (A.fund j (m + n) h) := fun n => by
    induction n with
    | zero =>
      intro _
      have hpos : (0 : ℝ) < A.weight j * A.start m := by
        exact_mod_cast mul_pos (A.weight_pos j) (A.start_pos m)
      have h1 : Real.log (A.weight j * A.start m) ≤
          ∑ h, (law r m h : ℝ) * Real.log (A.fund j m h) := by
        rw [← one_mul (Real.log (A.weight j * A.start m)), ← law_sum_one_real r m, Finset.sum_mul]
        refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
          (Real.log_le_log hpos (by exact_mod_cast A.le_fund hj h))
            (by exact_mod_cast law_nonneg hr m h)
      have h2 : Real.log (A.weight j * A.start m) ≤
          ∑ h, (law r (m + 0) h : ℝ) * Real.log (A.fund j (m + 0) h) := h1
      rw [add_zero, Finset.Ico_self, Finset.sum_empty, Finset.sum_empty, one_div, Real.log_inv]
      linarith
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
        sum_law_succ_real]
      set t := m + n with ht
      have hjt : j ∈ A.members t := A.members_mono (by omega) hj
      have h2 : ∑ h, (law r t h : ℝ) * Real.log (A.fund j t h) +
          infoAt r (fun t h => A.blend t h) t - infoAt r (fun t h => A.method j t h) t ≤
            ∑ h₀, (law r t h₀ : ℝ) * (r t h₀ * Real.log (A.fund j (t + 1) (Fin.snoc h₀ true)) +
              (1 - r t h₀) * Real.log (A.fund j (t + 1) (Fin.snoc h₀ false))) := by
        rw [infoAt, infoAt, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun h₀ _ => ?_
        rw [← mul_add, ← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast law_nonneg hr t h₀)
        have hstep : ∀ b, (A.fund j t h₀ : ℝ) *
            ((odds (A.method j t h₀) b : ℝ) / (odds (A.blend t h₀) b : ℝ)) ≤
              A.fund j (t + 1) (Fin.snoc h₀ b) := fun b => by
          rw [A.fund_snoc t h₀ b (A.members_mono (Nat.le_succ t) hjt)]
          push_cast
          have h3 : (0 : ℝ) ≤ A.weight j * A.start (t + 1) := by
            exact_mod_cast (mul_pos (A.weight_pos j) (A.start_pos (t + 1))).le
          linarith
        have hyes := hstep true
        have hno := hstep false
        simp only [odds, ↓reduceIte, Bool.false_eq_true, Rat.cast_sub, Rat.cast_one] at hyes hno
        have hV : (0 : ℝ) < A.fund j t h₀ := by exact_mod_cast A.fund_pos hjt h₀
        have hstrict := A.blend_strict hjt h₀
        have hx := A.method_in_unit j t h₀
        have hac' := hac t h₀ (by omega) (by omega)
        have hx0 : 0 < r t h₀ → 0 < A.method j t h₀ := fun h => hx.1.lt_of_ne' fun h' =>
          h.ne' (hac'.1 h')
        have hx1 : 0 < 1 - r t h₀ → A.method j t h₀ < 1 := fun h => hx.2.lt_of_ne fun h' => by
          linarith [hac'.2 h']
        have h4 := log_fund_ge hV (by exact_mod_cast (hr t h₀).1) (v := (r t h₀ : ℝ))
          (fun h => by exact_mod_cast hx0 (by exact_mod_cast h))
          (fun h => by exact_mod_cast hstrict.1 (hx0 (by exact_mod_cast h))) hyes
        have h5 := log_fund_ge hV (by exact_mod_cast sub_nonneg.mpr (hr t h₀).2)
          (v := 1 - (r t h₀ : ℝ))
          (fun h => by exact_mod_cast sub_pos.mpr (hx1 (by exact_mod_cast h)))
          (fun h => by exact_mod_cast sub_pos.mpr (hstrict.2 (hx1 (by exact_mod_cast h)))) hno
        rw [info, info]
        linarith
      linarith
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmT
  refine (key n le_rfl).trans (add_le_of_nonpos_right (Finset.sum_nonpos fun h _ => ?_))
  have hjT := A.members_mono hmT hj
  exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast law_nonneg hr _ h)
    (Real.log_nonpos (by exact_mod_cast (A.fund_pos hjT h).le)
      (by exact_mod_cast A.fund_le_one hjT h))

/-- If the chances are the forecasts of member `j` during the stretch, only the price for naming the
member and the date remains. -/
theorem info_blend_le_right (A : Team J) {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) {j : J} {m T : ℕ} (hj : j ∈ A.members m) (hmT : m ≤ T)
    (hright : ∀ t h₀, m ≤ t → t < T → r t h₀ = A.method j t h₀) :
    ∑ t ∈ Finset.Ico m T, infoAt r (fun t h => A.blend t h) t ≤
      Real.log (1 / (A.weight j * A.start m)) := by
  refine (info_blend_le A hr hj hmT fun t h₀ h1 h2 => by
    rw [hright t h₀ h1 h2]
    exact ⟨id, id⟩).trans (le_of_eq ?_)
  rw [Finset.sum_eq_zero fun t ht => ?_, add_zero]
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
  exact Finset.sum_eq_zero fun h _ => by rw [hright t h h1 h2, info_self, mul_zero]

private theorem half_info {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h0 : b = 0 → a = 0) (h1 : b = 1 → a = 1) : (b - a) ^ 2 ≤ 1 / 2 * info a b := by
  have := two_sq_le_info ha hb h0 h1
  rw [← neg_sub, neg_sq]
  linarith

private theorem cast_unit {x : ℚ} (hx : 0 ≤ x ∧ x ≤ 1) : (0 : ℝ) ≤ x ∧ (x : ℝ) ≤ 1 := by
  exact_mod_cast hx

private theorem cast_strict {x : ℚ} (hx : 0 < x ∧ x < 1) : (0 : ℝ) < x ∧ (x : ℝ) < 1 := by
  exact_mod_cast hx

/-- The same for squared errors, with half the price. -/
theorem blend_error_le_info (A : Team J) {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) {j : J} {m T : ℕ} (hj : j ∈ A.members m) (hmT : m ≤ T)
    (hac : ∀ t h₀, m ≤ t → t < T →
      (A.method j t h₀ = 0 → r t h₀ = 0) ∧ (A.method j t h₀ = 1 → r t h₀ = 1)) :
    ∑ t ∈ Finset.Ico m T, errorAt r (fun t h => A.blend t h) t ≤
      1 / 2 * Real.log (1 / (A.weight j * A.start m)) +
        1 / 2 * ∑ t ∈ Finset.Ico m T, infoAt r (fun t h => A.method j t h) t := by
  rw [← mul_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (info_blend_le A hr hj hmT hac) (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  obtain ⟨hmt, htT⟩ := Finset.mem_Ico.mp ht
  rw [errorAt, infoAt, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast law_nonneg hr t h)
  have hstrict := A.blend_strict (A.members_mono hmt hj) h
  have hx := A.method_in_unit j t h
  refine half_info (cast_unit (hr t h)) (cast_unit (A.blend_in_unit t h)) (fun h0 => ?_)
    fun h1 => ?_
  · have h0' : A.blend t h = 0 := by exact_mod_cast h0
    exact_mod_cast (hac t h hmt htT).1 (hx.1.antisymm' (not_lt.mp fun h' =>
      (hstrict.1 h').ne' h0'))
  · have h1' : A.blend t h = 1 := by exact_mod_cast h1
    exact_mod_cast (hac t h hmt htT).2 (hx.2.antisymm (not_lt.mp fun h' =>
      (hstrict.2 h').ne h1'))

/-- **Half a Logarithm for a Date**: if during a stretch of rounds, from `m` to `T`, the chances are
the forecasts of some member `j`, then the expected squared errors of the team over the stretch add
up to at most half the logarithm of one over `weight j * start m`. The same team achieves this for
all stretches and members, and nothing is assumed about the rounds before the stretch. -/
theorem blend_error_le (A : Team J) {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) {j : J} {m T : ℕ} (hj : j ∈ A.members m) (hmT : m ≤ T)
    (hright : ∀ t h₀, m ≤ t → t < T → r t h₀ = A.method j t h₀) :
    ∑ t ∈ Finset.Ico m T, errorAt r (fun t h => A.blend t h) t ≤
      1 / 2 * Real.log (1 / (A.weight j * A.start m)) := by
  refine (blend_error_le_info A hr hj hmT fun t h₀ h1 h2 => by
    rw [hright t h₀ h1 h2]
    exact ⟨id, id⟩).trans (le_of_eq ?_)
  rw [Finset.sum_eq_zero fun t ht => ?_, mul_zero, add_zero]
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
  exact Finset.sum_eq_zero fun h _ => by rw [hright t h h1 h2, info_self, mul_zero]

/-- **Members That Are Only Nearly Right**: the chances may differ from the forecasts of member `j`,
as long as these stay strictly between `0` and `1`. This adds half the expected squared differences,
each divided by the variance of the member's forecast. The price of the date stays the same. -/
theorem blend_error_le_near (A : Team J) {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) {j : J} {m T : ℕ} (hj : j ∈ A.members m) (hmT : m ≤ T)
    (hin : ∀ t h₀, m ≤ t → t < T → 0 < A.method j t h₀ ∧ A.method j t h₀ < 1) :
    ∑ t ∈ Finset.Ico m T, errorAt r (fun t h => A.blend t h) t ≤
      1 / 2 * Real.log (1 / (A.weight j * A.start m)) +
        1 / 2 * ∑ t ∈ Finset.Ico m T, ∑ h, (law r t h : ℝ) *
          (((r t h : ℝ) - A.method j t h) ^ 2 / (A.method j t h * (1 - A.method j t h))) := by
  refine (blend_error_le_info A hr hj hmT fun t h₀ h1 h2 =>
    ⟨fun h => absurd h (hin t h₀ h1 h2).1.ne', fun h => absurd h (hin t h₀ h1 h2).2.ne⟩).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_)
    (by norm_num))
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
  exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
    (info_le (cast_unit (hr t h)) (cast_strict (hin t h h1 h2)))
      (by exact_mod_cast law_nonneg hr t h)

end Team

/-! ## §3. A prior that names dates cheaply -/

section Dates

/-- A prior chance of `1 / (1 + (1 + 1 / 2 + ⋯ + 1 / n))` that a stretch starts at round `n` or
later. It falls so slowly that late dates stay cheap. -/
def slowly (n : ℕ) : ℚ := 1 / (1 + harmonic n)

/-- Logarithm of the round number, plus twice the logarithm of that. -/
noncomputable def dateCost (n : ℕ) : ℝ := Real.log (n + 1) + 2 * Real.log (2 + Real.log (n + 1))

private theorem one_le_slow (n : ℕ) : 1 ≤ 1 + harmonic n := by
  have : 0 ≤ harmonic n := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem slowly_zero : slowly 0 = 1 := by simp [slowly]

theorem slowly_anti : StrictAnti slowly := strictAnti_nat_of_succ_lt fun n => by
  have h := one_le_slow n
  rw [slowly, slowly, harmonic_succ]
  refine one_div_lt_one_div_of_lt (by linarith) ?_
  have : (0 : ℚ) < ((n + 1 : ℕ) : ℚ)⁻¹ := by positivity
  linarith

theorem slowly_nonneg (n : ℕ) : 0 ≤ slowly n :=
  div_nonneg zero_le_one (by linarith [one_le_slow n])

theorem dateCost_nonneg (n : ℕ) : 0 ≤ dateCost n := by
  have h : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  have := Real.log_nonneg (by linarith : 1 ≤ 2 + Real.log ((n : ℝ) + 1))
  rw [dateCost]
  positivity

/-- Naming the date `n` costs `log n`, up to a doubly logarithmic term. -/
theorem log_slowly_le (n : ℕ) :
    Real.log (1 / ((slowly n : ℝ) - slowly (n + 1))) ≤ dateCost n := by
  have h0 : (1 : ℝ) ≤ 1 + (harmonic n : ℝ) := by exact_mod_cast one_le_slow n
  have hsucc : (harmonic (n + 1) : ℝ) = harmonic n + 1 / (n + 1) := by
    rw [harmonic_succ]
    push_cast
    rw [one_div]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 / ((slowly n : ℝ) - slowly (n + 1)) =
      (n + 1) * ((1 + harmonic n) * (1 + harmonic (n + 1))) := by
    rw [slowly, slowly]
    push_cast
    rw [hsucc]
    have h2 : (0 : ℝ) < 1 + harmonic n := by linarith
    have h3 : (0 : ℝ) < 1 + (harmonic n + 1 / (n + 1)) := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [div_sub_div _ _ h2.ne' h3.ne', one_div_div]
    field_simp
    ring
  have h4 := harmonic_le_one_add_log (n + 1)
  push_cast at h4
  have h5 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h6 : (0 : ℝ) ≤ 1 + (harmonic (n + 1) : ℝ) := by linarith
  have h7 : (1 + harmonic n : ℝ) * (1 + harmonic (n + 1)) ≤ (2 + Real.log (n + 1)) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) h6 (by linarith)
  have h8 : (0 : ℝ) < 2 + Real.log (n + 1) := by linarith
  rw [h1, dateCost]
  calc _ ≤ Real.log ((n + 1) * (2 + Real.log (n + 1)) ^ 2) :=
        Real.log_le_log (mul_pos hn (mul_pos (by linarith) (by linarith)))
          (mul_le_mul_of_nonneg_left h7 hn.le)
    _ = _ := by
      rw [Real.log_mul hn.ne' (pow_pos h8 2).ne', Real.log_pow]
      norm_num

/-- The doubly logarithmic part is small compared with any multiple of the logarithm. -/
theorem dateCost_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ n : ℕ, dateCost n ≤ (1 + ε) * Real.log (n + 1) + C := by
  refine ⟨2 * (ε - 1 - Real.log (ε / 2)), fun n => ?_⟩
  have h0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < ε / 2 * (2 + Real.log ((n : ℝ) + 1)))
  rw [Real.log_mul (by positivity) (by positivity)] at h1
  rw [dateCost]
  linarith

end Dates

/-! ## §4. Keeping up with every method on a list -/

section Everyone

/-- A team that all methods of the list `x` join one by one. -/
def everyone (x : ℕ → (t : ℕ) → (Fin t → Bool) → ℚ) (hx : ∀ j t h₀, 0 ≤ x j t h₀ ∧ x j t h₀ ≤ 1) :
    Team ℕ where
  method := x
  method_in_unit := hx
  weight j := slowly j - slowly (j + 1)
  weight_pos j := sub_pos.mpr (slowly_anti (Nat.lt_succ_self j))
  members t := Finset.range (t + 1)
  members_mono _ _ h := Finset.range_mono (Nat.succ_le_succ h)
  weight_sum_le t := by
    rw [Finset.sum_range_sub', slowly_zero]
    linarith [slowly_nonneg (t + 1)]
  late := slowly
  late_zero := slowly_zero
  late_anti := slowly_anti
  late_nonneg := slowly_nonneg

private theorem errorAt_le_one {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) {f : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hf : ∀ t h₀, 0 ≤ f t h₀ ∧ f t h₀ ≤ 1) (t : ℕ) : errorAt r (fun t h => f t h) t ≤ 1 := by
  rw [errorAt, ← law_sum_one_real r t]
  refine Finset.sum_le_sum fun h _ =>
    mul_le_of_le_one_right (by exact_mod_cast law_nonneg hr t h) ?_
  have h1 := cast_unit (hr t h)
  have h2 := cast_unit (hf t h)
  nlinarith

/-- **One Forecaster for a Whole List of Methods**: `x` lists forecasting methods, each of which may
use all earlier answers. If the chances agree with method `j` from round `m` on, up to round `T`,
then the expected squared errors of `everyone x` over these rounds add up to at most half the
`dateCost` of `m`, plus a constant that depends only on `j`. This holds for all `j`, `m` and `T`,
and whatever the chances were before round `m`. -/
theorem everyone_error_le (x : ℕ → (t : ℕ) → (Fin t → Bool) → ℚ)
    (hx : ∀ j t h₀, 0 ≤ x j t h₀ ∧ x j t h₀ ≤ 1) {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) (j : ℕ) {m T : ℕ}
    (hright : ∀ t h₀, m ≤ t → t < T → r t h₀ = x j t h₀) :
    ∑ t ∈ Finset.Ico m T, errorAt r (fun t h => (everyone x hx).blend t h) t ≤
      1 / 2 * dateCost m + (dateCost j + j) := by
  set A := everyone x hx with hA
  have hm0 := dateCost_nonneg m
  have hj0 := dateCost_nonneg j
  have hj1 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- From round `j` on the method is a member.
  have key : ∀ s, j ≤ s → m ≤ s →
      ∑ t ∈ Finset.Ico s T, errorAt r (fun t h => A.blend t h) t ≤
        1 / 2 * dateCost j + 1 / 2 * dateCost s := fun s hjs hms => by
    rcases Nat.le_total T s with hT | hT
    · rw [Finset.Ico_eq_empty_of_le hT, Finset.sum_empty]
      linarith [dateCost_nonneg s]
    refine (blend_error_le A hr (j := j) (Finset.mem_range.mpr (by omega)) hT
      fun t h₀ h1 h2 => hright t h₀ (hms.trans h1) h2).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      (add_le_add (log_slowly_le j) (log_slowly_le s))) (by norm_num)
    have h1 : (0 : ℝ) < (slowly j : ℝ) - slowly (j + 1) := by exact_mod_cast A.weight_pos j
    have h2 : (0 : ℝ) < (slowly s : ℝ) - slowly (s + 1) := by exact_mod_cast A.start_pos s
    rw [← Real.log_mul (by positivity) (by positivity), one_div_mul_one_div]
    simp only [hA, everyone, Team.start, Rat.cast_sub]
  rcases Nat.le_total j m with hjm | hmj
  · linarith [key m hjm le_rfl]
  · have hone := fun t => errorAt_le_one hr A.blend_in_unit t
    rcases Nat.le_total T j with hT | hT
    · refine (Finset.sum_le_sum fun t _ => hone t).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have : ((T - m : ℕ) : ℝ) ≤ j := by exact_mod_cast (Nat.sub_le T m).trans hT
      linarith
    · rw [← Finset.sum_Ico_consecutive _ hmj hT]
      have h1 : ∑ t ∈ Finset.Ico m j, errorAt r (fun t h => A.blend t h) t ≤ j := by
        refine (Finset.sum_le_sum fun t _ => hone t).trans ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.sub_le j m
      linarith [key j le_rfl hmj]

end Everyone
end Rati.Values.NoticingCost
