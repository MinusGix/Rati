/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Bridge.AcquisitionValue
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Pooling acquisition gains by signal

With a free intercept and one penalized indicator per signal, the fitted
intercept is a weighted sample mean. Every forecast is a convex combination
of the training targets, even for an unobserved signal. The coefficients
depend on the design and penalties alone. This gives a restriction on the
model's response to its training data, without assuming anything about
the actual gains on new inputs.
-/

@[expose] public section

namespace Rati.Bridge.AcquisitionPooling

open Finset AcquisitionValue

variable {I S : Type} [Fintype I] [DecidableEq S]

/-- The free intercept has index `none`. Each observation activates one indicator. -/
def row (s : S) : Option S → ℚ
  | none => 1
  | some t => if s = t then 1 else 0

def penalties (lam : S → ℚ) : Option S → ℚ
  | none => 0
  | some s => lam s

variable (sig : I → S) (m : ℚ) (lam : S → ℚ)

def bucket (s : S) := univ.filter (fun i => sig i = s)

def denom (s : S) := m * ((bucket sig s).card : ℚ) + lam s

/-- Weight of a single observation in the pooled intercept, before normalization. -/
def mass (i : I) := lam (sig i) / denom sig m lam (sig i)

def center (y : I → ℚ) :=
  (∑ i, mass sig m lam i * y i) / ∑ i, mass sig m lam i

/-- The fitted value in class `s` given an intercept `b`. -/
def pooled (y : I → ℚ) (b : ℚ) (s : S) :=
  (m * (∑ i ∈ bucket sig s, y i) + lam s * b) / denom sig m lam s

variable {m lam} (hm : 0 < m) (hl : ∀ s, 0 < lam s)

include hm hl in
theorem denom_pos (s : S) : 0 < denom sig m lam s :=
  add_pos_of_nonneg_of_pos (mul_nonneg hm.le (Nat.cast_nonneg _)) (hl s)

include hm hl in
theorem mass_pos (i : I) : 0 < mass sig m lam i :=
  div_pos (hl _) (denom_pos sig hm hl _)

include hm hl in
theorem total_pos [Nonempty I] : 0 < ∑ i, mass sig m lam i :=
  sum_pos (fun i _ => mass_pos sig hm hl i) univ_nonempty

section Fit

variable [Fintype S] {y : I → ℚ} {w : Option S → ℚ}

theorem predict_row (w : Option S → ℚ) (s : S) :
    predict row w s = w none + w (some s) := by
  simp [predict, Fintype.sum_option, row, ite_mul]

private theorem sum_bucket (w : Option S → ℚ) (s : S) :
    ∑ i ∈ bucket sig s, predict (fun i => row (sig i)) w i =
      ((bucket sig s).card : ℚ) * predict row w s := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hi => ?_
  change predict row w (sig i) = _
  rw [(mem_filter.mp hi).2]

include hm hl

private theorem indicator_iff (s : S) :
    (m * (∑ i, row (sig i) (some s) * (predict (fun i => row (sig i)) w i - y i)) +
      penalties lam (some s) * w (some s) = 0) ↔
    predict row w s = pooled sig m lam y (w none) s := by
  simp only [row, penalties, ite_mul, one_mul, zero_mul, ← sum_filter, sum_sub_distrib]
  rw [show univ.filter (fun i => sig i = s) = bucket sig s from rfl, sum_bucket, pooled,
    eq_div_iff (denom_pos sig hm hl s).ne', predict_row, denom]
  constructor <;> intro h <;> linarith only [h]

/-- The sum of residuals within a class equals the sum of residuals from the
intercept, with each observation weighted by the class shrinkage factor. -/
private theorem residual (s : S)
    (hs : predict row w s = pooled sig m lam y (w none) s) :
    (∑ i ∈ bucket sig s, (predict (fun i => row (sig i)) w i - y i)) =
      ∑ i ∈ bucket sig s, mass sig m lam i * (w none - y i) := by
  have h : (∑ i ∈ bucket sig s, mass sig m lam i * (w none - y i)) =
      lam s / denom sig m lam s * ∑ i ∈ bucket sig s, (w none - y i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mass, (mem_filter.mp hi).2]
  rw [h, sum_sub_distrib, sum_bucket, sum_sub_distrib, sum_const, nsmul_eq_mul,
    div_mul_eq_mul_div, eq_div_iff (denom_pos sig hm hl s).ne']
  rw [pooled, eq_div_iff (denom_pos sig hm hl s).ne'] at hs
  unfold denom at hs ⊢
  have step := congrArg (fun t : ℚ => ((bucket sig s).card : ℚ) * t) hs
  linarith only [step]

private theorem intercept_iff [Nonempty I]
    (hs : ∀ s, predict row w s = pooled sig m lam y (w none) s) :
    (m * (∑ i, row (sig i) none * (predict (fun i => row (sig i)) w i - y i)) +
      penalties lam none * w none = 0) ↔ w none = center sig m lam y := by
  have h : (∑ i, (predict (fun i => row (sig i)) w i - y i)) =
      ∑ i, mass sig m lam i * (w none - y i) := by
    rw [← sum_fiberwise univ sig, ← sum_fiberwise univ sig (fun i =>
      mass sig m lam i * (w none - y i))]
    exact sum_congr rfl fun s _ => residual sig hm hl s (hs s)
  simp only [row, penalties, one_mul, zero_mul, add_zero, h, mul_eq_zero, hm.ne', false_or]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sub_eq_zero, center,
    eq_div_iff (total_pos sig hm hl).ne']
  rw [mul_comm]

/-- The normal equations are equivalent to the two pooling formulas. -/
theorem normal_iff [Nonempty I] :
    Normal (fun i => row (sig i)) y m (penalties lam) w ↔
      w none = center sig m lam y ∧
      ∀ s, predict row w s = pooled sig m lam y (w none) s := by
  constructor
  · intro fit
    have hs := fun s => (indicator_iff sig hm hl s).mp (fit (some s))
    exact ⟨(intercept_iff sig hm hl hs).mp (fit none), hs⟩
  · rintro ⟨hb, hs⟩ (_ | s)
    · exact (intercept_iff sig hm hl hs).mpr hb
    · exact (indicator_iff sig hm hl s).mpr (hs s)

variable [Nonempty I]

/-- The formulas also construct a solution without inverting a matrix. -/
theorem fit_normal (y : I → ℚ) :
    Normal (fun i => row (sig i)) y m (penalties lam)
      (fun j => match j with
        | none => center sig m lam y
        | some s => pooled sig m lam y (center sig m lam y) s - center sig m lam y) := by
  refine (normal_iff sig hm hl).mpr ⟨rfl, fun s => ?_⟩
  rw [predict_row]
  exact add_sub_cancel _ _

/-- Unseen signals inherit the fitted intercept. -/
theorem unseen (fit : Normal (fun i => row (sig i)) y m (penalties lam) w)
    (s : S) (absent : ∀ i, sig i ≠ s) : predict row w s = center sig m lam y := by
  have ⟨hb, hs⟩ := (normal_iff sig hm hl).mp fit
  have empty : bucket sig s = ∅ := by ext i; simp [bucket, absent i]
  rw [hs s, hb]
  simp only [pooled, denom, empty, sum_empty, card_empty, Nat.cast_zero, mul_zero, zero_add]
  exact mul_div_cancel_left₀ _ (hl s).ne'

end Fit

/-- Each observation contributes through the intercept. Matching signals
also contribute directly through their class sum. -/
def coeff (sig : I → S) (m : ℚ) (lam : S → ℚ) (s : S) (i : I) :=
  ((if sig i = s then m else 0) + lam s * (mass sig m lam i / ∑ j, mass sig m lam j)) /
    denom sig m lam s

private theorem expand (y : I → ℚ) (s : S) :
    ∑ i, coeff sig m lam s i * y i = pooled sig m lam y (center sig m lam y) s := by
  simp only [coeff, div_mul_eq_mul_div, add_mul, ite_mul, zero_mul, mul_assoc,
    ← sum_div, sum_add_distrib, ← sum_filter, ← mul_sum, bucket, pooled, center]

variable [Nonempty I]
include hm hl

/-- Positive penalties make the weight of *every* training observation positive. -/
theorem coeff_pos (s : S) (i : I) : 0 < coeff sig m lam s i := by
  refine div_pos (add_pos_of_nonneg_of_pos ?_ ?_) (denom_pos sig hm hl s)
  · split
    · exact hm.le
    · exact le_rfl
  · exact mul_pos (hl s) (div_pos (mass_pos sig hm hl i) (total_pos sig hm hl))

theorem coeff_sum (s : S) : ∑ i, coeff sig m lam s i = 1 := by
  have h := expand (m := m) (lam := lam) sig (fun _ => 1) s
  simp only [mul_one, pooled, center, div_self (total_pos sig hm hl).ne',
    sum_const, nsmul_eq_mul] at h
  exact h.trans (div_self (denom_pos sig hm hl s).ne')

variable [Fintype S] {y v : I → ℚ} {w u : Option S → ℚ}

/-- Exact linear response to the training labels, with a design-only kernel. -/
theorem forecast (fit : Normal (fun i => row (sig i)) y m (penalties lam) w) (s : S) :
    predict row w s = ∑ i, coeff sig m lam s i * y i := by
  have ⟨hb, hs⟩ := (normal_iff sig hm hl).mp fit
  rw [hs s, hb, expand]

/-- A fit to a single basis target recovers the corresponding response weight. -/
theorem basis_response [DecidableEq I] (i : I)
    (fit : Normal (fun j => row (sig j)) (fun j => if i = j then 1 else 0) m (penalties lam) w)
    (s : S) : predict row w s = coeff sig m lam s i := by
  rw [forecast sig hm hl fit]
  simp [mul_ite]

/-- Increasing training targets cannot decrease any forecast after refitting. -/
theorem forecast_mono (fit : Normal (fun i => row (sig i)) y m (penalties lam) w)
    (refit : Normal (fun i => row (sig i)) v m (penalties lam) u)
    (le : ∀ i, y i ≤ v i) (s : S) : predict row w s ≤ predict row u s := by
  rw [forecast sig hm hl fit, forecast sig hm hl refit]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (coeff_pos sig hm hl s i).le

/-- A strict increase in even one coordinate propagates to every signal. -/
theorem forecast_strict (fit : Normal (fun i => row (sig i)) y m (penalties lam) w)
    (refit : Normal (fun i => row (sig i)) v m (penalties lam) u)
    (le : ∀ i, y i ≤ v i) (lt : ∃ i, y i < v i) (s : S) : predict row w s < predict row u s := by
  rw [forecast sig hm hl fit, forecast sig hm hl refit]
  obtain ⟨i, hi⟩ := lt
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (le j) (coeff_pos sig hm hl s j).le)
    ⟨i, mem_univ _, mul_lt_mul_of_pos_left hi (coeff_pos sig hm hl s i)⟩

/-- Every forecast lies in any interval containing the training gains. -/
theorem forecast_bounds (fit : Normal (fun i => row (sig i)) y m (penalties lam) w)
    {a b : ℚ} (bounds : ∀ i, a ≤ y i ∧ y i ≤ b) (s : S) :
    a ≤ predict row w s ∧ predict row w s ≤ b := by
  rw [forecast sig hm hl fit]
  have const (c : ℚ) : ∑ i, coeff sig m lam s i * c = c := by
    rw [← sum_mul, coeff_sum sig hm hl, one_mul]
  constructor
  · exact (const a).symm.trans_le (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (bounds i).1 (coeff_pos sig hm hl s i).le)
  · exact (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (bounds i).2 (coeff_pos sig hm hl s i).le).trans_eq (const b)

end Rati.Bridge.AcquisitionPooling
