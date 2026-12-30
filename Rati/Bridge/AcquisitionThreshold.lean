/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Bridge.AcquisitionValue
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# What squared forecast error measures for purchase decisions

Let y be the true incremental utility, already net of setup, and p its
forecast. A further price t can be positive (surcharge) or negative
(subsidy). Pay exactly when p > t. As a function of t the resulting
regret is piecewise affine, with a possible jump at p.

We compute area by exact rational rectangles, sampling only interval
midpoints and splitting at the two breakpoints. No probability law on
prices is assumed. The all-price area and the area over surcharges differ.
-/

@[expose] public section

namespace Rati.Bridge.AcquisitionThreshold

open Finset

variable (p y t : ℚ)

def buy : Bool := decide (t < p)

def regret := max 0 (y - t) - if buy p t then y - t else 0

theorem mistake :
    regret p y t = if buy p t = buy y t then 0 else |y - t| := by
  rcases lt_or_ge t y with h | h
  · simp only [regret, buy, decide_eq_true h, max_eq_right (sub_nonneg.mpr h.le),
      abs_of_nonneg (sub_nonneg.mpr h.le)]
    by_cases hp : t < p <;> simp [hp]
  · simp only [regret, buy, decide_eq_false (not_lt.mpr h), max_eq_left (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    by_cases hp : t < p <;> simp [hp]

theorem pointwise : 0 ≤ regret p y t ∧ regret p y t ≤ |p - y| := by
  rw [mistake]
  split
  · exact ⟨le_rfl, abs_nonneg _⟩
  · rename_i disagree
    refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
    have hu := le_abs_self (p - y)
    have hl := neg_le_abs (p - y)
    by_cases hp : t < p <;> by_cases hy : t < y
    · exact False.elim (disagree (by simp [buy, hp, hy]))
    · constructor <;> linarith
    · constructor <;> linarith
    · exact False.elim (disagree (by simp [buy, hp, hy]))

theorem squared : regret p y t ^ 2 ≤ (p - y)^2 := by
  obtain ⟨hl, hu⟩ := pointwise p y t
  simpa only [sq_abs] using pow_le_pow_left₀ hl hu 2

theorem outside (h : t < min p y ∨ max p y ≤ t) : regret p y t = 0 := by
  rw [mistake]
  rcases h with lo | hi
  · simp [buy, (lt_min_iff.mp lo).1, (lt_min_iff.mp lo).2]
  · simp [buy, not_lt.mpr (max_le_iff.mp hi).1, not_lt.mpr (max_le_iff.mp hi).2]

private theorem paying (ht : t < p) : regret p y t = max 0 (t - y) := by
  rw [regret, ite_eq_left (by simp [buy, ht])]
  rcases le_total t y with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), sub_self]
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
    ring

private theorem passing (ht : p ≤ t) : regret p y t = max 0 (y - t) := by
  simp [regret, buy, not_lt.mpr ht]

/-- Twice the area up to t. The two expressions agree at the forecast. -/
def primitive :=
  if t ≤ p then (max 0 (t - y))^2 else (p - y)^2 - (max 0 (y - t))^2

private theorem before (ht : t ≤ p) : primitive p y t = (max 0 (t - y))^2 :=
  ite_eq_left ht

private theorem after (ht : p ≤ t) :
    primitive p y t = (p - y)^2 - (max 0 (y - t))^2 := by
  rcases ht.eq_or_lt with rfl | lt
  · rw [before _ _ _ le_rfl]
    rcases le_total p y with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
      ring
  · exact ite_eq_right lt.not_ge

/-- The open interval (a,b) contains neither breakpoint. -/
def Clear (a b : ℚ) : Prop :=
  a ≤ b ∧ (p ≤ a ∨ b ≤ p) ∧ (y ≤ a ∨ b ≤ y)

def cell (a b : ℚ) := (b-a) * regret p y ((a+b)/2)

/-- Endpoints matter because regret can jump at the tie. -/
theorem midpoint (a b : ℚ) (ok : Clear p y a b) :
    2 * cell p y a b = primitive p y b - primitive p y a := by
  obtain ⟨ab, hp, hy⟩ := ok
  rcases ab.eq_or_lt with rfl | lt
  · simp [cell]
  unfold cell
  rcases hp with pa | bp
  · rw [after p y b (pa.trans ab), after p y a pa, passing p y _ (by linarith)]
    rcases hy with ya | by'
    · rw [max_eq_left (by linarith : y - (a+b)/2 ≤ 0),
        max_eq_left (by linarith : y-b ≤ 0), max_eq_left (by linarith : y-a ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : 0 ≤ y - (a+b)/2),
        max_eq_right (by linarith : 0 ≤ y-b), max_eq_right (by linarith : 0 ≤ y-a)]
      ring
  · rw [before p y b bp, before p y a (ab.trans bp), paying p y _ (by linarith)]
    rcases hy with ya | by'
    · rw [max_eq_right (by linarith : 0 ≤ (a+b)/2 - y),
        max_eq_right (by linarith : 0 ≤ b-y), max_eq_right (by linarith : 0 ≤ a-y)]
      ring
    · rw [max_eq_left (by linarith : (a+b)/2 - y ≤ 0),
        max_eq_left (by linarith : b-y ≤ 0), max_eq_left (by linarith : a-y ≤ 0)]
      ring

/-- Only the first n+1 endpoints matter. Repeated endpoints are harmless. -/
def area (grid : ℕ → ℚ) (n : ℕ) := ∑ i ∈ range n, cell p y (grid i) (grid (i + 1))

theorem telescope (grid : ℕ → ℚ) (n : ℕ)
    (ok : ∀ i < n, Clear p y (grid i) (grid (i + 1))) :
    2 * area p y grid n = primitive p y (grid n) - primitive p y (grid 0) := by
  rw [area, mul_sum, ← sum_range_sub (fun i => primitive p y (grid i)) n]
  exact sum_congr rfl fun i hi => midpoint p y _ _ (ok i (mem_range.mp hi))

private theorem full (h : max p y ≤ t) : primitive p y t = (p-y)^2 := by
  obtain ⟨hp, hy⟩ := max_le_iff.mp h
  rw [after p y t hp, max_eq_left (sub_nonpos.mpr hy)]
  ring

private theorem initial (h : t ≤ min p y) : primitive p y t = 0 := by
  obtain ⟨hp, hy⟩ := le_min_iff.mp h
  rw [before p y t hp, max_eq_left (sub_nonpos.mpr hy)]
  ring

private theorem origin :
    primitive p y 0 = (p-y)^2 - ((max 0 p - y)^2 - (max 0 (-y))^2) := by
  rcases le_total 0 p with h | h
  · rw [before p y 0 h, max_eq_right h, zero_sub]
    ring
  · rw [after p y 0 h, max_eq_left h]
    have k := after 0 y 0 le_rfl
    rw [before 0 y 0 le_rfl] at k
    simp only [zero_sub, sub_zero] at *
    linarith

/-- Every eligible mesh covering the entire mistake region gives the
same total area, exactly half the squared forecast error. -/
theorem all_prices (grid : ℕ → ℚ) (n : ℕ)
    (ok : ∀ i < n, Clear p y (grid i) (grid (i + 1)))
    (lo : grid 0 ≤ min p y) (hi : max p y ≤ grid n) :
    area p y grid n = (p-y)^2 / 2 := by
  have h := telescope p y grid n ok
  rw [full p y _ hi, initial p y _ lo] at h
  linarith

/-- On nonnegative prices, every nonpositive forecast always passes.
Even perfect performance on these prices need not identify a negative gain. -/
theorem surcharges (grid : ℕ → ℚ) (n : ℕ)
    (ok : ∀ i < n, Clear p y (grid i) (grid (i + 1)))
    (lo : grid 0 = 0) (hi : max p y ≤ grid n) :
    area p y grid n = ((max 0 p - y)^2 - (max 0 (-y))^2) / 2 := by
  have h := telescope p y grid n ok
  rw [full p y _ hi, lo, origin] at h
  linarith

/-- Canonical meshes for executable audits. Outside the indicated
interval the regret is zero up to single endpoints. -/
def signedArea := cell p y (min p y) (max p y)

def surchargeArea := cell p y (max 0 (min p y)) (max 0 (max p y))

private theorem clear_bounds : Clear p y (min p y) (max p y) := by
  rcases le_total p y with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨h, .inl le_rfl, .inr le_rfl⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨h, .inr le_rfl, .inl le_rfl⟩

theorem signed_eq : signedArea p y = (p-y)^2 / 2 := by
  have h := midpoint p y _ _ (clear_bounds p y)
  rw [full p y _ le_rfl, initial p y _ le_rfl] at h
  unfold signedArea
  linarith

theorem surcharge_eq :
    surchargeArea p y = ((max 0 p - y)^2 - (max 0 (-y))^2) / 2 := by
  obtain ⟨ab, hp, hy⟩ := clear_bounds p y
  have ok : Clear p y (max 0 (min p y)) (max 0 (max p y)) := by
    refine ⟨max_le_max le_rfl ab, ?_⟩
    rcases le_total 0 (max p y) with h | h
    · rw [max_eq_right h]
      exact ⟨hp.imp_left (·.trans (le_max_right _ _)), hy.imp_left (·.trans (le_max_right _ _))⟩
    · have hi := h.trans (le_max_left 0 (min p y))
      exact ⟨.inl ((le_max_left _ _).trans hi), .inl ((le_max_right _ _).trans hi)⟩
  have lo : primitive p y (max 0 (min p y)) = primitive p y 0 := by
    rcases le_total 0 (min p y) with h | h
    · rw [max_eq_right h, initial p y _ le_rfl, initial p y _ h]
    · rw [max_eq_left h]
  have h := midpoint p y _ _ ok
  rw [full p y _ (le_max_right _ _), lo, origin] at h
  unfold surchargeArea
  linarith

def check : Bool := decide (signedArea p y = (p-y)^2 / 2 ∧
  surchargeArea p y = ((max 0 p - y)^2 - (max 0 (-y))^2) / 2)

theorem check_pass : check p y = true :=
  decide_eq_true ⟨signed_eq p y, surcharge_eq p y⟩

open AcquisitionValue

/-- The ridge objective is an area criterion with the same coefficient
penalty. Its minimum need not minimize mistakes at a fixed charge. -/
theorem training_loss {I J : Type} [Fintype I] [Fintype J] (x : I → J → ℚ)
    (target : I → ℚ) (m : ℚ) (penalty w : J → ℚ) :
    loss x target m penalty w =
      2 * m * (∑ i, signedArea (predict x w i) (target i)) + ∑ j, penalty j * (w j)^2 := by
  simp only [loss, signed_eq, div_eq_mul_inv, ← sum_mul]
  ring

end Rati.Bridge.AcquisitionThreshold
