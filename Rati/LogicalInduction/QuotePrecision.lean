/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.QuoteStep
public import Rati.LogicalInduction.QuoteEnergy
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Rat.Lemmas

/-!
# Common denominators for the priority quote critic

Starting from inputs on a grid with denominator D, one update needs at
most two further factors of D. The first comes from scoring the worlds,
the second from averaging their payoffs. Filling one unit of mass by
priority needs no division. Only the final portfolio normalization adds
a factor depending on the horizon.

Divisibility refers to reduced rational denominators. The size bounds
require positive common denominators and bounded inputs. They concern
the represented values and make no claim about evaluation time.
-/

public section

namespace Rati.LogicalInduction.QuoteDescent

open Finset

/-- For positive D this means x is an integer multiple of 1/D. -/
@[expose] def OnGrid (D : ℕ) (x : ℚ) : Prop := x.den ∣ D

namespace OnGrid

variable {D E : ℕ} {x y : ℚ}

theorem mono (hx : OnGrid D x) (h : D ∣ E) : OnGrid E x := dvd_trans hx h

theorem add (hx : OnGrid D x) (hy : OnGrid D y) : OnGrid D (x + y) :=
  (Rat.add_den_dvd_lcm x y).trans (Nat.lcm_dvd hx hy)

theorem sub (hx : OnGrid D x) (hy : OnGrid D y) : OnGrid D (x - y) :=
  (Rat.sub_den_dvd_lcm x y).trans (Nat.lcm_dvd hx hy)

theorem mul (hx : OnGrid D x) (hy : OnGrid E y) : OnGrid (D * E) (x * y) :=
  (Rat.mul_den_dvd x y).trans (Nat.mul_dvd_mul hx hy)

theorem maximum (hx : OnGrid D x) (hy : OnGrid D y) : OnGrid D (max x y) := by
  rcases max_choice x y with h | h
  · exact h.symm ▸ hx
  · exact h.symm ▸ hy

theorem minimum (hx : OnGrid D x) (hy : OnGrid D y) : OnGrid D (min x y) := by
  rcases min_choice x y with h | h
  · exact h.symm ▸ hx
  · exact h.symm ▸ hy

theorem zero : OnGrid D 0 := by simp [OnGrid]

theorem one : OnGrid D 1 := by simp [OnGrid]

theorem sum {α : Type} {s : Finset α} {f : α → ℚ} (h : ∀ i ∈ s, OnGrid D (f i)) :
    OnGrid D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- A bound on the absolute numerator in reduced form. -/
theorem num_le (hx : OnGrid D x) (pos : 0 < D) {M : ℕ} (hm : |x| ≤ (M : ℚ)) :
    x.num.natAbs ≤ M * D := by
  have den : (x.den : ℚ) ≤ D := Nat.cast_le.mpr (Nat.le_of_dvd pos hx)
  have e : (x.num.natAbs : ℚ) = |x| * (x.den : ℚ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg x.den : (0 : ℚ) ≤ _)]
  apply (Nat.cast_le (α := ℚ)).mp
  rw [e, Nat.cast_mul]
  exact mul_le_mul hm den (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end OnGrid

variable {m k D E : ℕ} {A : Fin (m + 1) → Fin (k + 1) → ℚ}
    {v u : Fin (k + 1) → ℚ} {τ : ℚ}

private theorem portion_grid {f : Fin (m + 1) → ℚ} (hf : ∀ i, OnGrid E (f i))
    (i : Fin (m + 1)) : OnGrid E (portion f i) := by
  have h : OnGrid E (before f i) := by
    unfold before
    refine OnGrid.sum fun j _ => ?_
    split
    · exact hf j
    · exact OnGrid.zero
  exact (hf i).minimum (OnGrid.zero.maximum (OnGrid.one.sub h))

variable (hA : ∀ i j, OnGrid D (A i j)) (hv : ∀ j, OnGrid D (v j)) (hτ : OnGrid D τ)

include hA in
private theorem raw_grid (hu : ∀ j, OnGrid E (u j)) (i : Fin (m + 1)) :
    OnGrid (E * D) (raw A u i) := by
  have score_grid (a) : OnGrid (E * D) (score A u a) :=
    OnGrid.sum fun j _ => (hu j).mul (hA a j)
  have peak_grid (l : List (Fin (m + 1))) :
      OnGrid (E * D) ((l.map (score A u)).foldr max (score A u 0)) := by
    induction l with
    | nil => exact score_grid _
    | cons a l ih => exact (score_grid a).maximum ih
  exact OnGrid.zero.maximum ((OnGrid.one.add (score_grid i)).sub (peak_grid _))

include hA hv hτ

/-- An arbitrary input grid E becomes E·D² after the priority update. -/
theorem priority_step_grid (hu : ∀ j, OnGrid E (u j)) (j : Fin (k + 1)) :
    OnGrid (E * D * D) (step .priority A v τ u j) := by
  have pred : OnGrid (E * D * D) (prediction .priority A u j) := by
    rw [prediction]
    exact OnGrid.sum fun i _ => (portion_grid (raw_grid hA hu) i).mul (hA i j)
  have hc : OnGrid E (clip (u j)) :=
    (show OnGrid E (-1) by simp [OnGrid]).maximum (OnGrid.one.minimum (hu j))
  have offset : OnGrid (E * D) (τ * clip (u j)) := by
    rw [Nat.mul_comm E D]
    exact hτ.mul hc
  exact (((hv j).mono (dvd_mul_left _ _)).sub pred).sub (offset.mono (dvd_mul_right _ _))

/-- A common denominator independent of the numbers of worlds and claims. -/
theorem priority_state_grid (t : ℕ) (j : Fin (k + 1)) :
    OnGrid (D ^ (2 * t)) (state (step .priority A v τ) t j) := by
  induction t generalizing j with
  | zero => exact OnGrid.zero
  | succ t ih =>
    have eq : D ^ (2 * (t + 1)) = D ^ (2 * t) * D * D := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, pow_two, Nat.mul_assoc]
    rw [eq, state]
    exact ((ih j).mono ((dvd_mul_right _ D).trans (dvd_mul_right _ D))).add
      (priority_step_grid hA hv hτ ih j)

/-- Only states strictly before T enter the portfolio. -/
theorem priority_portfolio_grid_sharp (T : ℕ) (j : Fin (k + 1)) :
    OnGrid (T ^ 2 * D ^ (2 * (T - 1))) (portfolio (step .priority A v τ) T j) := by
  have coef : OnGrid (T ^ 2) (2 / (T : ℚ) ^ 2) := by
    have h := Int.natCast_dvd_natCast.mp (Rat.den_dvd 2 ((T ^ 2 : ℕ) : ℤ))
    simpa only [OnGrid, Rat.divInt_eq_div, Int.cast_ofNat, Int.cast_natCast,
      Int.cast_pow, Nat.cast_pow] using h
  unfold portfolio
  apply coef.mul
  refine OnGrid.sum fun t ht => ?_
  have le : t ≤ T - 1 := Nat.le_sub_one_of_lt (mem_range.mp ht)
  exact (priority_state_grid hA hv hτ t j).mono (pow_dvd_pow D (Nat.mul_le_mul_left _ le))

/-- One denominator covers both the terminal grid and the portfolio. -/
theorem priority_portfolio_grid (T : ℕ) (j : Fin (k + 1)) :
    OnGrid (T ^ 2 * D ^ (2 * T)) (portfolio (step .priority A v τ) T j) :=
  (priority_portfolio_grid_sharp hA hv hτ T j).mono
    (Nat.mul_dvd_mul dvd_rfl (pow_dvd_pow D (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))

variable (pos : 0 < D) (a : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (b : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (c : 0 ≤ τ ∧ τ ≤ 1)

include pos a b c

theorem priority_state_num (t : ℕ) (j : Fin (k + 1)) :
    (state (step .priority A v τ) t j).num.natAbs ≤ 2 * t * D ^ (2 * t) := by
  apply (priority_state_grid hA hv hτ t j).num_le (pow_pos pos _)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using state_bound _ (small .priority a b c) t j

theorem priority_portfolio_num (T : ℕ) (ht : 0 < T) (j : Fin (k + 1)) :
    (portfolio (step .priority A v τ) T j).num.natAbs ≤ 2 * (T ^ 2 * D ^ (2 * (T - 1))) := by
  apply (priority_portfolio_grid_sharp hA hv hτ T j).num_le
    (Nat.mul_pos (pow_pos ht _) (pow_pos pos _))
  simpa only [Nat.cast_ofNat] using portfolio_bound _ (small .priority a b c) T ht j

end Rati.LogicalInduction.QuoteDescent
