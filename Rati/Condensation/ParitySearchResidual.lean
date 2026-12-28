/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchSlopes

/-!
# A posteriori error bars for a pair of proposed marks

The two scalar discrepancies at a single point control both
coordinates, even when the agreement gate is optimal.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

variable {x y u v : ℝ} {n : Noise}

def discrepancy (n : Noise) (x y : ℝ) := max |earlier n x y| |later n x y|

def radiusAt (n : Noise) (x y : ℝ) := max |x - first n| |y - other n|

private theorem control {F : ℝ → ℝ}
    (rise : ∀ {a b}, a ∈ domain → b ∈ domain → a ≤ b →
      2 / 3 * (b - a) ≤ F b - F a)
    (hx : x ∈ domain) (hu : u ∈ domain) :
    2/3 * |x-u| ≤ |F x| + |F u| := by
  rcases le_total x u with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [rise hx hu h,le_abs_self (F u),neg_le_abs (F x)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [rise hu hx h,le_abs_self (F x),neg_le_abs (F u)]

/-- The constants are the reciprocal of the margin 2/3 minus 0.3
and that reciprocal times the two cross effects. -/
theorem residual (n : Noise) (hx : x ∈ domain) (hy : y ∈ domain) :
    radiusAt n x y ≤ 30 / 11 * discrepancy n x y ∧
    |capped n x y - optimum n| ≤ 18 / 11 * discrepancy n x y := by
  have p := first_mem n
  have q := other_mem n
  obtain ⟨a,b,c⟩ := equal n
  have zeroA : earlier n (first n) (other n) = 0 := by rw [earlier,a,c,sub_self]
  have zeroB : later n (first n) (other n) = 0 := by rw [later,b,c,sub_self]
  have e := earlier_cross n p hy q
  have f := later_cross n hx p q
  rw [zeroA,sub_zero] at e
  rw [zeroB,sub_zero] at f
  have u := control (F := fun t => earlier n t y) (fun l r => earlier_step n l r hy) hx p
  have v := control (F := later n x) (fun l r => later_step n hx l r) hy q
  have l : radiusAt n x y ≤ 30/11 * discrepancy n x y := by
    unfold radiusAt discrepancy
    rcases le_total |x-first n| |y-other n| with h|h
    · rw [max_eq_right h]
      linarith only [h,f,v,le_max_right |earlier n x y| |later n x y|]
    rw [max_eq_left h]
    linarith only [h,e,u,le_max_left |earlier n x y| |later n x y|]
  refine ⟨l,?_⟩
  have le := max_le_iff.mp l
  rw [← c]
  refine (abs_sub_le _ (capped n (first n) y) _).trans ?_
  linarith only [move_first n hx p hy,move_other n p hy q,le.1,le.2]

/-- Two equations with no inverse functions and no noise split. -/
theorem equations_iff (n : Noise) (hx : x ∈ domain) (hy : y ∈ domain) :
    side n.p x = capped n x y ∧ left n.p x y = capped n x y ↔
      x = first n ∧ y = other n := by
  constructor
  · rintro ⟨a,b⟩
    have h := (residual n hx hy).1
    simpa [discrepancy,radiusAt,earlier,later,a,b,max_le_iff,sub_eq_zero] using h
  rintro ⟨rfl,rfl⟩
  obtain ⟨a,b,c⟩ := equal n
  exact ⟨a.trans c.symm,b.trans c.symm⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Search
