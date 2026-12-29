/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Rolle's theorem with endpoint weights

The two positive powers allow different amounts of shrinkage
toward either endpoint in the coin estimation problem.
-/

public section
namespace Rati.Math
open Set Real

/-- Apply Rolle to a function multiplied by two powers vanishing
at opposite ends of the unit interval. -/
theorem weighted_rolle {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : ContinuousOn f (Icc 0 1)) (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g x) x) :
    ∃ x ∈ Ioo (0 : ℝ) 1, x*(1-x)*g x + (a-(a+b)*x)*f x = 0 := by
  let w (x : ℝ) := x^a * (1-x)^b
  let h (x : ℝ) := w x * f x
  have cw : Continuous w :=
    (continuous_id.rpow_const (fun _ => Or.inr ha.le)).mul
      ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hb.le))
  have he : h 0 = h 1 := by simp [h,w,Real.zero_rpow ha.ne',Real.zero_rpow hb.ne']
  obtain ⟨x,hx,hy⟩ := exists_deriv_eq_zero zero_lt_one (show ContinuousOn h (Icc 0 1) from
    cw.continuousOn.mul hc) he
  have h₀ := hx.1
  have h₁ := sub_pos.mpr hx.2
  have hw := (Real.hasDerivAt_rpow_const (p:=a) (Or.inl h₀.ne')).fun_mul
    (((hasDerivAt_id' x).const_sub 1).rpow_const (p:=b) (Or.inl h₁.ne'))
  have hx' := (hw.fun_mul (hd x hx)).deriv.symm.trans hy
  rw [Real.rpow_sub_one h₀.ne',Real.rpow_sub_one h₁.ne'] at hx'
  have hp : 0 < x^a * (1-x)^b := by positivity
  refine ⟨x,hx,?_⟩
  apply (mul_eq_zero.mp (show x^a * (1-x)^b * (x*(1-x)*g x + (a-(a+b)*x)*f x) = 0 from
    ?_)).resolve_left hp.ne'
  field_simp at hx'
  linarith only [hx']

end Rati.Math
