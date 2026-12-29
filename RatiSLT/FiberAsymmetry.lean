/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FiberLimit

/-! # The order of cancellation along a product fiber

If the odd part of the centered slope starts in degree 2m+1,
its primitive factors as a continuous function times x^(2m+2).
At m = 0, differentiability at zero suffices.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped Topology

variable {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
variable {L : ℕ → ℝ → ℝ}
variable {m : ℕ} {v : ℝ → ℝ}

structure OddOrder (h : ℝ → ℝ) (m : ℕ) (v : ℝ → ℝ) : Prop where
  continuous : Continuous v
  difference : ∀ x, h x - h (-x) = (2 * m + 2 : ℝ) * x ^ (2 * m + 1) * v x

def fiberAverage (m : ℕ) (v : ℝ → ℝ) (x : ℝ) :=
  ∫ u in (0 : ℝ)..1, (2 * m + 2 : ℝ) * u ^ (2 * m + 1) * v (x * u)

theorem fiberAverage_zero (m : ℕ) (v : ℝ → ℝ) : fiberAverage m v 0 = v 0 := by
  simp only [fiberAverage, zero_mul, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  field_simp
  ring

theorem fiberAverage_continuous (hv : Continuous v) (m : ℕ) :
    Continuous (fiberAverage m v) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x u => (2 * m + 2 : ℝ) * u ^ (2 * m + 1) * v (x * u))
    (by unfold Function.uncurry; fun_prop) continuous_const

theorem OddOrder.primitive (ho : OddOrder h m v) (hh : Continuous h) (x : ℝ) :
    fiberPrimitive h x = x ^ (2 * (m + 1)) * fiberAverage m v x := by
  have he := intervalIntegral.mul_integral_comp_mul_left
    (f := fun u => h u - h (-u)) (a := 0) (b := 1) (c := x)
  rw [mul_zero, mul_one] at he
  rw [fiberPrimitive_eq hh, ← he, fiberAverage, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1
  ext u
  rw [ho.difference, mul_pow, show 2 * (m + 1) = 2 * m + 1 + 1 by omega, pow_succ]
  ring

/-- The symmetric difference quotient with its derivative value at zero. -/
def symmetricSlope (h : ℝ → ℝ) (x : ℝ) :=
  (dslope h 0 x + dslope h 0 (-x)) / 2

theorem symmetricSlope_zero (h : ℝ → ℝ) : symmetricSlope h 0 = deriv h 0 := by
  rw [symmetricSlope, neg_zero, dslope_same, add_self_div_two]

theorem oddOrder_zero (hh : Continuous h) (hd : DifferentiableAt ℝ h 0) :
    OddOrder h 0 (symmetricSlope h) := by
  have hc := continuous_origin_slope hh hd
  refine ⟨by unfold symmetricSlope; fun_prop, fun x => ?_⟩
  have he := sub_smul_dslope h 0 x
  have hn := sub_smul_dslope h 0 (-x)
  rw [sub_zero, smul_eq_mul] at he hn
  simp only [symmetricSlope, Nat.cast_zero, mul_zero, zero_add, pow_one]
  linarith only [he, hn]

end Rati.SLT.ProductModel
