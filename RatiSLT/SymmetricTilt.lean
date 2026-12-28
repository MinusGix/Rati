/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exponential tilts of a symmetric interval

The posterior second moment increases strictly with the magnitude of
the tilt. The proof pairs opposite signs, then shows that the ratio of
the resulting cosh weights increases with absolute reward.
-/

noncomputable section
namespace Rati.SLT.SymmetricTilt

open MeasureTheory Set Real

private abbrev U := Icc (-1 : ℝ) 1

theorem integral_strict {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ U, f x ≤ g x) (hlt : ∃ x ∈ U, f x < g x) :
    (∫ x in U, f x) < ∫ x in U, g x := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) hf.continuousOn hg.continuousOn (fun x hx => hle x (Ioc_subset_Icc_self hx)) hlt

theorem even_integral_of_integrable (s : ℝ) {f : ℝ → ℝ} (hf : IntegrableOn f U)
    (he : ∀ x, f (-x) = f x) :
    (∫ x in U, f x * exp (s * x)) = ∫ x in U, f x * cosh (s * x) := by
  have h : (∫ x in U, f x * exp (-(s * x))) = ∫ x in U, f x * exp (s * x) := by
    have hi := intervalIntegral.integral_comp_neg (f := fun x => f x * exp (s * x))
      (a := (-1 : ℝ)) (b := 1)
    simp only [he, mul_neg, neg_neg] at hi
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hi
  simp_rw [Real.cosh_eq, ← mul_div_assoc, mul_add]
  rw [integral_div, integral_add
    (hf.mul_continuousOn (by fun_prop) isCompact_Icc)
    (hf.mul_continuousOn (by fun_prop) isCompact_Icc), h]
  ring

theorem even_integral (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = f x) :
    (∫ x in U, f x * exp (s * x)) = ∫ x in U, f x * cosh (s * x) :=
  even_integral_of_integrable s hf.integrableOn_Icc he

/-- A larger tilt puts relatively more mass away from the origin. -/
theorem cosh_ratio_lt {s t x y : ℝ} (hs : |s| < |t|) (hx : |x| < |y|) :
    cosh (t * x) * cosh (s * y) < cosh (t * y) * cosh (s * x) := by
  have h₁ : cosh (|t| * |x| + |s| * |y|) < cosh (|t| * |y| + |s| * |x|) := by
    rw [cosh_lt_cosh, abs_of_nonneg (by positivity)]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith only [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hx)]
  have h₂ : cosh (|t| * |x| - |s| * |y|) ≤ cosh (|t| * |y| - |s| * |x|) := by
    rw [cosh_le_cosh]
    refine le_trans (abs_le.mpr ?_) (le_abs_self _)
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr hs.le) (add_nonneg (abs_nonneg x) (abs_nonneg y))]
    · linarith only [mul_nonneg (sub_nonneg.mpr hx.le) (add_nonneg (abs_nonneg t) (abs_nonneg s))]
  rw [cosh_add, cosh_add] at h₁
  rw [cosh_sub, cosh_sub] at h₂
  simp only [← abs_mul, Real.cosh_abs] at h₁ h₂
  linarith only [h₁, h₂]

theorem cosh_ratio {s t x y : ℝ} (hs : |s| ≤ |t|) (hx : |x| ≤ |y|) :
    cosh (t * x) * cosh (s * y) ≤ cosh (t * y) * cosh (s * x) := by
  rcases hs.eq_or_lt with hs | hs
  · have he (z : ℝ) : cosh (s * z) = cosh (t * z) := by
      rw [← cosh_abs (s * z), ← cosh_abs (t * z), abs_mul, abs_mul, hs]
    rw [he, he, mul_comm]
  rcases hx.eq_or_lt with hx | hx
  · have he (z : ℝ) : cosh (z * x) = cosh (z * y) := by
      rw [← cosh_abs (z * x), ← cosh_abs (z * y), abs_mul, abs_mul, hx]
    rw [he, he]
  exact (cosh_ratio_lt hs hx).le

def mass (s : ℝ) := ∫ x in U, exp (s * x)

def moment (s : ℝ) := ∫ x in U, x ^ 2 * exp (s * x)

def second (s : ℝ) := moment s / mass s

theorem continuous_mass : Continuous mass := by
  unfold mass U
  simp_rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s x => exp (s * x)) (by unfold Function.uncurry; fun_prop) _ _

theorem continuous_moment : Continuous moment := by
  unfold moment U
  simp_rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s x => x ^ 2 * exp (s * x)) (by unfold Function.uncurry; fun_prop) _ _

theorem mass_pos (s : ℝ) : 0 < mass s := by
  simpa only [integral_zero, mass] using integral_strict
    (continuous_const (y := (0 : ℝ))) (g := fun x => exp (s * x)) (by fun_prop)
    (fun _ _ => (exp_pos _).le) ⟨0, by norm_num [U], exp_pos _⟩

theorem second_pos (s : ℝ) : 0 < second s := by
  apply div_pos _ (mass_pos s)
  simpa only [integral_zero, moment] using integral_strict
    (continuous_const (y := (0 : ℝ))) (g := fun x => x ^ 2 * exp (s * x)) (by fun_prop)
    (fun _ _ => by positivity) ⟨1, by norm_num [U], by positivity⟩

theorem second_lt_one (s : ℝ) : second s < 1 := by
  rw [second, div_lt_one (mass_pos _)]
  refine integral_strict (by fun_prop) (by fun_prop) (fun x hx => ?_) ⟨0, by norm_num [U], ?_⟩
  · refine mul_le_of_le_one_left (exp_pos _).le ?_
    simpa using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
  · norm_num

private theorem centered (s c : ℝ) :
    (∫ x in U, (x ^ 2 - c) * cosh (s * x)) = moment s - c * mass s := by
  rw [← even_integral s (f := fun x => x ^ 2 - c) (by fun_prop) (by simp)]
  simp_rw [sub_mul]
  rw [integral_sub (Continuous.integrableOn_Icc (by fun_prop))
    (Continuous.integrableOn_Icc (by fun_prop)), integral_const_mul]
  rfl

/-- Strict ordering by absolute tilt, including the comparison with
the uniform prior at s = 0. -/
theorem second_strict {s t : ℝ} (h : |s| < |t|) : second s < second t := by
  let c := second s
  let r := √c
  have hc : 0 < c := second_pos s
  have hr : 0 < r := sqrt_pos_of_pos hc
  have he : r ^ 2 = c := sq_sqrt hc.le
  have hm : moment s - c * mass s = 0 := by
    rw [show c = moment s / mass s from rfl, div_mul_cancel₀ _ (mass_pos _).ne', sub_self]
  let F := fun (a b x : ℝ) => cosh (a * r) * ((x ^ 2 - c) * cosh (b * x))
  have hle (x : ℝ) (_ : x ∈ U) : F t s x ≤ F s t x := by
    unfold F
    rw [mul_left_comm, mul_left_comm (cosh (s * r))]
    rcases le_total |x| |r| with hx | hx
    · have hh := cosh_ratio h.le hx
      rw [mul_comm (cosh (t * x))] at hh
      exact mul_le_mul_of_nonpos_left hh (sub_nonpos.mpr ((sq_le_sq.mpr hx).trans_eq he))
    · have hh := cosh_ratio h.le hx
      rw [mul_comm (cosh (t * x))] at hh
      exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (he.symm.trans_le (sq_le_sq.mpr hx)))
  have hlt : F t s 0 < F s t 0 := by
    have h' : cosh (s * r) < cosh (t * r) :=
      Real.cosh_lt_cosh.mpr (by
        rw [abs_mul, abs_mul]
        exact mul_lt_mul_of_pos_right h (abs_pos.mpr hr.ne'))
    simp only [F, mul_zero, cosh_zero, mul_one, zero_pow (by decide : 2 ≠ 0), zero_sub]
    exact mul_lt_mul_of_neg_right h' (by linarith)
  have hi := integral_strict (f := F t s) (g := F s t) (by unfold F; fun_prop)
    (by unfold F; fun_prop) hle ⟨0, by norm_num [U], hlt⟩
  unfold F at hi
  rw [integral_const_mul, integral_const_mul, centered, centered, hm, mul_zero] at hi
  rw [show second t = moment t / mass t from rfl, lt_div_iff₀ (mass_pos _)]
  exact sub_pos.mp (pos_of_mul_pos_right hi (cosh_pos _).le)

theorem mass_cosh (u : ℝ) : mass u = ∫ x in U, cosh (u * x) := by
  simpa only [mass, one_mul] using
    even_integral u (continuous_const (y := (1 : ℝ))) (fun _ => rfl)

theorem second_mono {s t : ℝ} (h : |s| ≤ |t|) : second s ≤ second t := by
  rcases h.eq_or_lt with h | h
  · have hc (x : ℝ) : cosh (s * x) = cosh (t * x) := by
      rw [← Real.cosh_abs, ← Real.cosh_abs (x := t * x), abs_mul, abs_mul, h]
    refine le_of_eq ?_
    unfold second moment
    rw [mass_cosh, mass_cosh, even_integral s (f := fun x => x ^ 2) (by fun_prop) (by simp),
      even_integral t (f := fun x => x ^ 2) (by fun_prop) (by simp)]
    simp_rw [hc]
  · exact (second_strict h).le

theorem second_bound (s : ℝ) : second s ≤ cosh s * second 0 := by
  have hd : mass 0 ≤ mass s := by
    rw [mass_cosh, mass_cosh]
    refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
      (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc (fun x _ => ?_)
    rw [zero_mul, cosh_zero]
    exact Real.one_le_cosh _
  have hn : moment s ≤ cosh s * moment 0 := by
    unfold moment
    rw [even_integral s (f := fun x => x ^ 2) (by fun_prop) (by simp), ← integral_const_mul]
    refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
      (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc (fun x hx => ?_)
    rw [zero_mul, exp_zero, mul_one, mul_comm (cosh s)]
    exact mul_le_mul_of_nonneg_left (cosh_le_cosh.mpr (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx))) (sq_nonneg _)
  rw [second, second, ← mul_div_assoc]
  have hp : 0 ≤ moment 0 := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (exp_pos _).le
  exact (div_le_div_of_nonneg_right hn (mass_pos _).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (cosh_pos _).le hp) (mass_pos 0) hd)

theorem second_zero : second 0 = 1 / 3 := by
  simp only [second, moment, mass, zero_mul, exp_zero, mul_one, U]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num [setIntegral_const, Measure.real, Real.volume_Icc]

/-- Lower bound on the second moment with a bounded multiplicative
perturbation of the tilted likelihood. -/
theorem perturbed_lower {F : ℝ → ℝ} {c z : ℝ} (hF : Continuous F) (hc : 0 < c)
    (h : ∀ x ∈ U, c * exp (z * x) ≤ F x ∧ F x ≤ exp (z * x)) :
    0 < (∫ x in U, F x) ∧ c / 3 * (∫ x in U, F x) ≤ ∫ x in U, x ^ 2 * F x := by
  have h₁ : c * mass z ≤ (∫ x in U, F x) := by
    have he : Continuous (fun x => c * exp (z * x)) := by fun_prop
    rw [mass, ← integral_const_mul]
    exact setIntegral_mono_on he.integrableOn_Icc hF.integrableOn_Icc measurableSet_Icc
      fun x hx => (h x hx).1
  have h₂ : (∫ x in U, F x) ≤ mass z := by
    have he : Continuous (fun x => exp (z * x)) := by fun_prop
    exact setIntegral_mono_on hF.integrableOn_Icc he.integrableOn_Icc measurableSet_Icc
      fun x hx => (h x hx).2
  have h₃ : c * moment z ≤ ∫ x in U, x ^ 2 * F x := by
    have hg : Continuous (fun x => x ^ 2 * F x) := by fun_prop
    have he : Continuous (fun x => c * (x ^ 2 * exp (z * x))) := by fun_prop
    rw [moment, ← integral_const_mul]
    refine setIntegral_mono_on he.integrableOn_Icc hg.integrableOn_Icc measurableSet_Icc ?_
    intro x hx
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h x hx).1 (sq_nonneg _)
  have hz := second_mono (show |(0 : ℝ)| ≤ |z| by simp)
  rw [second_zero, second, le_div_iff₀ (mass_pos z)] at hz
  refine ⟨(mul_pos hc (mass_pos z)).trans_le h₁, le_trans ?_ h₃⟩
  linarith only [mul_le_mul_of_nonneg_left hz hc.le, mul_le_mul_of_nonneg_left h₂ hc.le]

end Rati.SLT.SymmetricTilt
