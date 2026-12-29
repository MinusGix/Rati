/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Smoothing tests on a count

Three averages on translates of the same interval turn any
continuous bounded test into a test with a uniform third
derivative bound. Averaging a finite probability kernel preserves
the exact total mass.
-/

@[expose] public section
noncomputable section
namespace Rati.Math.MovingAverage
open Set Real

variable {h x b : ℝ} {f g : ℝ → ℝ}

/-- Uniformly average over a forward interval of width h. -/
def box (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := (∫ t in x..x + h, f t) / h

def step (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f (x + h) - f x) / h

theorem box_const (hh : 0 < h) (x c : ℝ) : box h (fun _ => c) x = c := by
  rw [box, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  field_simp

theorem box_mono (hh : 0 < h) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ t ∈ Icc x (x + h), f t ≤ g t) : box h f x ≤ box h g x :=
  div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on (le_add_of_nonneg_right hh.le)
      (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hle) hh.le

theorem box_bound (hh : 0 < h) (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ b) (x : ℝ) : |box h f x| ≤ b := by
  rw [abs_le]
  exact ⟨(box_const hh x (-b)).symm.le.trans
    (box_mono hh continuous_const hf fun t _ => (abs_le.mp (hb t)).1),
    (box_mono hh hf continuous_const fun t _ => (abs_le.mp (hb t)).2).trans_eq
      (box_const hh x b)⟩

theorem step_bound (hh : 0 < h) (hb : ∀ x, |f x| ≤ b) (x : ℝ) :
    |step h f x| ≤ 2*b/h := by
  rw [step, abs_div, abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ hh.le
  exact (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (two_mul b).symm)

theorem box_deriv (h : ℝ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (box h f) (step h f x) x := by
  let F (t : ℝ) := ∫ u in (0:ℝ)..t, f u
  have hF (t) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have he : box h f = fun t => (F (t+h) - F t) / h := by
    funext t
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 t) (hf.intervalIntegrable t (t+h))
    rw [box, show F (t+h) - F t = ∫ u in t..t+h, f u from by unfold F; linarith]
  rw [he]
  simpa [Function.comp_def, step] using
    (((hF (x + h)).comp x ((hasDerivAt_id' x).add_const h)).sub (hF x)).div_const h

theorem box_cont (h : ℝ) (hf : Continuous f) : Continuous (box h f) :=
  continuous_iff_continuousAt.mpr fun x => (box_deriv h hf x).continuousAt

theorem step_deriv (h : ℝ) (hf : ∀ t, HasDerivAt f (g t) t) (x : ℝ) :
    HasDerivAt (step h f) (step h g x) x := by
  unfold step
  simpa [Function.comp_def] using
    (((hf (x + h)).comp x ((hasDerivAt_id' x).add_const h)).sub (hf x)).div_const h

theorem box_sum {I : Type*} [Fintype I] (g : I → ℝ → ℝ) (w : I → ℝ)
    (hg : ∀ i, Continuous (g i)) (h x : ℝ) :
    box h (fun t => ∑ i, w i * g i t) x = ∑ i, w i * box h (g i) x := by
  rw [box, intervalIntegral.integral_finsetSum (f := fun i t => w i * g i t)
    (fun i _ => (continuous_const.mul (hg i)).intervalIntegrable _ _), Finset.sum_div]
  simp only [intervalIntegral.integral_const_mul, box, mul_div_assoc]

/-- Integrating a derivative bound over a radius. -/
theorem radius_bound {f g : ℝ → ℝ} {x r c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ t, HasDerivAt f (g t) t) (hx : f x = 0)
    (hb : ∀ t, |t - x| ≤ r → |g t| ≤ c) (y : ℝ) (hy : |y - x| ≤ r) :
    |f y| ≤ c * r := by
  have hm (t : ℝ) : |t - x| ≤ r ↔ t ∈ Icc (x-r) (x+r) := by
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  have ht := (convex_Icc (x-r) (x+r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := g) (fun t _ => (hd t).hasDerivWithinAt)
    (C := c) (fun t h => by rw [Real.norm_eq_abs]; exact hb t ((hm t).mpr h))
    ((hm x).mp (by simpa using (abs_nonneg _).trans hy)) ((hm y).mp hy)
  rw [hx, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hy hc)

/-- A quadratic Taylor bound. A uniform constant suffices here. -/
theorem quadratic {u v w : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt f (u t) t) (hv : ∀ t, HasDerivAt u (v t) t)
    (hw : ∀ t, HasDerivAt v (w t) t) (hb : ∀ t, |w t| ≤ b) (x : ℝ)
    {r : ℝ} (y : ℝ) (hy : |y| ≤ r) :
    |f (x+y) - (f x + u x * y + v x / 2 * y ^ 2)| ≤ b * r ^ 3 := by
  have hr := (abs_nonneg y).trans hy
  have hp := (abs_nonneg _).trans (hb x)
  have h₁ := radius_bound (x := x) (r := r) hp (fun t => (hw t).sub_const (v x))
    (sub_self _) (fun t _ => hb t)
  have hd (t : ℝ) : HasDerivAt (fun z => u z - u x - v x * (z-x)) (v t - v x) t := by
    simpa [Pi.sub_def] using
      ((hv t).sub_const (u x)).sub (((hasDerivAt_id' t).sub_const x).const_mul (v x))
  have h₂ := radius_bound (x := x) (r := r) (mul_nonneg hp hr) hd (by simp) h₁
  have he (t : ℝ) : HasDerivAt (fun z => f z - (f x + u x * (z-x) + v x / 2 * (z-x) ^ 2))
      (u t - u x - v x * (t - x)) t := by
    have h' := (hasDerivAt_id' t).sub_const x
    convert (hu t).sub (((h'.const_mul (u x)).const_add (f x)).add
      ((h'.pow 2).const_mul (v x / 2))) using 1
    ring
  have ha := radius_bound (x := x) (r := r) (mul_nonneg (mul_nonneg hp hr) hr)
    he (by simp) h₂ (x+y) (by simpa using hy)
  simpa only [add_sub_cancel_left, show b * r * r * r = b * r ^ 3 by ring] using ha

def smooth (h : ℝ) (f : ℝ → ℝ) := box h (box h (box h f))

/-- Both constants are independent of the initial test. -/
theorem smooth_quadratic (hh : 0 < h) (hf : Continuous f)
    (hb : ∀ t, |f t| ≤ 1) (x : ℝ) :
    ∃ a b : ℝ, |b| ≤ 2 / h ^ 2 ∧ ∀ r y : ℝ, |y| ≤ r →
      |smooth h f (x+y) - (smooth h f x + a * y + b * y ^ 2)| ≤ 8 / h ^ 3 * r ^ 3 := by
  have h₁ := box_deriv h (box_cont h (box_cont h hf))
  have h₂ := step_deriv h (box_deriv h (box_cont h hf))
  have h₃ := step_deriv h (step_deriv h (box_deriv h hf))
  refine ⟨_, _, ?_, fun _ _ hy => quadratic h₁ h₂ h₃ ?_ x _ hy⟩
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right (step_bound hh (step_bound hh
      (box_bound hh hf hb)) x) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  intro t
  exact (step_bound hh (step_bound hh (step_bound hh hb)) t).trans_eq (by ring)

theorem box_translate (h : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    box h f (x+y) = box h (fun t => f (t+y)) x := by
  rw [box, box, intervalIntegral.integral_comp_add_right, add_right_comm x y h]

theorem smooth_sum {I : Type*} [Fintype I] (g : I → ℝ → ℝ) (w : I → ℝ)
    (hg : ∀ i, Continuous (g i)) (h x : ℝ) :
    smooth h (fun t => ∑ i, w i * g i t) x = ∑ i, w i * smooth h (g i) x := by
  unfold smooth
  rw [show box h (fun t => ∑ i, w i * g i t) = (fun x => ∑ i, w i * box h (g i) x)
       from funext (box_sum g w hg h),
    show box h (fun t => ∑ i, w i * box h (g i) t) =
      (fun x => ∑ i, w i * box h (box h (g i)) x) from
        funext (box_sum (fun i => box h (g i)) w (fun i => box_cont h (hg i)) h)]
  exact box_sum (fun i => box h (box h (g i))) w (fun i => box_cont h (box_cont h (hg i))) h x

theorem smooth_translate (h : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    smooth h f (x+y) = smooth h (fun t => f (t+y)) x := by
  unfold smooth
  simp_rw [box_translate h _ x y, box_translate h (box h f) _ y, box_translate h f _ y]

theorem smooth_const (hh : 0 < h) (x c : ℝ) : smooth h (fun _ => c) x = c := by
  unfold smooth
  have he : box h (fun _ => c) = (fun _ => c) := funext fun t => box_const hh t c
  rw [he, he, he]

theorem smooth_lower (hh : 0 < h) (hf : Continuous f)
    (hb : ∀ t ∈ Icc x (x + 3 * h), b ≤ f t) : b ≤ smooth h f x := by
  refine (smooth_const hh x b).symm.le.trans (box_mono hh
    (box_cont h (box_cont h continuous_const)) (box_cont h (box_cont h hf)) ?_)
  intro t ht
  apply box_mono hh (box_cont h continuous_const) (box_cont h hf)
  intro u hu
  apply box_mono hh continuous_const hf
  intro v hv
  exact hb v ⟨ht.1.trans (hu.1.trans hv.1), by linarith only [ht.2, hu.2, hv.2]⟩

end Rati.Math.MovingAverage
