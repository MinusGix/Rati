/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ResponseOrder

/-! # A saturating mismatch separates reward from amplitude

The mismatch z y / (1 + z y) is bounded for every nonnegative
amplitude and input. The response at reward x has slope p = x y
and second derivative -2 p y at zero. These two derivatives
determine the whole response, including the zero-slope case.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {ω : Ω} {H : ProbePlan} {s : Stream}
    {p q x y w z : ℝ} {d : ℕ → ℝ}

def mismatch (y z : ℝ) := y * z / (1 + y * z)

def curve (p y z : ℝ) := p * z / (1 + y * z)

theorem curve_eq (x y z : ℝ) : curve (x * y) y z = x * mismatch y z := by
  rw [curve, mismatch, mul_assoc, mul_div_assoc]

theorem mismatch_bounds (hy : 0 ≤ y) (hz : 0 ≤ z) : mismatch y z ∈ Ico (0 : ℝ) 1 := by
  unfold mismatch
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_one_add _)⟩

theorem mismatch_tendsto (y : ℝ) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => mismatch y (d n)) atTop (𝓝 0) := by
  have h := hd.const_mul y
  have ht := h.div (h.const_add 1) (by simp)
  rw [mul_zero, zero_div] at ht
  exact ht

theorem curve_zero (p y : ℝ) : curve p y 0 = 0 := by simp [curve]

theorem curve_analytic (p y : ℝ) : AnalyticAt ℝ (curve p y) 0 := by
  unfold curve
  exact AnalyticAt.div (f := fun z => p * z) (g := fun z => 1 + y * z)
    (by fun_prop) (by fun_prop) (by simp)

theorem curve_deriv (p y : ℝ) (hz : 1 + y * z ≠ 0) :
    HasDerivAt (curve p y) (p / (1 + y * z) ^ 2) z := by
  have h := ((hasDerivAt_id' z).const_mul p).div
    (((hasDerivAt_id' z).const_mul y).const_add 1) hz
  convert h using 1
  · rfl
  ring

theorem slope (p y : ℝ) : iteratedDeriv 1 (curve p y) 0 = p := by
  rw [iteratedDeriv_one, (curve_deriv p y (by simp : 1 + y * 0 ≠ 0)).deriv]
  simp

theorem curvature (p y : ℝ) : iteratedDeriv 2 (curve p y) 0 = -2 * p * y := by
  have he : deriv (curve p y) =ᶠ[𝓝 0] fun z => p / (1 + y * z) ^ 2 := by
    have hc : Continuous (fun z : ℝ => 1 + y * z) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (by simp : 1 + y * 0 ≠ 0)] with z hz
    exact (curve_deriv p y hz).deriv
  have h := (hasDerivAt_const (0 : ℝ) p).div
    ((((hasDerivAt_id' (0 : ℝ)).const_mul y).const_add 1).pow 2) (by simp)
  rw [show 2 = 1 + (1 : ℕ) by rfl, iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  convert h.deriv using 1
  simp only [Pi.pow_apply]
  ring

theorem curve_unique (h : p = q) (h' : p * y = q * w) : curve p y = curve q w := by
  subst q
  by_cases hp : p = 0
  · ext t
    simp [curve, hp]
  rw [mul_left_cancel₀ hp h']

theorem curve_agrees (hd : Tendsto d atTop (𝓝 0)) :
    agrees d (curve p y) (curve q w) ↔
      (visible d 1 → p = q) ∧ (visible d 2 → p * y = q * w) := by
  constructor
  · intro h
    refine ⟨fun h₁ => by simpa only [slope] using h 1 h₁, fun h₂ => ?_⟩
    have he := h 2 h₂
    rw [curvature, curvature] at he
    linarith
  rintro ⟨h₁, h₂⟩ k hk
  rcases k with _ | _ | k
  · simp only [iteratedDeriv_zero, curve_zero]
  · rw [slope, slope, h₁ hk]
  rw [curve_unique (h₁ (hk.lower hd (by omega))) (h₂ (hk.lower hd (by omega)))]

theorem curve_overlap (hd : Tendsto (H.inputs coord s) atTop (𝓝 0)) :
    s ∈ (H.readout (curve p y)).overlapSet 1 (H.readout (curve q w)) 1 ↔
      (visible (H.inputs coord s) 1 → p = q) ∧
      (visible (H.inputs coord s) 2 → p * y = q * w) :=
  (readout_overlap hd (curve_analytic _ _) (curve_analytic _ _)).trans (curve_agrees hd)

end Rati.SLT.DiscountProbe.Saturating
