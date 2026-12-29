/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ResponseOrder
import RatiSLT.AdaptiveContrast
import Rati.Learning.ResponseRecovery

/-! # Learning the derivatives of the conditional action mean

One sequence of finite-record estimates works for every analytic
response near zero. Almost surely it recovers every Taylor coefficient
whose order has infinite squared strength on the observed history.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {ω : Ω}
    {H J : ProbePlan} {f g : ℝ → ℝ} {k : ℕ} {s : Stream} {u v : ℝ}
variable {n : ℕ} {a : ℕ → ℝ}

/-- The expected sign of the action as a function of the input. -/
def signedResponse (f : ℝ → ℝ) := Real.tanh ∘ f

theorem signedResponse_analytic (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (signedResponse f) 0 := by
  have ha : AnalyticAt ℝ Real.tanh (f 0) := by
    rw [show Real.tanh = fun z => Real.sinh z / Real.cosh z from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.analyticAt_sinh.div Real.analyticAt_cosh (Real.cosh_pos _).ne'
  exact ha.comp hf

/-- A finite-history estimate. The inputs may alternatively be supplied
directly, as a prefix of the measured probe sequence. -/
def estimate (H : ProbePlan) (k n : ℕ) (a : Row n) : Triangular.Estimate :=
  (moments (fun i => if h : i < n then H.pick i (initial h.le a) else 0)
    (fun i => if h : i < n then sign (a ⟨i, h⟩) else 0)).fit n k

def signs (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) := sign (X i ω)

theorem estimate_eq (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (k n : ℕ) :
    H.estimate k n (history X n ω) = (moments (H.inputs X ω) (signs X ω)).fit n k := by
  refine moments_fit_congr (fun i hi => ?_) (fun i hi => ?_) k
  · rw [dite_eq_left hi]
    rfl
  rw [dite_eq_left hi]
  rfl

def monomial (H : ProbePlan) (k : ℕ) := H.readout (· ^ k)

theorem monomial_clock (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (k n : ℕ) :
    (H.monomial k).timePath X n ω = ProbeResponse.clock (H.inputs X ω) k n := by
  induction n with
  | zero => simp [timePath, clock, info, strength, ProbeResponse.clock, Occupation.mass]
  | succ n ih =>
    rw [time_succ, ih, ProbeResponse.clock, ProbeResponse.clock, Occupation.mass_succ,
      ← add_assoc]
    rfl

theorem monomial_contrast (H : ProbePlan) (f : ℝ → ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (k n : ℕ) :
    (H.readout f).contrastPath 1 (H.monomial k) X n ω =
      noise (H.inputs X ω) (signs X ω) (signedResponse f) k n := by
  rw [contrast_eq]
  simp only [readout, mul_one]
  rfl

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.response_control (hx : Follows P (H.readout f) 1 X) :
    ∀ᵐ ω ∂P, ∀ k, controlled (H.inputs X ω) (signs X ω) (signedResponse f) k := by
  refine ae_all_iff.mpr fun k => ?_
  filter_upwards [(hx.contrast_bound (H.monomial k)).ae_bound
    ((H.monomial k).time_ge X) (by norm_num : (2 : ℝ) < 3)] with ω hw
  obtain ⟨C, hc, he⟩ := hw
  refine ⟨_, Real.sqrt_nonneg (C + 3), fun n => envelope_bound (ProbeResponse.clock_ge _ _ _)
    hc ?_⟩
  simpa only [monomial_clock, monomial_contrast] using he n

/-- Simultaneous over all orders, with no assumption on the speed
or regularity of the realized input sequence. -/
theorem Follows.estimate_limit (hx : Follows P (H.readout f) 1 X) (hf : AnalyticAt ℝ f 0) :
    ∀ᵐ ω ∂P, Tendsto (H.inputs X ω) atTop (𝓝 0) → ∀ k, visible (H.inputs X ω) k →
      Tendsto (fun n => (H.estimate k n (history X n ω)).value)
        atTop (𝓝 (coefficient (signedResponse f) k)) := by
  filter_upwards [hx.response_control] with ω hw hd k hk
  simp only [estimate_eq]
  exact recover_analytic hd hk (signedResponse_analytic hf) hw

end Rati.SLT.DiscountProbe.ProbePlan
