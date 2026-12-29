/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.InverseResponse
import RatiSLT.ResponseEstimator

/-! # Learning derivatives of the half log odds

The signed mean determines the derivatives of the response by a
continuous triangular recursion. At each order only derivatives up
to that order are used. No coefficient of the true model is supplied
to the estimator.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {ω : Ω}
    {H J : ProbePlan} {f g : ℝ → ℝ} {k : ℕ} {s : Stream} {u v : ℝ}
variable {n : ℕ} {a : ℕ → ℝ}

def derivatives (f : ℝ → ℝ) (j : ℕ) := iteratedDeriv j f 0

theorem signedResponse_deriv (hf : AnalyticAt ℝ f 0) :
    deriv (signedResponse f) =ᶠ[𝓝 0]
      deriv f - deriv f * (signedResponse f * signedResponse f) := by
  filter_upwards [hf.eventually_analyticAt] with z hz
  rw [signedResponse, ((deriv_tanh (f z)).comp z hz.differentiableAt.hasDerivAt).deriv,
    ← tanh_sech]
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
  ring

theorem signedResponse_recursion (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    let y := derivatives (signedResponse f)
    y (k + 1) = derivatives f (k + 1) -
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        derivatives f (j + 1) * squareDeriv y (k - j) := by
  have hm := signedResponse_analytic hf
  have hs := hm.mul hm
  have he (i : ℕ) : iteratedDeriv i (signedResponse f * signedResponse f) 0 =
      squareDeriv (derivatives (signedResponse f)) i :=
    iteratedDeriv_mul hm.contDiffAt hm.contDiffAt
  dsimp only [derivatives]
  rw [iteratedDeriv_succ', (signedResponse_deriv hf).iteratedDeriv_eq,
    iteratedDeriv_sub hf.deriv.contDiffAt (hf.deriv.mul hs).contDiffAt,
    iteratedDeriv_mul hf.deriv.contDiffAt hs.contDiffAt]
  simp only [he, iteratedDeriv_succ']

theorem signedResponse_inverse (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    inverseDeriv (derivatives (signedResponse f)) k = derivatives f k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [inverseDeriv, derivatives, signedResponse, Real.artanh_tanh]
    | succ k =>
      have hh := signedResponse_recursion hf k
      dsimp only at hh
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_self, squareDeriv_zero] at hh
      let y := derivatives (signedResponse f)
      have he : 1 - y 0 ^ 2 ≠ 0 := by
        change 1 - (iteratedDeriv 0 (signedResponse f) 0) ^ 2 ≠ 0
        rw [iteratedDeriv_zero, signedResponse, Function.comp_apply, tanh_sech]
        positivity
      rw [inverseDeriv.eq_2, div_eq_iff he]
      have hi (j : Fin k) : inverseDeriv (derivatives (signedResponse f)) (j + 1) =
          derivatives f (j + 1) := ih _ (Nat.succ_lt_succ j.isLt)
      simp only [hi]
      rw [Fin.sum_univ_eq_sum_range (fun j => (k.choose j : ℝ) *
        derivatives f (j + 1) * squareDeriv (derivatives (signedResponse f)) (k - j))]
      linarith only [hh]

def meanDerivEstimate (H : ProbePlan) (n : ℕ) (a : Row n) (k : ℕ) :=
  (H.estimate k n a).value * k.factorial

def logitEstimate (H : ProbePlan) (k n : ℕ) (a : Row n) :=
  inverseDeriv (H.meanDerivEstimate n a) k

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.logit_limit (hx : Follows P (H.readout f) 1 X) (hf : AnalyticAt ℝ f 0) :
    ∀ᵐ ω ∂P, Tendsto (H.inputs X ω) atTop (𝓝 0) → ∀ k, visible (H.inputs X ω) k →
      Tendsto (fun n => H.logitEstimate k n (history X n ω)) atTop
        (𝓝 (iteratedDeriv k f 0)) := by
  filter_upwards [hx.estimate_limit hf] with ω he hd k hk
  have ht (j : ℕ) (hj : j ≤ k) :
      Tendsto (fun n => H.meanDerivEstimate n (history X n ω) j) atTop
        (𝓝 (derivatives (signedResponse f) j)) := by
    have hu := (he hd j (hk.lower hd hj)).mul_const (j.factorial : ℝ)
    simpa only [coefficient, div_mul_cancel₀ _ (by positivity : (j.factorial : ℝ) ≠ 0),
      meanDerivEstimate, derivatives] using hu
  have h₀ : derivatives (signedResponse f) 0 ∈ Ioo (-1 : ℝ) 1 := by
    rw [derivatives, iteratedDeriv_zero, signedResponse]
    exact ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  have h := inverseDeriv_limit (u := fun n => H.meanDerivEstimate n (history X n ω)) h₀ ht
  rw [signedResponse_inverse hf] at h
  exact h

end Rati.SLT.DiscountProbe.ProbePlan
