/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalEnvelope

/-! # Normalized mean errors for observable-signal losses -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom

theorem next_small (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 ≤ p) :
    Tendsto (fun n => (∫ ω, nextWeight D Y V S p n ω ∂P) / directEstimate D V p n)
      atTop (𝓝 0) := by
  have hq : 0 ≤ p + 2 := by positivity
  have hg := direct_leading hx hd ht h hq
  have hh := ((coefficient_zero ht h hs).mul_const ((p + 1) / (2 * (p + 3)))).mul hg.mean
  rw [zero_mul, zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [(h.window ht).basic, hg.scale] with n hn hg'
  rw [← next_moment_scale (zero_lt_one.trans hn.2.1) hp]
  unfold nextWeight
  rw [integral_const_mul]
  field_simp

omit [IsProbabilityMeasure P] in
theorem short_small (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 ≤ p) :
    Tendsto (fun n => (∫ ω, shortWeight D Y V S p n ω ∂P) / directEstimate D V p n)
      atTop (𝓝 0) := by
  have hh := (coefficient_zero ht h hs).mul_const (p + 1)
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [(h.window ht).basic] with n hn
  unfold shortWeight
  rw [integral_const_mul, (hx n).short_mean, ← short_scale (zero_lt_one.trans hn.2.1) hp]
  ring

omit [IsProbabilityMeasure P] in
theorem outside_small (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hp : 0 ≤ p) :
    Tendsto (fun n => (∫ ω, outsideWeight D Y V p n ω ∂P) / directEstimate D V p n)
      atTop (𝓝 0) := by
  refine scaled_tilt_small hx ht (C := directEstimate D V p) ?_
  filter_upwards [(h.window ht).basic] with n hn
  exact momentScale_pos (zero_lt_one.trans hn.2.1) hp

end Rati.SLT.DiscountProbe.Local
