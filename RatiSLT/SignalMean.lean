/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalErrors

/-! # Mean signal losses and model probability under the null experiment -/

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

omit [IsProbabilityMeasure P] in
private theorem errors_integrable {n : ℕ} (hx : IsProbeSample P (D n) 0 (Y n))
    (V S : ℕ → ℝ) (p : ℝ) :
    Integrable (shortWeight D Y V S p n) P ∧ Integrable (outsideWeight D Y V p n) P := by
  constructor
  · exact hx.joint_law.integrable_comp_of_integrable (g := fun a =>
      latentCoefficient D V S n * cutoffWidth D V n ^ p *
        (shortEvidence (likelihood (D n) a) (cutoffWidth D V n) / likelihood (D n) a 0))
      Integrable.of_finite
  exact hx.joint_law.integrable_comp_of_integrable (g := fun a =>
    directEstimate D V p n * (Real.exp (tilt (D n) a ^ 2 / 4) / time (D n))) Integrable.of_finite

theorem signal_leading (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 ≤ p)
    (he : ∀ᶠ n in atTop, V n * (1 + S n * allowance (time (D n))) = R n) :
    LeadingWeight P atTop (signalWeight D Y R V S p) (directEstimate D V p) ∧
    RelativeL1 P atTop (signalWeight D Y R V S p) (directWeight D Y V p)
      (directEstimate D V p) := by
  have hf := direct_leading hx hd ht h hp
  have hg := (direct_leading hx hd ht h.relaxed hp).rescale hf.scale (relaxed_scale ht h hp)
  have hw := (short_small hx ht h hs hp).add (outside_small hx ht h hp)
  rw [zero_add] at hw
  have hu : Tendsto (fun n => (∫ ω, shortWeight D Y V S p n ω + outsideWeight D Y V p n ω ∂P)
      / directEstimate D V p n) atTop (𝓝 0) := by
    refine hw.congr fun n => ?_
    obtain ⟨h₁, h₂⟩ := errors_integrable (hx n) V S p
    rw [integral_add h₁ h₂, add_div]
  refine hf.sandwich hg ?_ ?_ ?_ (next_small hx hd ht h hs hp) hu
    (signal_envelope hd ht h hs hp he Y)
  · filter_upwards [he, hs, h.positive, cutoff_valid ht h hs] with n hn hs' hv hv'
    have hr : 0 ≤ R n := hn ▸ mul_nonneg hv.le (add_nonneg zero_le_one
      (mul_nonneg hs' (allowance_pos _).le))
    exact ⟨(hx n).joint_law.integrable_comp_of_integrable
      (g := fun a => R n * signalMoment (R n) (S n) p (likelihood (D n) a) /
        signalScale D V S n) Integrable.of_finite,
      fun ω => div_nonneg (mul_nonneg hr (signalMoment_mem (continuous_likelihood _ _)
        (likelihood_pos _ _) hs' hp hr).1) hv'.2.2.le⟩
  · have hq := direct_leading hx hd ht h (add_nonneg hp zero_le_two)
    filter_upwards [hq.valid, hs, cutoff_valid ht h hs] with n hn hs' hv
    have ha := div_nonneg hs' hv.2.2.le
    exact ⟨hn.1.const_mul _, fun ω => mul_nonneg (mul_nonneg ha (by positivity)) (hn.2 ω)⟩
  exact Eventually.of_forall fun n => (errors_integrable (hx n) V S p).1.add
    (errors_integrable (hx n) V S p).2

theorem signal_equivalent (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 ≤ p) :
    let V := adjustedAtom D R S
    let w := cutoffWidth D V
    Tendsto (fun n => R n * (∫ ω, signalReport D Y R S p n ω ∂P) /
      ((1 + S n * (-Real.log (w n))) * (w n ^ (p + 1) / (p + 1)))) atTop (𝓝 1) := by
  intro V w
  have hh := signal_leading hx hd ht h hs hp (hs.mono fun _ hi => adjusted_eq hi R D)
  refine hh.1.mean.congr' ?_
  filter_upwards [(h.window ht).basic, cutoff_valid ht h hs] with n hn hv
  unfold signalWeight
  rw [integral_div, integral_const_mul, div_div, directEstimate,
    momentScale_eq (zero_lt_one.trans hn.2.1), Real.rpow_add_one hv.1.1.ne',
    mul_comm (w n ^ p), ← mul_div_assoc]
  rfl

theorem nonnull_equivalent (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    let w := cutoffWidth D (adjustedAtom D R S)
    Tendsto (fun n => R n * (∫ ω, nonnull (R n) (S n)
      (likelihood (D n) (fun i => Y n i ω)) ∂P) /
        ((1 + S n * (-Real.log (w n))) * w n)) atTop (𝓝 1) := by
  simpa only [signalReport, signalMoment_zero, zero_add, Real.rpow_one, div_one] using
    signal_equivalent hx hd ht h hs le_rfl

end Rati.SLT.DiscountProbe.Local
