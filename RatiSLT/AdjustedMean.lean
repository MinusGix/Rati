/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.WeightMixture
import RatiSLT.AdjustedTail
import RatiSLT.RecordCurves

/-! # The full moment is close in relative L¹ to a sum of two direct weights -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory

def directWeight (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (V : ℕ → ℝ)
    (p : ℝ) (n : ℕ) (ω : Ω) := V n * momentReport D Y V p n ω

def fullReport (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (R S : ℕ → ℝ)
    (p : ℝ) (n : ℕ) (ω : Ω) :=
  Atom.fullMoment (R n) (S n) p (likelihood (D n) (fun i => Y n i ω))

def fullWeight (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (R S : ℕ → ℝ)
    (p : ℝ) (n : ℕ) (ω : Ω) := R n * fullReport D Y R S p n ω

def directEstimate (D : Design) (V : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  momentScale (atomPrecision D V n) p

def fullEstimate (D : Design) (V S : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  combinedScale (atomPrecision D V n) (S n) p

def mixedReport (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (V S : ℕ → ℝ)
    (p : ℝ) (n : ℕ) (ω : Ω) :=
  directWeight D Y V p n ω + S n / p * directWeight D Y V 0 n ω

def tailWeight (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (V S : ℕ → ℝ)
    (p : ℝ) (n : ℕ) (ω : Ω) :=
  fullEstimate D V S p n * (Real.exp (statistic D Y n ω ^ 2 / 4) / time (D n))

theorem direct_leading (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hp : 0 ≤ p) :
    LeadingWeight P atTop (directWeight D Y V p) (directEstimate D V p) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [(h.window ht).basic] with n hn
    exact momentScale_pos (zero_lt_one.trans hn.2.1) hp
  · filter_upwards [h.positive] with n hn
    exact ⟨(momentReport_integrable (hx n) V p).const_mul _,
      fun ω => mul_nonneg hn.le (momentReport_nonneg hn.le p ω)⟩
  have hh := (direct_moving hx hd ht h hp).mul_const (p + 1)
  rw [div_mul_cancel₀ _ (by positivity)] at hh
  simpa only [directWeight, directEstimate, momentScale, integral_const_mul, momentReport,
    div_div_eq_mul_div, div_mul_eq_mul_div] using hh

omit [IsProbabilityMeasure P] in
theorem scaled_tilt_small (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {C : ℕ → ℝ} (hc : ∀ᶠ n in atTop, 0 < C n) :
    Tendsto (fun n => (∫ ω, C n * (Real.exp (statistic D Y n ω ^ 2 / 4) / time (D n)) ∂P) /
      C n) atTop (𝓝 0) := by
  have hm := (tendsto_const_nhds (x := √2)).div_atTop (time_top (n := id) ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [hc] with n hn
    exact div_nonneg (integral_nonneg fun _ => mul_nonneg hn.le
      (div_nonneg (Real.exp_pos _).le (time_pos _).le)) hn.le
  filter_upwards [hc] with n hn
  unfold statistic
  rw [integral_const_mul, mul_div_cancel_left₀ _ hn.ne', integral_div,
    (hx n).integral_joint (fun a => Real.exp (tilt (D n) a ^ 2 / 4))]
  exact div_le_div_of_nonneg_right (tilt_exp _) (time_pos _).le

omit [IsProbabilityMeasure P] in
theorem tail_small (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    Tendsto (fun n => (∫ ω, tailWeight D Y V S p n ω ∂P) / fullEstimate D V S p n)
      atTop (𝓝 0) := by
  refine scaled_tilt_small hx ht (C := fullEstimate D V S p) ?_
  filter_upwards [(h.window ht).basic, hs] with n hn hi
  exact combinedScale_pos (zero_lt_one.trans hn.2.1) hi hp

theorem full_leading (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p)
    (he : ∀ᶠ n in atTop, V n * (1 + S n * allowance (time (D n))) = R n) :
    LeadingWeight P atTop (fullWeight D Y R S p) (fullEstimate D V S p) ∧
    RelativeL1 P atTop (fullWeight D Y R S p) (mixedReport D Y V S p) (fullEstimate D V S p) := by
  have hf := direct_leading hx hd ht h hp.le
  have hg := direct_leading hx hd ht h le_rfl
  have ha : ∀ᶠ n in atTop, 0 ≤ S n / p := hs.mono fun _ hi => div_nonneg hi hp.le
  have hf' := (direct_leading hx hd ht h.relaxed hp.le).rescale hf.scale
    (relaxed_scale ht h hp.le)
  have hg' := (direct_leading hx hd ht h.relaxed le_rfl).rescale hg.scale
    (relaxed_scale ht h le_rfl)
  have hv := hf.small_component hg ha (momentScale_small ht h hp)
  have hw := tail_small hx ht h hs hp
  refine (hf.mix hg ha).sandwich (hf'.mix hg' ha) ?_ ?_ ?_ hv hw ?_
  · filter_upwards [he, hs, h.positive] with n hn hs' hv'
    have hr : 0 ≤ R n := hn ▸ mul_nonneg hv'.le (add_nonneg zero_le_one
      (mul_nonneg hs' (allowance_pos _).le))
    exact ⟨(hx n).joint_law.integrable_comp_of_integrable
      (g := fun a => R n * Atom.fullMoment (R n) (S n) p (likelihood (D n) a))
      Integrable.of_finite, fun ω => mul_nonneg hr
        (Atom.fullMoment_mem (continuous_likelihood _ _) (likelihood_pos _ _) hs' hp hr).1.le⟩
  · filter_upwards [hf.valid, ha] with n hn hi
    exact ⟨hn.1.const_mul _, fun ω => mul_nonneg hi (hn.2 ω)⟩
  · exact Eventually.of_forall fun n => (hx n).joint_law.integrable_comp_of_integrable
      (g := fun a => fullEstimate D V S p n * (Real.exp (tilt (D n) a ^ 2 / 4) / time (D n)))
      Integrable.of_finite
  filter_upwards [adjusted_pointwise hd ht h hs hp he] with n hn ω
  exact hn (fun i => Y n i ω)

end Rati.SLT.DiscountProbe.Local
