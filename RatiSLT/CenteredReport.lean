/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CenteredShare
import RatiSLT.BranchContrast
import RatiSLT.CenteredEvidence

/-! # A centered correction to shares of non-null posterior mass

The contrast is linear in the retention rule and zero on constants.
The signed report inside it has mean at most the cutoff width. This
gives an error bound without dividing by the latent prior odds.
-/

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

def logReport (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (n : ℕ) (ω : Ω) :=
  centeredMoment (R n) (S n) (cutoffWidth D (adjustedAtom D R S) n)
    (likelihood (D n) (fun i => Y n i ω))

def logContrast (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (n : ℕ) (u : Ω → ℝ) :=
  centeredShare P u (branchWeight D Y R S 0 n) (logReport D Y R S n) /
    cutoffWidth D (adjustedAtom D R S) n

def nonnullShift (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (n : ℕ) :=
  S n * cutoffWidth D (adjustedAtom D R S) n / (R n * ∫ ω, signalReport D Y R S 0 n ω ∂P)

omit [IsProbabilityMeasure P] in
theorem logReport_integrable {n : ℕ} (hx : IsProbeSample P (D n) 0 (Y n)) (R S : ℕ → ℝ) :
    Integrable (logReport D Y R S n) P :=
  hx.joint_law.integrable_comp_of_integrable
    (g := fun a => centeredMoment (R n) (S n) (cutoffWidth D (adjustedAtom D R S) n)
      (likelihood (D n) a)) Integrable.of_finite

omit [IsProbabilityMeasure P] in
theorem logReport_bound {n : ℕ} (hx : IsProbeSample P (D n) 0 (Y n)) (hr : 0 ≤ R n)
    (hs : 0 ≤ S n) (hw : cutoffWidth D (adjustedAtom D R S) n ∈ Ioc (0 : ℝ) 1)
    (hp : 0 < p) :
    let w := cutoffWidth D (adjustedAtom D R S) n
    (∀ ω, (branchWeight D Y R S 0 n ω - branchWeight D Y R S p n ω / w ^ p) / p ≤
      logReport D Y R S n ω) ∧ (∫ ω, logReport D Y R S n ω ∂P) ≤ w := by
  intro w
  have hh (a : Fin n → Bool) := centered_bounds (continuous_likelihood (D n) a)
    (likelihood_pos _ _) hw.1 hp hr hs hw.2
  refine ⟨fun ω => (hh (fun i => Y n i ω)).1, ?_⟩
  refine le_trans ?_ (hx.short_mean w).le
  have hi := hx.joint_law.integrable_comp_of_integrable (g := fun a =>
    shortEvidence (likelihood (D n) a) w / likelihood (D n) a 0) Integrable.of_finite
  exact integral_mono (logReport_integrable hx R S) hi (fun ω => (hh (fun i => Y n i ω)).2)

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem nonnull_change :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      weightedMean P u (signalReport D Y R S 0 n) - weightedMean P u (branchWeight D Y R S 0 n) =
      nonnullShift P D Y R S n * logContrast P D Y R S n u := by
  filter_upwards [(branch_leading hx hd ht h hs le_rfl).1.sampling, original_pos h hs, hs,
    cutoff_valid ht h hs] with n hf hr hi hw u hu
  let w := cutoffWidth D (adjustedAtom D R S) n
  have he (ω) : signalReport D Y R S 0 n ω =
      signalBoost w (S n) / R n * branchWeight D Y R S 0 n ω +
      S n / R n * logReport D Y R S n ω := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hr.ne', mul_comm]
    exact centered_identity (R n) (S n) w (likelihood (D n) (fun i => Y n i ω))
  rw [hf.signed_change (signal_weight (hx n) hr.le hi le_rfl)
    (logReport_integrable (hx n) R S) he hu, nonnullShift, logContrast, centeredShare]
  have hw' := hw.1.1
  field_simp

theorem branch_scale (hp : 0 ≤ p) :
    let w := cutoffWidth D (adjustedAtom D R S)
    Tendsto (fun n => (∫ ω, branchWeight D Y R S p n ω ∂P) / (w n * w n ^ p))
      atTop (𝓝 (1 / (p + 1))) := by
  have hh := (branch_equivalent hx hd ht h hs hp).div_const (p + 1)
  simpa only [← mul_div_assoc, div_div,
    div_mul_cancel₀ _ (show 0 < p + 1 by positivity).ne'] using hh

theorem logContrast_power (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      let b := weightedMean P u (branchWeight D Y R S 0 n)
      let a := weightedMean P u (branchWeight D Y R S p n)
      |logContrast P D Y R S n u - (b - a) / (p * (p + 1))| < 2 * p := by
  have hf := branch_scale hx hd ht h hs le_rfl
  have hg := branch_scale hx hd ht h hs hp.le
  simp only [Real.rpow_zero, mul_one, zero_add, div_one] at hf
  have hb := ((hf.sub hg).div_const p).const_sub 1
  have h₁ : 1 - (1 - 1 / (p + 1)) / p < p := by
    field_simp
    linarith only [pow_pos hp 3]
  have hc := hg.div_const p
  filter_upwards [(branch_leading hx hd ht h hs le_rfl).1.sampling,
    (branch_leading hx hd ht h hs hp.le).1.sampling, original_pos h hs, hs, cutoff_valid ht h hs,
    hb.eventually (gt_mem_nhds h₁), Metric.tendsto_nhds.mp hc _ hp]
    with n hF hG hr hi hw h₂ h₃ u hu
  obtain ⟨hl, hh⟩ := logReport_bound (hx n) hr.le hi hw.1 hp
  have ha := (hF.centered_bound hu hG (logReport_integrable (hx n) R S)
    hw.1.1 hl hh).trans_lt h₂
  rw [Real.dist_eq] at h₃
  have hm : |weightedMean P u (branchWeight D Y R S 0 n) -
      weightedMean P u (branchWeight D Y R S p n)| ≤ 1 := by
    have hf' := hF.mem hu
    have hg' := hG.mem hu
    rw [abs_le]
    constructor <;> linarith only [hf'.1, hf'.2, hg'.1, hg'.2]
  have hv := (mul_le_of_le_one_right (abs_nonneg _) hm).trans_lt h₃
  rw [← abs_mul, sub_mul, div_div (1 : ℝ), one_div, inv_mul_eq_div, mul_comm (p + 1)] at hv
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add ha hv).trans_eq (two_mul p).symm)

end Rati.SLT.DiscountProbe.Local
