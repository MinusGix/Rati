/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalScale

/-! # Pointwise control of posterior signal moments -/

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

def signalReport (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (R S : ℕ → ℝ)
    (p : ℝ) (n : ℕ) (ω : Ω) :=
  signalMoment (R n) (S n) p (likelihood (D n) (fun i => Y n i ω))

def signalWeight (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (R V S : ℕ → ℝ)
    (p : ℝ) (n : ℕ) (ω : Ω) :=
  R n * signalReport D Y R S p n ω / signalScale D V S n

def nextWeight (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (V S : ℕ → ℝ)
    (p : ℝ) (n : ℕ) (ω : Ω) :=
  latentCoefficient D V S n * ((cutoffWidth D V n ^ 2)⁻¹ / 2) * directWeight D Y V (p + 2) n ω

def shortWeight (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (V S : ℕ → ℝ)
    (p : ℝ) (n : ℕ) (ω : Ω) :=
  let F := likelihood (D n) (fun i => Y n i ω)
  latentCoefficient D V S n * cutoffWidth D V n ^ p * (shortEvidence F (cutoffWidth D V n) / F 0)

def outsideWeight (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (V : ℕ → ℝ)
    (p : ℝ) (n : ℕ) (ω : Ω) :=
  directEstimate D V p n * (Real.exp (statistic D Y n ω ^ 2 / 4) / time (D n))

omit [MeasurableSpace Ω] in
theorem signal_envelope (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 ≤ p)
    (he : ∀ᶠ n in atTop, V n * (1 + S n * allowance (time (D n))) = R n)
    (Y : (n : ℕ) → Fin n → Ω → Bool) :
    ∀ᶠ n in atTop, ∀ ω,
      directWeight D Y V p n ω - nextWeight D Y V S p n ω ≤ signalWeight D Y R V S p n ω ∧
      signalWeight D Y R V S p n ω ≤ directWeight D Y (relaxedOdds D V) p n ω +
        (shortWeight D Y V S p n ω + outsideWeight D Y V p n ω) := by
  filter_upwards [he, (h.window ht).basic, hs, ht.eventually (eventually_ge_atTop 1),
    signal_budget ht h hs hp, middle_factor hd ht h, cutoff_valid ht h hs,
    (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_ge_atTop 1)]
    with n hn hb hs' ht' hm hk hw hl ω
  let a := fun i => Y n i ω
  let F := likelihood (D n) a
  let w := cutoffWidth D V n
  let B := signalScale D V S n
  let E := Real.exp (tilt (D n) a ^ 2 / 4) / time (D n)
  have hv := hb.2.2.2
  have hr : 0 ≤ R n := hn ▸ mul_nonneg hv.le (add_nonneg zero_le_one
    (mul_nonneg hs' (allowance_pos _).le))
  have hW : 0 ≤ relaxedOdds D V n := mul_nonneg hv.le (zero_le_one.trans hl)
  have hc : Continuous F := continuous_likelihood _ _
  have hf : ∀ x, 0 < F x := likelihood_pos _ _
  have hB : 0 < B := hw.2.2
  have hw₀ : 0 < w := hw.1.1
  have hE : 0 ≤ E := div_nonneg (Real.exp_pos _).le (time_pos _).le
  have ht₀ : 0 < directEstimate D V p n := momentScale_pos (zero_lt_one.trans hb.2.1) hp
  change scaledMoment (V n) p F - S n / B * ((w ^ 2)⁻¹ / 2) * scaledMoment (V n) (p + 2) F ≤
      R n * signalMoment (R n) (S n) p F / B ∧
    R n * signalMoment (R n) (S n) p F / B ≤ scaledMoment (relaxedOdds D V n) p F +
      (S n / B * w ^ p * (shortEvidence F w / F 0) + directEstimate D V p n * E)
  constructor
  · have hlo := signal_lower hc hf hs' hr hv.le hp hw₀ hw.1.2
      (le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (factor_upper (hd n) ht' a) hs')) hv.le) hn.le)
    rw [le_div_iff₀ hB]
    refine le_trans (le_of_eq ?_) hlo
    change _ = B * _ - _
    field_simp
  rcases le_total (tilt (D n) a ^ 2 / 4) (middleLimit D V n) with ha | ha
  · have hhi := signal_upper hc hf hs' hr hW hp hw₀ hw.1.2
      (hn.symm.trans_le (relaxed_bound hv.le hs' hl (hk a ha)))
    rw [← add_assoc]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg ht₀.le hE))
    rw [div_le_iff₀ hB]
    refine hhi.trans_eq ?_
    change B * _ + _ = _
    field_simp
  have hu := mul_le_of_le_one_right hr (signalMoment_mem hc hf hs' hp hr).2
  refine (div_le_div_of_nonneg_right hu hB.le).trans ?_
  rw [hn] at hm
  refine hm.trans (le_add_of_nonneg_of_le (scaledMoment_nonneg _ _ hW _) ?_)
  have hn' := shortEvidence_nonneg (fun x => (hf x).le) hw₀.le
  have h₀ := hf 0
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ha) (time_pos _).le) ht₀.le)

end Rati.SLT.DiscountProbe.Local
