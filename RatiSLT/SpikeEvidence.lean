/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeLower
import RatiSLT.SpikeUpper

/-! # When the evidence for the alternatives exceeds the prior atom

A positive learning coefficient makes this event polynomially rare.
Its probability times the second moment of a nearby likelihood ratio
can therefore be kept small even when tK grows like log t.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}

theorem Experiment.high_evidence (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (ht : 0 ≤ t) (hc : 0 < c) (hp : 0 < p) {d : ℝ}
    (hl : laplaceIntegral μ S (fun w => c * K w) t ≤ Real.exp (-d)) :
    P.real {ω | (∫ w in S, F ω w ∂μ) ≤ 1}ᶜ ≤ M / Real.exp (p * d) := by
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  have hi := integrableOn_exp_of_le (L := fun w => -(t * (c * K w))) hS hμ (by fun_prop)
    (M := 0) (fun w hw => neg_nonpos.mpr (mul_nonneg ht (mul_nonneg hc.le (h₀ w hw))))
  have he := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
    h.moment.1 (Real.exp (p * d))
  rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (he.trans h.moment.2)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h.upper, (h.total hS Subset.rfl hμ).prod_right_ae] with ω hω hj
  intro hbad
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_gt fun hd => hbad ?_) hp.le)
  have hu := setIntegral_mono_on (f := F ω) hj (hi.const_mul (Real.exp (D ω))) hS
    (fun w hw => by rw [← Real.exp_add, ← sub_eq_add_neg]; exact hω w hw)
  rw [integral_const_mul] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_one_iff]
  linarith

variable {l m : ℝ}

theorem evidence_scale (h : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hc : 0 < c) :
    ∀ᶠ t in atTop, laplaceIntegral μ S (fun w => c * K w) t ≤
      Real.exp (-(l / 2 * Real.log t)) := by
  obtain ⟨_, _, B, hB, hu⟩ := uniform_laplace_bounds
    (h.mul_unit (u := fun _ => c) h₀ hc hc (fun _ _ => ⟨le_rfl, le_rfl⟩))
    hS hμ (measurable_const.mul hK) (fun w hw => mul_nonneg hc.le (h₀ w hw))
  have he := (power_mul_scale m (half_lt_self hl)).const_mul B
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop (2 : ℝ)] with t ht ht'
  have hp : 0 < t := by linarith
  refine (hu t ht').2.trans ?_
  rw [mul_comm (l / 2), Real.exp_neg, Real.exp_mul, Real.exp_log hp,
    ← one_div, le_div_iff₀ (by positivity)]
  linarith

theorem second_at_cutoff (hl : 0 < l) (hp : 0 < p) (hC : 0 < C) :
    ∃ d > (0 : ℝ), ∀ᶠ t in atTop, ∀ x ≤ cutoff d t,
      4 * Real.exp (C * (t * x)) * (M / Real.exp (p * (l / 2 * Real.log t))) ≤ 1 := by
  let a := p * l / 4
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a / C, by positivity, ?_⟩
  have ht : Tendsto (fun t : ℝ => Real.exp (a * Real.log t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop ha)
  filter_upwards [ht.eventually (eventually_ge_atTop (4 * M)),
    eventually_gt_atTop (0 : ℝ)] with t hn ht'
  intro x hx
  have hu : C * (t * x) ≤ a * Real.log t := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx ht'.le) hC.le).trans_eq ?_
    unfold cutoff
    field_simp
  rw [← mul_div_assoc, div_le_one (Real.exp_pos _), show p * (l / 2 * Real.log t) =
    a * Real.log t + a * Real.log t by unfold a; ring, Real.exp_add]
  refine le_trans ?_ (mul_le_mul hn (Real.exp_le_exp.mpr hu)
    (Real.exp_pos _).le (Real.exp_pos _).le)
  exact le_of_eq (by ring)

end Rati.SLT.Spike
