/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryBoundary
import RatiSLTExamples.HistoryMoments
import RatiSLTExamples.HistoryUpper

/-!
# Sharp direct and latent reward rates with an unobserved speed

At true signal zero, in probability and in frequentist expectation,
the direct reward has squared cost of order 1/B and the latent one
has cost of order 1/log B, where B is cumulative information at b.
The speed gap has order 1/log n in both models when its sublevel
exponent is positive. The two logarithms differ at criticality.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter SingularLearningTheory ProbeRates BinaryEvidence Asymptotics
open scoped ENNReal

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {p q b : ℝ}

theorem reference_eq (n : ℕ) : reference n = fair n := by
  change Rati.Learning.ProbDist.pi (Y := fun _ : Fin n => Bool)
    (fun _ => choice (0 * 0)) = _
  simp only [zero_mul, fair]

/-- Uniform upper bounds, without any sublevel hypothesis on the speed prior. -/
theorem endpoint_mean_upper :
    ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∀ (b : ℝ), b ≤ 1/2 →
      ∀ n, 1 ≤ n → 4 ≤ logSize n → 1 < endpointStrength b n →
      ∀ ν : (Fin n → Bool) → Measure ℝ, (∀ a, IsFiniteMeasure (ν a)) →
      (∀ a, ∀ᵐ α ∂ν a, α ∈ Icc 0 b) →
      (reference n).expect (fun a => fullDirect (ν a) n a) ≤ C / endpointStrength b n ∧
      (reference n).expect (fun a => fullLatent (ν a) n a) ≤
        D / Real.log (endpointStrength b n) := by
  obtain ⟨C, hC, hc⟩ := endpoint_signal_mean (f := id) ShiftedQuadratic.square_exponents
    measurableSet_Icc isCompact_Icc.measure_lt_top.ne measurable_id (fun _ hw => abs_le.mpr hw)
  obtain ⟨B, hB, hd⟩ := endpoint_signal_mean (f := fun w : W => w 0 * w 1)
    product_exponents box_measurable box_finite (by fun_prop) (fun _ hw => abs_prod_le hw)
  refine ⟨C, hC, 8 + 2*B, by positivity, fun b hb n hn hl he ν hν ha => ?_⟩
  have hs (a) : ∀ᵐ α ∂ν a, α ∈ speeds :=
    (ha a).mono fun _ h => ⟨h.1, h.2.trans hb⟩
  have hu (a) : ∀ᵐ α ∂ν a, α ≤ b := (ha a).mono fun _ h => h.2
  have hh (a) : IsLocallyFiniteMeasure (ν a) := by have := hν a; infer_instance
  have hd' (a) : fullDirect (ν a) n a = direct (ν a) a := by
    have := hν a
    exact jointCost_eq (hs a) isCompact_Icc.measure_lt_top.ne measurable_id square_integrable a
  have hl' (a) : fullLatent (ν a) n a = latent (ν a) a := by
    have := hν a
    exact jointCost_eq (hs a) box_finite (by fun_prop) box_integrable a
  simp_rw [reference_eq, hd', hl']
  have hp := zero_lt_one.trans he
  refine ⟨hc b hb n hn hl hp ν hh hu, ?_⟩
  refine coordinate_mean_bound (fair n) (fun a => blend (ν a) a)
    (fun a => @continuous_blend n (ν a) (hh a) a) (fun _ => blend_nonneg _ _) hB he ?_
  simpa only [mixedCost, base_fun, mul_pow] using hd b hb n hn hl hp ν hh hu

variable (hν : HasLLCExponentsOn ν univ (UnknownSpeed.speedGap b) p q)
  (hb : b ≤ 1 / 2) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b)

include hν hb ha

theorem direct_log_rate :
    HasLogRate reference (fullDirect ν) (fun n => (endpointStrength b n)⁻¹) :=
  signal_log_rate (f := id) ShiftedQuadratic.square_exponents (by norm_num)
    measurableSet_Icc isCompact_Icc.measure_lt_top.ne measurable_id hν hb
    (fun _ hw => abs_le.mpr hw) ha

theorem latent_log_rate :
    HasLogRate reference (fullLatent ν) (fun n => (Real.log (endpointStrength b n))⁻¹) := by
  have hw : HasLLCExponentsOn (weightedPrior volume (fun w : W => w 0 ^ 2)) box
      (fun w => (w 0 * w 1) ^ 2) (1/2) 1 := by
    simpa only [prior_two, mul_pow, base_fun] using base_weighted
  have ht := decision_log_rate (f := fun w : W => w 0 * w 1)
    (g := fun w => w 0 ^ 2) product_exponents (by norm_num) box_measurable box_finite
    (by fun_prop) hν hb (fun _ hw => abs_prod_le hw) ha (by fun_prop)
    (fun _ => sq_nonneg _) hw (by norm_num) (prior_two ▸ prior_finite (a := 2) (by norm_num))
  simpa only [changeScale, sub_self, Real.rpow_zero, one_mul,
    show (1 : ℝ)-2 = -1 by norm_num, Real.rpow_neg_one, fullLatent] using ht

theorem gap_rates (hp : 0 < p) :
    HasLogRate reference (gapMoment volume (Icc (-1 : ℝ) 1) id ν b 1)
      (fun n => (Real.log n)⁻¹) ∧
    HasLogRate reference (gapMoment volume box (fun w => w 0 * w 1) ν b 1)
      (fun n => (Real.log n)⁻¹) := by
  simp_rw [← Real.rpow_neg_one]
  exact ⟨gap_log_rate (f := id) ShiftedQuadratic.square_exponents (by norm_num)
    measurableSet_Icc isCompact_Icc.measure_lt_top.ne measurable_id hν hb
    (fun _ hw => abs_le.mpr hw) ha hp zero_le_one,
    gap_log_rate (f := fun w : W => w 0 * w 1) product_exponents (by norm_num)
      box_measurable box_finite (by fun_prop) hν hb (fun _ hw => abs_prod_le hw) ha hp
        zero_le_one⟩

theorem reward_mean_orders :
    ((fun n => (reference n).expect (fullDirect ν n)) =Θ[atTop]
      fun n => (endpointStrength b n)⁻¹) ∧
    ((fun n => (reference n).expect (fullLatent ν n)) =Θ[atTop]
      fun n => (Real.log (endpointStrength b n))⁻¹) := by
  obtain ⟨C, _, D, _, hu⟩ := endpoint_mean_upper
  have he := (eventually_ge_atTop (1 : ℕ)).and
    ((logSize_atTop.eventually (eventually_ge_atTop 4)).and
      ((endpoint_atTop hb).eventually (eventually_gt_atTop 1)))
  have hm := he.mono fun n hn =>
    hu b hb n hn.1 hn.2.1 hn.2.2 (fun _ => ν) (fun _ => inferInstance) (fun _ => ha)
  refine ⟨(direct_log_rate hν hb ha).mean_order (C := C) ?_,
    (latent_log_rate hν hb ha).mean_order (C := D) ?_⟩
  · exact hm.mono fun n hn => by simpa only [div_eq_mul_inv] using hn.1
  · exact hm.mono fun n hn => by simpa only [div_eq_mul_inv] using hn.2

theorem reward_rates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Bool} (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    HasRateInProbability P (fun n ω => fullDirect ν n (history X n ω))
      (fun n => (endpointStrength b n)⁻¹) ∧
    HasRateInProbability P (fun n ω => fullLatent ν n (history X n ω))
      (fun n => (Real.log (endpointStrength b n))⁻¹) :=
  ⟨history_rate hiid (direct_log_rate hν hb ha), history_rate hiid (latent_log_rate hν hb ha)⟩

end Rati.SLT.DiscountProbe.Ages
