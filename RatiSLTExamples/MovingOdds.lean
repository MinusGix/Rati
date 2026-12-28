/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExtremeEffects
import RatiSLTExamples.PriorRecovery

/-! # Which latent odds give a prescribed fractional change in mean risk?

Power laws for the null model give a continuum of logarithmic scales.
At the edge, a log-log correction is already enough to move the answer.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set Local
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {a b c : ℝ} {R S B : ℕ → ℝ}

theorem moving_odds (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hc : 0 ≤ c) (ha : 0 < a)
    (hb : Tendsto B atTop atTop)
    (hl : Tendsto (fun n => Real.log (B n) / scale D n) atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, atomSize D R n = B n ^ a) :
    Tendsto (fun n => meanEffect P (R n) D Xs n (S n)) atTop (𝓝 (3 * c / (4 * a + 3 * c))) ↔
      Tendsto (fun n => scale D n * S n / Real.log (B n)) atTop (𝓝 c) := by
  have hp := hb.eventually (eventually_gt_atTop 0)
  have hu : DominantAtom D R := by
    refine ⟨((tendsto_rpow_atTop ha).comp hb).congr' (he.mono fun _ hn => hn.symm), ?_⟩
    have hh := hl.const_mul a
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [he, hp] with n hn hbn
    rw [hn, Real.log_rpow hbn, ← mul_div_assoc]
    rfl
  have hh := moving_limit_iff (fair_sample hiid D) hd ht hu hs (div_nonneg hc ha.le)
  rw [show 3 * (c / a) / (4 + 3 * (c / a)) = 3 * c / (4 * a + 3 * c) by
    field_simp] at hh
  refine hh.trans ?_
  have he' : (fun n => atomPrecision D R n * S n) =ᶠ[atTop]
      fun n => (scale D n * S n / Real.log (B n)) / a := by
    filter_upwards [he, hp] with n hn hbn
    rw [atomPrecision, hn, Real.log_rpow hbn, scale, time]
    ring
  rw [tendsto_congr' he']
  refine ⟨fun h => ?_, fun h => h.div_const a⟩
  simpa only [div_mul_cancel₀ _ ha.ne'] using h.mul_const a

theorem power_odds (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hc : 0 ≤ c) (hb : b < 1 / 2) :
    Tendsto (fun n => meanEffect P (scale D n ^ (-b)) D Xs n (S n)) atTop
      (𝓝 (3 * c / (2 * (1 - 2 * b) + 3 * c))) ↔
      Tendsto (fun n => scale D n * S n / Real.log (scale D n)) atTop (𝓝 c) := by
  have h : Tendsto (scale D) atTop atTop := scale_atTop_iff.mpr ht
  rw [show 2 * (1 - 2 * b) = 4 * (1 / 2 - b) by ring]
  refine moving_odds hiid hd ht hs hc (sub_pos.mpr hb) h
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h) ?_
  refine Eventually.of_forall fun n => ?_
  have hp : 0 < scale D n := time_pos (D n)
  change √(scale D n) * scale D n ^ (-b) = _
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp, sub_eq_add_neg]

theorem logarithmic_odds (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hc : 0 ≤ c) (ha : 0 < a) :
    Tendsto (fun n => meanEffect P (Real.log (scale D n) ^ a / √(scale D n)) D Xs n (S n))
      atTop (𝓝 (3 * c / (4 * a + 3 * c))) ↔
      Tendsto (fun n => scale D n * S n / Real.log (Real.log (scale D n))) atTop (𝓝 c) := by
  have h : Tendsto (scale D) atTop atTop := scale_atTop_iff.mpr ht
  have hl := Real.tendsto_log_atTop.comp h
  refine moving_odds hiid hd ht hs hc ha hl ?_ ?_
  · have hu := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl).mul
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h)
    rw [zero_mul] at hu
    refine hu.congr' ?_
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_div_cancel₀ hn.ne'
  refine Eventually.of_forall fun n => ?_
  exact mul_div_cancel₀ _ (root_pos (D n)).ne'

/-- The increase accounts for almost all of the new risk on average
as a fraction, yet for a vanishing fraction of the mean new risk. -/
theorem opposite_limits (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    let s := fun n => √(Real.log (scale D n)) / scale D n
    Tendsto (fun n => ∫ ω, effect 1 D Xs n (s n) ω ∂P) atTop (𝓝 1) ∧
      Tendsto (fun n => meanEffect P 1 D Xs n (s n)) atTop (𝓝 0) := by
  intro s
  have h : Tendsto (scale D) atTop atTop := scale_atTop_iff.mpr ht
  have hl := Real.tendsto_log_atTop.comp h
  have hs : ∀ᶠ n in atTop, 0 ≤ s n :=
    Eventually.of_forall fun n => div_nonneg (Real.sqrt_nonneg _) (time_pos (D n)).le
  have hi := Real.tendsto_sqrt_atTop.comp hl
  have he (n) : time (D n) * s n = √(Real.log (scale D n)) :=
    mul_div_cancel₀ _ (time_pos _).ne'
  refine (maximal_disagreement (fair_sample hiid D) hd ht
    (SubexponentialCap.const ht zero_le_one) hs).mpr ⟨hi.congr fun n => (he n).symm, ?_, ?_⟩
  · exact (Real.tendsto_sqrt_atTop.comp h).congr fun n => (mul_one (root (D n))).symm
  have hu := hi.inv_tendsto_atTop.const_mul 2
  rw [mul_zero] at hu
  refine hu.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
  have hp : 0 < Real.log (scale D n) := hn
  rw [he, atomSize, mul_one, root, Real.log_sqrt (time_pos _).le]
  change 2 * (√(Real.log (scale D n)))⁻¹ =
    √(Real.log (scale D n)) / (Real.log (scale D n) / 2)
  field_simp
  rw [Real.sq_sqrt hp.le]

end Rati.SLT.DiscountProbe.Atom
