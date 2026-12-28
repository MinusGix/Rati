/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.NullReversal

/-! # A strict action reversal at negligible posterior odds

The safety price is (log t)^(1/4) times the typical baseline cost.
The same record is used to decide with and without the latent model.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter ProbeRates Asymptotics
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {ρ r : ℝ}
  {R : ℕ → ℝ} {Z : ℕ → Ω → ℝ}

def multiplier (t : ℝ) := Real.sqrt (Real.sqrt (Real.log t))

def price (t : ℝ) := multiplier t * t ^ (-(3 / 2 : ℝ))

theorem multiplier_top : Tendsto multiplier atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)

theorem middle_scale {t : ℝ} (ht : 1 < t) :
    middle t * t ^ (-(1 / 2 : ℝ)) = multiplier t * price t := by
  have hp := zero_lt_one.trans ht
  rw [price, ← mul_assoc, ← sq, multiplier, Real.sq_sqrt (Real.sqrt_nonneg _), middle,
    div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub_one hp.ne']
  ring_nf

theorem price_pos {t : ℝ} (ht : 1 < t) : 0 < price t :=
  mul_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.log_pos ht)))
    (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _)

private theorem bound_full {y x s ρ U : ℝ} (h : ModelEffect.Bounds y x s ρ U)
    (he : (1 + 2 * U) * ρ ≤ 1) : ρ * s ≤ 4 * x := by
  have hp := mul_nonneg h.factor h.odds
  have hρ : ρ ≤ 2 := by linarith only [hp, he]
  have hu : 1 + ρ * U ≤ 2 := by linarith only [he, h.odds]
  linarith only [h.lower, mul_le_mul_of_nonneg_right hρ h.base.le,
    mul_le_mul_of_nonneg_right hu h.full.le]

/-- Removing the model with uniformly vanishing odds makes the learner
deploy instead of selecting safety with probability tending to one. -/
theorem reversal (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => P.real {ω | ¬ (baseCost r D Xs n ω < price (scale D n) ∧
      price (scale D n) < assessment r D Xs n (middle (scale D n)) ω)}) atTop (𝓝 0) := by
  have hs := scale_atTop_iff.mpr ht
  have hu := multiplier_top.comp hs
  have hp := hs.eventually (eventually_gt_atTop 1)
  have h₁ : ∀ᶠ z in highProbability P atTop, baseCost r D Xs z.1 z.2 < price (scale D z.1) := by
    refine (base_rates hiid hr hd).simple.1.eventually fun _ _ C _ => ?_
    filter_upwards [(highProbability.fst P _).eventually
      (hp.and (hu.eventually (eventually_gt_atTop C)))] with z hz _ hlo
    exact hlo.trans_lt (mul_lt_mul_of_pos_right hz.2
      (Real.rpow_pos_of_pos (zero_lt_one.trans hz.1) _))
  have h₂ : ∀ᶠ z in highProbability P atTop,
      price (scale D z.1) < assessment r D Xs z.1 (middle (scale D z.1)) z.2 := by
    refine (mass_rates hiid hr hd).simple.1.eventually fun c hc _ _ => ?_
    have hf := (middle_limits.2.2.comp hs).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [(highProbability.fst P _).eventually
      (hp.and ((ht.eventually (eventually_ge_atTop 1)).and (hf.and
        (hu.eventually (eventually_gt_atTop (4 / c))))))] with z hz hlo _
    obtain ⟨hz, hn, he, hc'⟩ := hz
    have hm := (middle_pos hz).le
    have hb := bound_full (bounds hr (hd z.1) hn hm Xs z.2) he.le
    have hl := (mul_le_mul_of_nonneg_left hlo hm).trans hb
    rw [mul_left_comm, middle_scale hz, ← mul_assoc] at hl
    exact lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_right ((div_lt_iff₀' hc).mp hc')
      (price_pos hz)).trans_le hl) (by norm_num)
  exact highProbability.eventually_iff.mp (h₁.and h₂)

end Rati.SLT.DiscountProbe.Atom
