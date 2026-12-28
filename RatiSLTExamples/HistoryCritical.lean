/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryRates
import RatiSLTExamples.HistoryTails
import RatiSLTExamples.SpeedFloor

/-!
# A uniform prior up to the critical speed

Compare two protocols with exactly n fair actions. Using their actual
ages or treating them all as age n changes the eventual decision for
every fixed safe price strictly between 0 and 1 / 18.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter SingularLearningTheory ProbeRates BinaryEvidence Asymptotics
open UnknownSpeed (uniformSpeed uniform_exponents speed_mem)
open scoped ENNReal Topology

variable {a : ℝ} (ha : 0 ≤ a) (hb : a < 1 / 2)

include ha hb

theorem critical_support : ∀ᵐ α ∂uniformSpeed hb, α ∈ Icc (0 : ℝ) (1 / 2) :=
  (speed_mem hb).mono fun _ h => ⟨ha.trans h.1, h.2⟩

/-- All four costs are posterior means, averaged again over fair data. -/
theorem critical_orders :
    ((fun n => (reference n).expect (fullDirect (uniformSpeed hb) n)) =Θ[atTop]
      fun n => (harmonic n : ℝ)⁻¹) ∧
    ((fun n => (reference n).expect (fullLatent (uniformSpeed hb) n)) =Θ[atTop]
      fun n => (Real.log (harmonic n : ℝ))⁻¹) ∧
    ((fun n => (reference n).expect
      (gapMoment volume (Icc (-1 : ℝ) 1) id (uniformSpeed hb) (1 / 2) 1 n)) =Θ[atTop]
      fun n => (Real.log n)⁻¹) ∧
    ((fun n => (reference n).expect
      (gapMoment volume box (fun w => w 0 * w 1) (uniformSpeed hb) (1 / 2) 1 n)) =Θ[atTop]
      fun n => (Real.log n)⁻¹) := by
  have he := uniform_exponents hb
  have hs := critical_support ha hb
  obtain ⟨h₁, h₂⟩ := reward_mean_orders he le_rfl hs
  simp only [endpointStrength, strength_critical_cumulative] at h₁ h₂
  have h₃ := gap_mean_order (f := id) ShiftedQuadratic.square_exponents (by norm_num)
    measurableSet_Icc isCompact_Icc.measure_lt_top.ne measurable_id he le_rfl
    (fun _ hw => abs_le.mpr hw) hs zero_lt_one zero_le_one
  have h₄ := gap_mean_order (f := fun w : W => w 0 * w 1) product_exponents (by norm_num)
    box_measurable box_finite (by fun_prop) he le_rfl (fun _ hw => abs_prod_le hw) hs
    zero_lt_one zero_le_one
  simp only [Real.rpow_neg_one] at h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

theorem protocol_reversal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1 / 18) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      fullDirect (uniformSpeed hb) n (history X n ω) < c ∧
      fullLatent (uniformSpeed hb) n (history X n ω) < c ∧
      c < UnknownSpeed.squareCost (uniformSpeed hb) n (history X n ω) := by
  have hs := critical_support ha hb
  have hz : uniformSpeed hb (Ioi (1 / 2)) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hs.mono fun _ h => not_lt_of_ge h.2)
  filter_upwards [through_boundary hiid (hs.mono fun _ h => h.1) hz] with ω h
  filter_upwards [h.1.eventually (gt_mem_nhds hc), h.2.eventually (gt_mem_nhds hc),
    eventually_gt_atTop 1] with n hd hl hn
  exact ⟨hd, hl, hc'.trans_le (UnknownSpeed.uniform_floor ha hb hn _)⟩

end Rati.SLT.DiscountProbe.Ages
