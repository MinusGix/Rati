/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeTests
import RatiSLT.SpikeEvents

/-! # The likelihood cutoff for triangular arrays of binary probes -/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {f : W → ℝ} {S : Set W}

/-- The ratio to the null is evaluated on the realized row. No
independence between rows is assumed. -/
def rowRatio (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (f : W → ℝ)
    (n : ℕ) (ω : Ω) := probeRatio (D n) 0 f (fun i => Y n i ω)

theorem probe_tests_at (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    {U : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 1 < U n) (f : W → ℝ) (S : Set W) :
    Spike.HasTests P S U (rowRatio D Y f) := by
  intro a b _ hba
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [hu] with n ht
  let t := U n
  have ht' := zero_lt_one.trans ht
  let R := {x | ∃ w ∈ S, t ^ a < probeRatio (D n) 0 f x w}
  let G := (fun ω i => Y n i ω) ⁻¹' R
  have hg : MeasurableSet G := (hx n).joint_law.measurable (Set.toFinite R).measurableSet
  refine ⟨Gᶜ, hg.compl, ?_, ?_⟩
  · rw [compl_compl, Real.rpow_neg ht'.le, ← div_eq_mul_inv]
    exact ((hx n).max_ratio f S (Real.rpow_pos_of_pos ht' a)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le ht.le hba.le))
  · filter_upwards [ae_restrict_mem hg.compl] with ω hω
    intro w hw
    exact le_of_not_gt fun he => hω ⟨w, hw, he⟩

theorem probe_tests (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (f : W → ℝ) (S : Set W) :
    Spike.HasTests P S (fun n => 2 + strength (D n)) (rowRatio D Y f) := by
  refine probe_tests_at hx (Eventually.of_forall fun n => ?_) f S
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    (le_add_of_nonneg_right (strength_nonneg _))

omit [IsProbabilityMeasure P] in
theorem probe_powers (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => 2 + strength (D n)) atTop atTop)
    (f : W → ℝ) (S : Set W) :
    Spike.LocalPowers P S (fun w => f w ^ 2 / 2) (fun n => 2 + strength (D n))
      (rowRatio D Y f) := by
  intro s δ hs hδ
  refine ⟨δ / (4 * s), by positivity, ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (1 / δ))] with n hn
  intro w _ hw
  let U := fun x => probeRatio (D n) 0 f x w ^ s
  refine ⟨(hx n).joint_law.integrable_comp_of_integrable (g := U) Integrable.of_finite, ?_⟩
  exact ((hx n).integral_joint U).trans_le (ratio_power_bound (hd n) hs hδ hn hw)

theorem probe_regular [MeasurableSpace W] (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => 2 + strength (D n)) atTop atTop)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    Spike.Regular P S (fun w => f w ^ 2 / 2) (fun n => 2 + strength (D n)) (rowRatio D Y f) := by
  have hk := curvature_pos
  exact ⟨ht, ⟨curvature, hk, 4, by norm_num, curvature / 2, by positivity,
    Real.exp (4 * curvature ^ 2) * Real.sqrt 2, by positivity,
    Eventually.of_forall fun n => ⟨_, (hx n).ratio_experiment (hd n) hf hb⟩⟩,
    probe_tests hx f S, probe_powers hx hd ht f S⟩

end Rati.SLT.DiscountProbe
