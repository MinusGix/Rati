/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveDecomposition
import RatiSLT.FairGrowth
import RatiSLT.LogitHellinger

/-! # Distinguishing signals with bounded feedback

For bounded half log odds the Hellinger test reduces to the squared
difference of the two predictions on the observed history. For two
distinct constant signals measured by the same probing rule, this
gives the fair-action test, independently of the signal values.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {C : ℝ} {ω : Ω}

omit [MeasurableSpace Ω] in
theorem summable_hellinger_of_finite (ht : ¬(H.difference u J v).Growing X ω) :
    Summable (H.hellinger u J v X ω) := by
  rw [finite_iff, ← summable_nat_add_iff 1] at ht
  refine (ht.div_const 8).of_nonneg_of_le (fun _ => Hellinger.gap_nonneg _ _) ?_
  intro i
  exact hellinger_upper _ _

omit [MeasurableSpace Ω] in
theorem summable_hellinger_iff (hu : ∀ i, |H.pick i (history X i ω) * u| ≤ C)
    (hv : ∀ i, |J.pick i (history X i ω) * v| ≤ C) :
    Summable (H.hellinger u J v X ω) ↔ ¬(H.difference u J v).Growing X ω := by
  refine ⟨fun hs => ?_, summable_hellinger_of_finite⟩
  rw [finite_iff, ← summable_nat_add_iff 1]
  exact (hs.mul_left (8 * Real.cosh C ^ 2 * (1 + C ^ 2 / 2))).of_nonneg_of_le
    (fun i => sq_nonneg _) (fun i => hellinger_lower (hu i) (hv i))

omit [MeasurableSpace Ω] in
theorem bounded_hellinger_iff (hH : H.Bounded) (hJ : J.Bounded) (u v : ℝ)
    (X : ℕ → Ω → Bool) (ω : Ω) :
    Summable (H.hellinger u J v X ω) ↔ ¬(H.difference u J v).Growing X ω := by
  apply summable_hellinger_iff (C := max |u| |v|)
  · intro i
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hH _ _)).trans (le_max_left _ _)
  intro i
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hJ _ _)).trans (le_max_right _ _)

omit [MeasurableSpace Ω] in
theorem stationary_hellinger_iff (hH : H.Bounded) (huv : u ≠ v)
    (X : ℕ → Ω → Bool) (ω : Ω) :
    Summable (H.hellinger u H v X ω) ↔ ¬H.Growing X ω := by
  rw [bounded_hellinger_iff hH hH, finite_iff, finite_iff]
  have he : (fun i => (H.difference u H v).realized X ω i ^ 2) =
      fun i => H.realized X ω i ^ 2 * (v - u) ^ 2 := by
    funext i
    cases i with
    | zero => simp [realized]
    | succ _ => simp only [realized, difference, ← mul_sub, mul_pow]
  rw [he, summable_mul_right_iff (pow_ne_zero 2 (sub_ne_zero.mpr huv.symm))]

theorem bounded_ac_iff (hH : H.Bounded) (hJ : J.Bounded) :
    H.actionLaw u ≪ J.actionLaw v ↔
      ∀ᵐ s ∂H.actionLaw u, ¬(H.difference u J v).Growing coord s := by
  simp only [actionLaw_ac_iff, bounded_hellinger_iff hH hJ]

theorem bounded_singular_iff (hH : H.Bounded) (hJ : J.Bounded) :
    H.actionLaw u ⟂ₘ J.actionLaw v ↔
      ∀ᵐ s ∂H.actionLaw u, (H.difference u J v).Growing coord s := by
  simp only [actionLaw_singular_iff, bounded_hellinger_iff hH hJ, not_not]

theorem stationary_ac_iff (hH : H.Bounded) (huv : u ≠ v) :
    H.actionLaw u ≪ H.actionLaw v ↔ ∀ᵐ s ∂H.actionLaw u, ¬H.Growing coord s := by
  simp only [actionLaw_ac_iff, stationary_hellinger_iff hH huv]

theorem stationary_singular_iff (hH : H.Bounded) (huv : u ≠ v) :
    H.actionLaw u ⟂ₘ H.actionLaw v ↔ H.FairGrowth := by
  simp only [actionLaw_singular_iff, stationary_hellinger_iff hH huv, not_not, stationary_growth]

theorem Follows.ae_stationary_ratio [IsProbabilityMeasure P]
    (hx : Follows P H u X) (hH : H.Bounded) (huv : u ≠ v) :
    ∀ᵐ ω ∂P, ∃ c ≥ (0 : ℝ), Tendsto (H.likelihoodRatio u H v X ω) atTop (𝓝 c) ∧
      (0 < c ↔ ¬H.Growing X ω) := by
  simpa only [stationary_hellinger_iff hH huv] using hx.ae_hellinger_limit H v

end Rati.SLT.DiscountProbe.ProbePlan
