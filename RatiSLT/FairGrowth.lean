/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveComparison
import RatiSLT.MovingSignal

/-! # A fair-action test for divergent information

A bounded predictable signal may change at every observation.
Whether the probing plan gathers infinite information almost
surely can be tested once, on independent fair actions.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {C : ℝ} {ω : Ω}

theorem fair_actionLaw (H : ProbePlan) : H.actionLaw 0 = streamLaw 0 :=
  (actionLaw_unique (follows_fair fair_sample H)).symm

omit [MeasurableSpace Ω] in
theorem difference_symm (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (X : ℕ → Ω → Bool) (ω : Ω) :
    (H.difference u J v).Growing X ω ↔ (J.difference v H u).Growing X ω := by
  have he : (fun i => (H.difference u J v).realized X ω i ^ 2) =
      fun i => (J.difference v H u).realized X ω i ^ 2 := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact sub_sq_comm _ _
  rw [growing_iff, growing_iff, he]

omit [MeasurableSpace Ω] in
theorem finite_difference_of_le
    (hb : ∀ i a, |J.pick i a * v| ≤ C * |H.pick i a|) (ht : ¬ H.Growing X ω) :
    ¬ (H.difference 0 J v).Growing X ω := by
  rw [finite_iff]
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    _ (((H.finite_iff X ω).mp ht).mul_left (C ^ 2))
  intro i
  cases i with
  | zero => simp [realized]
  | succ i =>
    simpa only [realized, difference, mul_zero, sub_zero, mul_pow, sq_abs]
      using pow_le_pow_left₀ (abs_nonneg _) (hb i (history X i ω)) 2

/-- Null events agree on the finite-information part of the sample space. -/
theorem finite_fair_iff (hb : ∀ i a, |J.pick i a * v| ≤ C * |H.pick i a|)
    (p : Stream → Prop) :
    (∀ᵐ s ∂J.actionLaw v, ¬H.Growing coord s → p s) ↔
    (∀ᵐ s ∂streamLaw 0, ¬H.Growing coord s → p s) := by
  rw [← fair_actionLaw H]
  constructor
  · intro h
    filter_upwards [transfer_finite h H 0] with s hs ht
    exact hs (finite_difference_of_le hb ht) ht
  intro h
  filter_upwards [transfer_finite h J v] with s hs ht
  exact hs (mt (difference_symm J v H 0 _ _).mp (finite_difference_of_le hb ht)) ht

def FairGrowth (H : ProbePlan) := ∀ᵐ s ∂streamLaw 0, H.Growing coord s

theorem growth_iff_fair (hb : ∀ i a, |J.pick i a * v| ≤ C * |H.pick i a|) :
    (∀ᵐ s ∂J.actionLaw v, H.Growing coord s) ↔ H.FairGrowth := by
  simpa only [FairGrowth, imp_false, not_not] using finite_fair_iff hb (fun _ => False)

theorem stationary_growth (H : ProbePlan) (u : ℝ) :
    (∀ᵐ s ∂H.actionLaw u, H.Growing coord s) ↔ H.FairGrowth :=
  growth_iff_fair (C := |u|) fun i a => by rw [abs_mul, mul_comm]

theorem moving_growth (H : ProbePlan) (hv : V.Bounded) :
    (∀ᵐ s ∂(H.varying V).actionLaw 1, H.Growing coord s) ↔ H.FairGrowth := by
  apply growth_iff_fair (C := 1)
  intro i a
  rw [varying, mul_one, one_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hv _ _)

theorem Follows.grows [IsProbabilityMeasure P] (hx : Follows P (H.varying V) 1 X)
    (hv : V.Bounded) (ht : H.FairGrowth) : ∀ᵐ ω ∂P, H.Growing X ω :=
  hx.preserves_stream.quasiMeasurePreserving.ae ((moving_growth H hv).mpr ht)

end Rati.SLT.DiscountProbe.ProbePlan
