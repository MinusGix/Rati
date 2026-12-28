/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EnvelopeTests
import RatiSLT.LocalLikelihood
import RatiSLT.SpikeIID

/-! # The averaged posterior cutoff for a finite alphabet

An IID sample, relative finite variance, and unit mean likelihood
ratios suffice. The data distribution may differ from the reference.
-/

noncomputable section
namespace Rati.SLT.Spike
open Rati.Learning SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype X] [MeasurableSingletonClass X] {d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X} {Q : ProbDist X ℝ}
  {w₀ : Fin d → ℝ} {M : (Fin d → ℝ) → ProbDist X ℝ}
  {S : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
  {l m u v q B : ℝ}

theorem iid_powers (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) = 1) :
    LocalPowers P S (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀)
      (fun n => n) (sampleRatio M w₀ Xs) := by
  intro s δ hs hδ
  obtain ⟨C, hC, hr⟩ := hrfv
  obtain ⟨κ, hκ, hu⟩ := local_likelihood_power Q hC hs hδ
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  intro w hw hk
  let f := fun x => logDensityRatio (fun v => (M v).prob) w₀ x w
  have hp := hu f (ratio_mean h₀ hsupp he w hw) (hr w hw).2 hk
  have hf := iid_moment hiid (f := f) (a := s)
    (measurable_of_finite _) Integrable.of_finite hn
  have heq (ω : Ω) : sampleRatio M w₀ Xs n ω w ^ s =
      Real.exp (s * -((n : ℝ) * ((∑ i ∈ Finset.range n, f (Xs i ω)) / n))) := by
    rw [sampleRatio, ← Real.exp_mul, mul_comm s]
    rfl
  simp_rw [heq]
  refine ⟨hf.1, hf.2.trans_le ?_⟩
  refine (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hp n).trans_eq ?_
  rw [← Real.exp_nat_mul, mul_left_comm]
  rfl

theorem iid_tests_at {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) ≤ 1) :
    HasTests P S U (sampleRatio M w₀ Xs) := by
  obtain ⟨p, hl⟩ := linearScores_finite hiid hrfv
  obtain ⟨_, _, hn⟩ := rfv_loss_bounds hrfv
  have hc := (centralCondition_one_iff h₀ hsupp).mpr he
  have h₁ := hc.iid hiid fun _ _ => measurable_of_finite _
  have h₂ := fun w hw => (hn w hw).1
  apply tests_of_envelope_at hu (Eventually.of_forall fun n => Nat.cast_nonneg n) h₂
  intro q hq
  have hh := hl.envelope h₁ h₂ zero_lt_one hq.1 (by simpa only [mul_one] using hq.2)
  simp only [one_mul] at hh
  exact hh

theorem iid_tests (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) ≤ 1) :
    HasTests P S (fun n => n) (sampleRatio M w₀ Xs) :=
  iid_tests_at tendsto_natCast_atTop_atTop hiid h₀ hsupp hrfv he

theorem iid_regular (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) = 1) :
    Regular P S (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀)
      (fun n => n) (sampleRatio M w₀ Xs) := by
  obtain ⟨C, hC, p, hp, H, hH, hx⟩ := iid_experiment hiid h₀ hsupp he hM hrfv
  exact ⟨tendsto_natCast_atTop_atTop, ⟨_, half_pos zero_lt_one, C, hC, p, hp, H, hH, hx⟩,
    iid_tests hiid h₀ hsupp hrfv (fun w hw => (he w hw).le), iid_powers hiid h₀ hsupp hrfv he⟩

end Rati.SLT.Spike
