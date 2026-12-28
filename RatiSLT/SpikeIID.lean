/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeExperiment
import RatiSLT.SpikeSecond

/-! # IID experiments with unit mean likelihood ratios

The data distribution need not be in the model. The equality in the
central condition holds, in particular, when the reference is true
and all candidates have the same support as the truth.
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

def sampleRatio (M : (Fin d → ℝ) → ProbDist X ℝ) (w₀ : Fin d → ℝ) (Xs : ℕ → Ω → X)
    (n : ℕ) (ω : Ω) (w : Fin d → ℝ) : ℝ :=
  Real.exp (-(n * empiricalExcessLoss (fun v => (M v).prob) w₀ Xs n ω w))

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem ratio_one
    (hrev : ∀ w ∈ S, AbsCont (M w) (M w₀)) (w : Fin d → ℝ) (hw : w ∈ S) :
    (M w₀).expect (fun x => M w x / M w₀ x) = 1 := by
  refine Eq.trans ?_ (M w).sum_eq_one
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : M w₀ x = 0
  · have hz : M w x = 0 := of_not_not fun hn => hrev w hw x hn hx
    simp [hz]
  exact mul_div_cancel₀ _ hx

theorem ratio_mean (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) = 1) (w : Fin d → ℝ) (hw : w ∈ S) :
    (∫ x, Real.exp (-logDensityRatio (fun v => (M v).prob) w₀ x w) ∂Q.toPMF.toMeasure) = 1 := by
  refine Eq.trans ?_ (he w hw)
  rw [← ProbDist.integral_toPMF]
  refine integral_congr_ae ?_
  filter_upwards [ae_support Q] with x hx
  have hx' := lt_of_le_of_ne (Q.nonneg x) hx.symm
  rw [Real.exp_neg, logDensityRatio, Real.exp_log
    (div_pos (h₀.pos_of_pos hx') ((hsupp w hw).pos_of_pos hx')), inv_div]

theorem iid_experiment (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) = 1)
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S) :
    ∃ C > (0 : ℝ), ∃ p > (0 : ℝ), ∃ H > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ D : Ω → ℝ,
      Experiment P S (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀)
        n (1 / 2) C p H (sampleRatio M w₀ Xs n) D := by
  let f := logDensityRatio (fun v => (M v).prob) w₀
  have hmean (w : Fin d → ℝ) (hw : w ∈ S) :
      (∫ x, Real.exp (-f x w) ∂Q.toPMF.toMeasure) = 1 := ratio_mean h₀ hsupp he w hw
  obtain ⟨_, _, hn⟩ := rfv_loss_bounds hrfv
  obtain ⟨p, hp, D, hD, hd⟩ := expFluctuations_finite hiid hrfv
  obtain ⟨H, hH, hbound⟩ := hD.bound
  obtain ⟨R, hR, hr⟩ := hrfv
  obtain ⟨C, hC, hs⟩ := second_bound (L := f) hR (fun w hw => (hr w hw).2)
    (fun w hw => (hmean w hw).le)
  refine ⟨C, hC, p, hp, H, hH, ?_⟩
  filter_upwards [hbound, hd, eventually_gt_atTop (0 : ℕ)] with n hb hd' hn'
  refine ⟨D n, Real.measurable_exp.comp (measurable_const.mul
    (measurable_empirical_finite hiid w₀ hM n)).neg,
    fun ω w _ => (Real.exp_pos _).le, ?_, ?_, hb, ?_⟩
  · intro w hw
    have h := iid_moment hiid (f := fun x => f x w) (a := 1)
      (measurable_of_finite _) Integrable.of_finite hn'
    simp only [one_mul, hmean w hw, one_pow] at h
    exact h
  · intro w hw
    have h := iid_moment hiid (f := fun x => f x w) (a := 2)
      (measurable_of_finite _) Integrable.of_finite hn'
    simp only [sampleRatio, sq, ← Real.exp_add, ← two_mul]
    refine ⟨h.1, h.2.trans_le ?_⟩
    refine (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) (hs w hw) n).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_left_comm]
  · filter_upwards [hd'] with ω hω
    intro w hw
    rw [sampleRatio, Real.exp_le_exp]
    have hl := (abs_le.mp (relative_young (hω.2 w hw) hω.1
      (mul_nonneg (Nat.cast_nonneg _) (hn w hw).1) (a := 1 / 2) (by norm_num))).1
    linarith only [hl, hω.1]

end Rati.SLT.Spike
