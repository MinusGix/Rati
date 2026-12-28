/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Finite

/-!
# Independent probes

Two observation channels evaluated at the same parameter add their excess
losses and preserve relative finite variance. The two data laws can differ.
-/

namespace Rati.SLT

open SingularLearningTheory Rati.Learning MeasureTheory

variable {d : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
  {p : (Fin d → ℝ) → ProbDist X ℝ} {r : (Fin d → ℝ) → ProbDist Y ℝ}
  {w₀ w : Fin d → ℝ} {S : Set (Fin d → ℝ)}

private theorem integral_prod_add (Q : ProbDist X ℝ) (R : ProbDist Y ℝ) (f : X → ℝ) (g : Y → ℝ) :
    (∫ z, f z.1 + g z.2 ∂(Q.prod R).toPMF.toMeasure) =
      (∫ x, f x ∂Q.toPMF.toMeasure) + ∫ y, g y ∂R.toPMF.toMeasure := by
  rw [ProbDist.integral_toPMF, ProbDist.integral_toPMF, ProbDist.integral_toPMF,
    ProbDist.expect, Fintype.sum_prod_type]
  simp only [ProbDist.prod_apply, mul_assoc, ← Finset.mul_sum]
  change Q.expect (fun x => R.expect (fun y => f x + g y)) = _
  simp_rw [R.expect_add, R.expect_const, Q.expect_add, Q.expect_const]

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
  [MeasurableSingletonClass Y] in
private theorem logRatio_prod
    (hp₀ : ∀ x, 0 < p w₀ x) (hr₀ : ∀ y, 0 < r w₀ y)
    (hp : ∀ x, 0 < p w x) (hr : ∀ y, 0 < r w y) (z : X × Y) :
    logDensityRatio (fun v => ((p v).prod (r v)).prob) w₀ z w =
      logDensityRatio (fun v => (p v).prob) w₀ z.1 w +
      logDensityRatio (fun v => (r v).prob) w₀ z.2 w := by
  simp only [logDensityRatio, ProbDist.prod_apply]
  rw [mul_div_mul_comm, Real.log_mul (div_pos (hp₀ _) (hp _)).ne'
    (div_pos (hr₀ _) (hr _)).ne']

theorem excessLoss_prod (Q : ProbDist X ℝ) (R : ProbDist Y ℝ)
    (hp₀ : ∀ x, 0 < p w₀ x) (hr₀ : ∀ y, 0 < r w₀ y)
    (hp : ∀ x, 0 < p w x) (hr : ∀ y, 0 < r w y) :
    excessLoss (Q.prod R).toPMF.toMeasure (fun v => ((p v).prod (r v)).prob) w₀ w =
      excessLoss Q.toPMF.toMeasure (fun v => (p v).prob) w₀ w +
      excessLoss R.toPMF.toMeasure (fun v => (r v).prob) w₀ w := by
  unfold excessLoss
  simp_rw [logRatio_prod hp₀ hr₀ hp hr]
  exact integral_prod_add Q R (fun x => logDensityRatio (fun v => (p v).prob) w₀ x w)
    (fun y => logDensityRatio (fun v => (r v).prob) w₀ y w)

theorem relativelyFiniteVariance_prod {Q : ProbDist X ℝ} {R : ProbDist Y ℝ}
    (hp₀ : ∀ x, 0 < p w₀ x) (hr₀ : ∀ y, 0 < r w₀ y)
    (hp : ∀ w ∈ S, ∀ x, 0 < p w x) (hr : ∀ w ∈ S, ∀ y, 0 < r w y)
    (h₁ : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (p v).prob) w₀ S)
    (h₂ : RelativelyFiniteVariance R.toPMF.toMeasure (fun v => (r v).prob) w₀ S) :
    RelativelyFiniteVariance (Q.prod R).toPMF.toMeasure
      (fun v => ((p v).prod (r v)).prob) w₀ S := by
  obtain ⟨A, hA, h₁⟩ := h₁
  obtain ⟨B, hB, h₂⟩ := h₂
  refine ⟨min A B / 2, by positivity, fun w hw => ⟨MemLp.of_discrete, ?_⟩⟩
  let f := fun x => logDensityRatio (fun v => (p v).prob) w₀ x w
  let g := fun y => logDensityRatio (fun v => (r v).prob) w₀ y w
  rw [excessLoss_prod Q R hp₀ hr₀ (hp w hw) (hr w hw)]
  simp_rw [logRatio_prod hp₀ hr₀ (hp w hw) (hr w hw)]
  have hle : (∫ z, (f z.1 + g z.2) ^ 2 ∂(Q.prod R).toPMF.toMeasure) ≤
      2 * ((∫ x, f x ^ 2 ∂Q.toPMF.toMeasure) + ∫ y, g y ^ 2 ∂R.toPMF.toMeasure) := by
    rw [← integral_prod_add Q R (fun x => f x ^ 2) (fun y => g y ^ 2),
      ProbDist.integral_toPMF, ProbDist.integral_toPMF, ← ProbDist.expect_const_mul]
    exact ProbDist.expect_mono _ fun z => by nlinarith [sq_nonneg (f z.1 - g z.2)]
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ min A B / 2)).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (integral_nonneg fun _ => sq_nonneg _)).trans
      (h₁ w hw).2)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (integral_nonneg fun _ => sq_nonneg _)).trans
      (h₂ w hw).2)

end Rati.SLT
