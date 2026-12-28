/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionEvidence
import RatiSLT.ProjectionTails

/-!
# A uniform exponential moment in the moving quadratic geometry

This controls the mean posterior contribution of parameters outside a
local region even for exceptionally large score fluctuations.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open Rati.Learning BinaryRegression ShiftedQuadratic MeasureTheory Set

variable {ι : Type*} [Fintype ι] (D : Intervention ι)

/-- Common scale of the integrals with a fixed exponential coefficient. -/
def volumeScale := evidence D.zeroScale D.biasScale

theorem volumeScale_pos : 0 < D.volumeScale := evidence_pos D.zeroScale_pos D.biasScale_pos.le

theorem continuous_energy : Continuous D.energyAt := by unfold energyAt quad; fun_prop

def kernel (c : ℝ) (w : ℝ × ℝ) := Real.exp (-(c * D.energyAt w))

theorem continuous_kernel (c : ℝ) : Continuous (D.kernel c) :=
  (continuous_const.mul D.continuous_energy).neg.rexp

theorem kernel_bounds {c : ℝ} (hc : 0 < c) :
    ∃ l > (0 : ℝ), ∃ u > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] (D : Intervention ι),
      l * D.volumeScale ≤ (∫ w in square, D.kernel c w) ∧
      (∫ w in square, D.kernel c w) ≤ u * D.volumeScale ∧
      (∫ w in square, w.1 ^ 2 * D.kernel c w) ≤ u * second D.zeroScale D.biasScale := by
  obtain ⟨l, hl, u, hu, _, _, v, _, he⟩ := partition_bounds hc hc 0
  refine ⟨l, hl, max u v, hu.trans_le (le_max_left _ _), fun D => ?_⟩
  obtain ⟨h₁, h₂, _, h₃⟩ := he _ D.rewardScale_ge _ D.biasScale_pos.le D.slope
    (D.kernel c) (D.continuous_kernel c) (by intro x y _ _; simp [kernel, energyAt])
  exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) D.volumeScale_pos.le),
    h₃.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (second_pos D.zeroScale_pos D.biasScale_pos.le).le)⟩

variable [DecidableEq ι]

theorem noise_exp (v : ι → ℝ) :
    (law v).expect (fun a => Real.exp (D.diagonal.noise v a / 8)) ≤ 2 * Real.sqrt 2 := by
  let f (j : Fin 2) (a : ι → Bool) :=
    projection v (D.columns j) a ^ 2 / (4 * D.diagonal.weight j)
  have hm (j) := projection_exp_square v (D.columns j) (D.diagonal.pos j)
    (D.diagonal.column_le j)
  have h (a) : Real.exp (D.diagonal.noise v a / 8) ≤ Real.exp (f 0 a) + Real.exp (f 1 a) := by
    have he : D.diagonal.noise v a / 8 = (f 0 a + f 1 a) / 2 := by
      rw [DiagonalBound.noise, Fin.sum_univ_two]
      unfold f
      ring
    rw [he]
    rcases le_total (f 0 a) (f 1 a) with h | h
    · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
  have he := (law v).expect_mono h
  rw [ProbDist.expect_add] at he
  rw [two_mul]
  exact he.trans (add_le_add (hm 0) (hm 1))

def tailCoeff := curvature ^ 2 / 32

theorem tailCoeff_pos : 0 < tailCoeff := by unfold tailCoeff; have := curvature_pos; positivity

private theorem tilt (k M : ℝ) :
    Real.exp (tailCoeff * k) ≤
      Real.exp (curvature / 4 * M) * (1 + Real.exp (curvature / 4 * k - 2 * M)) := by
  have hk := curvature_pos
  have hk' := curvature_le_half
  rw [show tailCoeff * k = curvature / 4 * M +
    curvature / 8 * (curvature / 4 * k - 2 * M) by unfold tailCoeff; ring, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rcases le_total (curvature / 4 * k - 2 * M) 0 with h | h
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left h (by linarith))).trans
      (le_add_of_nonneg_left zero_le_one)

private theorem posterior_tilt :
    ∃ C > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (D : Intervention ι) (a : ι → Bool),
      posteriorMean volume square (fun w => Real.exp (tailCoeff * D.energyAt w)) (D.relative a) ≤
        C * Real.exp (D.diagonal.noise 0 a / 8) := by
  have hk := curvature_pos
  obtain ⟨l, hl, _, _, hlo⟩ := kernel_bounds (by positivity : 0 < (1 + curvature) / 2)
  obtain ⟨_, _, u, hu, hup⟩ := kernel_bounds (by positivity : 0 < curvature / 4)
  refine ⟨(1 + u / l) * Real.exp (curvature ^ 2), by positivity, fun D a => ?_⟩
  let M := 4 * curvature + D.diagonal.noise 0 a / (2 * curvature)
  let F := D.relative a
  have hc := D.continuous_relative a
  have hm := D.likelihood_bounds (a := a) le_rfl
  have hZ : Real.exp (-M) * (l * D.volumeScale) ≤ D.normalizer a := by
    refine (mul_le_mul_of_nonneg_left (hlo D).1 (Real.exp_pos _).le).trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((D.continuous_kernel _).continuousOn.integrableOn_compact
      compact_square |>.const_mul _) (hc.continuousOn.integrableOn_compact compact_square)
      compact_square.measurableSet ?_
    intro w hw
    rw [kernel, ← Real.exp_add, ← sub_eq_add_neg]
    exact (hm _ _ (square_mem.mp hw).1 (square_mem.mp hw).2).1
  let G (w : ℝ × ℝ) := Real.exp (tailCoeff * D.energyAt w)
  have hG : Continuous G := (continuous_const.mul D.continuous_energy).rexp
  have h₁ := hc.continuousOn.integrableOn_compact (μ := volume) compact_square
  have h₂ := ((D.continuous_kernel (curvature / 4)).continuousOn.integrableOn_compact
    (μ := volume) compact_square).const_mul (Real.exp (-M))
  have step (w) (hw : w ∈ square) :
      G w * F w ≤ Real.exp (curvature / 4 * M) *
        (F w + Real.exp (-M) * D.kernel (curvature / 4) w) := by
    refine (mul_le_mul_of_nonneg_right (tilt (D.energyAt w) M) (D.relative_pos a w).le).trans ?_
    rw [mul_assoc, add_mul, one_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left (hm _ _ (square_mem.mp hw).1
      (square_mem.mp hw).2).2 (Real.exp_pos _).le).trans_eq ?_
    rw [kernel, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold M energyAt
    ring
  have hi := setIntegral_mono_on ((hG.mul hc).continuousOn.integrableOn_compact compact_square)
    ((h₁.add h₂).const_mul (Real.exp (curvature / 4 * M))) compact_square.measurableSet step
  simp only [Pi.mul_apply, Pi.add_apply] at hi
  rw [integral_const_mul, integral_add h₁ h₂, integral_const_mul] at hi
  have he : Real.exp (-M) * (∫ w in square, D.kernel (curvature / 4) w) ≤
      u / l * D.normalizer a := by
    refine (mul_le_mul_of_nonneg_left (hup D).2.1 (Real.exp_pos _).le).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hZ (div_pos hu hl).le)
    field_simp
  have hv := (mul_le_mul_of_nonneg_left (add_le_add_right he (D.normalizer a))
    (Real.exp_pos (curvature / 4 * M)).le)
  apply (div_le_iff₀ (D.normalizer_pos a)).mpr
  refine (hi.trans hv).trans_eq ?_
  rw [show curvature / 4 * M = curvature ^ 2 + D.diagonal.noise 0 a / 8 by
    unfold M; field_simp; ring, Real.exp_add]
  ring

/-- Exponential tail control under the joint distribution of a fair
record and a posterior draw, uniform over both information scales. -/
theorem density_exp :
    ∃ C > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Intervention ι),
      (∫ w in square, Real.exp (tailCoeff * D.energyAt w) * D.density w) ≤ C := by
  obtain ⟨C, hC, he⟩ := posterior_tilt
  refine ⟨C * (2 * Real.sqrt 2), by positivity, fun D => ?_⟩
  rw [integrate_density D (g := fun w => Real.exp (tailCoeff * D.energyAt w))
    (continuous_const.mul D.continuous_energy).rexp]
  have h := (law 0).expect_mono (he D)
  rw [ProbDist.expect_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (D.noise_exp 0) hC.le)

end Rati.SLT.DiscountProbe.Intervention
