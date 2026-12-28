/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingDirect
import RatiSLT.NullFactor

/-! # A denominator bound on the moving loss scale

J = t / log U can grow much more slowly than t. Comparing the latent
evidence to both the direct evidence and the atom brings the uniform
factor bound down from order log t to order log J.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S : ℕ → ℝ} {p c : ℝ}
open SingularLearningTheory

def atomAllowance (j : ℝ) := 2 + Real.log 3 + Real.log j / 2

theorem atomAllowance_zero :
    Tendsto (fun j => (1 + 2 * atomAllowance j) / j) atTop (𝓝 0) := by
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.add
    ((tendsto_const_nhds (x := 1 + 2 * (2 + Real.log 3))).div_atTop tendsto_id)
  rw [add_zero] at ht
  refine ht.congr fun _ => ?_
  simp only [id_eq, atomAllowance]
  ring

section

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {r u j : ℝ}

private theorem radius_bound (hu : 1 < u) (hj : 1 < j) (ht : time d = j * Real.log u)
    (he : u = root d * r) :
    (3 * √j)⁻¹ * Real.exp (strength d * (3 * (3 * √j)⁻¹) ^ 2 / 2) ≤ r := by
  have hp := zero_lt_one.trans hu
  have hq := zero_lt_one.trans hj
  have hb : strength d * (3 * (3 * √j)⁻¹) ^ 2 ≤ Real.log u := by
    rw [show 3 * (3 * √j)⁻¹ = (√j)⁻¹ by field_simp, inv_pow, Real.sq_sqrt hq.le,
      ← div_eq_mul_inv, div_le_iff₀ hq, mul_comm, ← ht]
    exact le_add_of_nonneg_left zero_le_two
  have hc : Real.exp (strength d * (3 * (3 * √j)⁻¹) ^ 2 / 2) ≤ √u := by
    rw [Real.sqrt_eq_rpow u, Real.rpow_def_of_pos hp, Real.exp_le_exp, mul_one_div]
    exact div_le_div_of_nonneg_right hb zero_le_two
  have hd : root d ≤ √j * √u := by
    rw [root, ← Real.sqrt_mul hq.le]
    exact Real.sqrt_le_sqrt (ht.trans_le (mul_le_mul_of_nonneg_left
      (Real.log_le_self hp.le) hq.le))
  have hf : root d * (3 * √j)⁻¹ ≤ √u := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [hd, mul_nonneg (Real.sqrt_nonneg j) (Real.sqrt_nonneg u)]
  rw [← mul_le_mul_iff_right₀ (root_pos d), ← he, ← mul_assoc]
  exact (mul_le_mul hf hc (Real.exp_pos _).le (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt hp.le)

theorem moving_factor (hd : ∀ i, |d i| ≤ 1) (hu : 1 < u) (hj : 1 < j)
    (ht : time d = j * Real.log u) (he : u = root d * r) (a : ι → Bool) :
    slab r (likelihood d a) * factor (likelihood d a) ≤ atomAllowance j := by
  have hp := zero_lt_one.trans hj
  have hr : 0 < r := pos_of_mul_pos_right (he ▸ zero_lt_one.trans hu) (root_pos _).le
  have hδ : 3 * (3 * √j)⁻¹ ≤ 1 := by
    rw [show 3 * (3 * √j)⁻¹ = (√j)⁻¹ by field_simp]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hj.le)
  refine (slab_factor_bound hd a hr.le (by positivity) hδ (radius_bound hu hj ht he)).trans_eq ?_
  rw [Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_sqrt hp.le,
    atomAllowance]
  ring

end

theorem moving_bounds (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) :
    ∀ᶠ n in atTop, ∀ ρ ≥ 0, ModelEffect.Bounds (expectedRisk P D Y n (R n) 0)
      (expectedRisk P D Y n (R n) ρ) (expectedSlab P D Y n (R n))
      ρ (atomAllowance (atomPrecision D R n)) := by
  have hw := h.window ht
  filter_upwards [hw.basic, hw.clock] with n hn ht' ρ hρ
  exact expected_bounds_of_slab (hx n) hn.2.2.2.le hρ
    (moving_factor (hd n) hn.1 hn.2.1 ht' rfl)

end Rati.SLT.DiscountProbe.Local
