/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.IndependentSeries
import RatiSLT.WeakDesign

/-!
# A deterministic almost sure rate for binary score projections

Normalize by the square root of the variance budget times its
logarithm. The variance of the scaled series is summable, charged
against increments of the logarithm of the variance budget.
-/

noncomputable section
namespace Rati.SLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

def noiseNorm (x : ℝ) := Real.sqrt (2 + x) * Real.log (2 + x)

theorem noiseNorm_pos {x : ℝ} (hx : 0 ≤ x) : 0 < noiseNorm x :=
  mul_pos (by positivity) (Real.log_pos (by linarith))

theorem noiseNorm_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : noiseNorm x ≤ noiseNorm y :=
  mul_le_mul (Real.sqrt_le_sqrt (add_le_add_right h _))
    (Real.log_le_log (by positivity) (add_le_add_right h _))
    (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)

theorem noiseNorm_atTop : Tendsto noiseNorm atTop atTop := by
  have ht := tendsto_atTop_add_const_left (α := ℝ) _ 2 tendsto_id
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.comp ht)
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact le_mul_of_one_le_left (Real.log_nonneg (by change 1 ≤ 2 + x; linarith))
    (Real.one_le_sqrt.mpr (by linarith))

theorem noiseNorm_small : Tendsto (fun t => noiseNorm t / t) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_left (α := ℝ) _ 2 tendsto_id)
  have ht := h.mul (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id).add_const 1)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_def, id_eq, ← Real.sqrt_eq_rpow, noiseNorm]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

private theorem charge {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    (noiseNorm y)⁻¹ ^ 2 * (y - x) ≤
      (Real.log (2 + y))⁻¹ ^ 2 * (Real.log (2 + y) - Real.log (2 + x)) := by
  have hp : 0 < 2 + y := by linarith
  have he := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 2 + x) hp)
  rw [Real.log_div (by positivity) hp.ne'] at he
  rw [noiseNorm, mul_inv, mul_pow, inv_pow, Real.sq_sqrt hp.le,
    mul_comm ((2 + y)⁻¹), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← div_eq_inv_mul, div_le_iff₀ hp]
  field_simp at he
  linarith only [he]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_noise_rate {b : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hp : ∀ n, 0 ≤ b n) (hm : Monotone b) (ht : Tendsto b atTop atTop)
    (hX : ∀ i, StronglyMeasurable (X i)) (hi : iIndepFun X P)
    (h₂ : ∀ i, MemLp (X i) 2 P) (h₀ : ∀ i, (∫ ω, X i ω ∂P) = 0)
    (hv : ∀ i, variance (X i) P ≤ b (i + 1) - b i) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ range n, X i ω) / noiseNorm (b n)) atTop (𝓝 0) := by
  let Y (i : ℕ) (ω : Ω) := (noiseNorm (b (i + 1)))⁻¹ * X i ω
  have hmY (i : ℕ) : StronglyMeasurable (Y i) := (hX i).const_mul _
  have hiY : iIndepFun Y P :=
    hi.comp (fun i x => (noiseNorm (b (i + 1)))⁻¹ * x) fun _ => by fun_prop
  have hz (i : ℕ) : (∫ ω, Y i ω ∂P) = 0 := by
    unfold Y
    rw [integral_const_mul, h₀ i, mul_zero]
  have hs : Summable (fun i => variance (Y i) P) := by
    have hl (i : ℕ) : 0 < Real.log (2 + b i) := Real.log_pos (by linarith [hp i])
    have hu : Monotone fun i => Real.log (2 + b i) := fun i j hij =>
      Real.log_le_log (by linarith [hp i]) (add_le_add_right (hm hij) 2)
    refine (summable_scaled_increments hl hu).of_nonneg_of_le
      (fun _ => variance_nonneg _ _) fun i => ?_
    unfold Y
    rw [variance_const_mul]
    exact (mul_le_mul_of_nonneg_left (hv i) (sq_nonneg _)).trans
      (charge (hp i) (hm (Nat.le_succ i)))
  filter_upwards [ae_tendsto_sum_of_summable_variance hmY hiY
    (fun i => (h₂ i).const_mul _) hz hs] with ω hω
  obtain ⟨c, hc⟩ := hω
  exact normalized_sum_tendsto_zero (fun n => noiseNorm_pos (hp n))
    (fun i _ hij => noiseNorm_mono (hp i) (hm hij)) (noiseNorm_atTop.comp ht) hc

namespace DiscountProbe

theorem IsProbeSample.ae_projection_rate {v d : ℕ → ℝ} {x : ℝ} {X : ℕ → Ω → Bool}
    (hx : IsProbeSample P v x X)
    (hB : Tendsto (fun n => strength (cumulative d n)) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      (∑ i ∈ range n, d (i + 1) * (sign (X i ω) - Real.tanh (v i * x))) /
        noiseNorm (strength (cumulative d n))) atTop (𝓝 0) := by
  let f (i : ℕ) := fun a => d (i + 1) * (sign a - Real.tanh (v i * x))
  let Y (i : ℕ) (ω : Ω) := f i (X i ω)
  let b (n : ℕ) := strength (cumulative d n)
  have hs (i : ℕ) : b (i + 1) - b i = d (i + 1) ^ 2 := by
    simp [b, strength_cumulative, sum_range_succ]
  have hm : Monotone b := monotone_nat_of_le_succ fun i =>
    sub_nonneg.mp ((hs i).symm ▸ sq_nonneg _)
  have hX (i : ℕ) : StronglyMeasurable (Y i) :=
    ((measurable_of_finite (f i)).comp (hx.law i).measurable).stronglyMeasurable
  have hi : iIndepFun Y P := hx.indep.comp f fun _ => measurable_of_finite _
  have h₂ (i : ℕ) : MemLp (Y i) 2 P :=
    (show MemLp (f i) 2 _ from MemLp.of_discrete).comp_measurePreserving (hx.law i)
  refine ae_noise_rate (fun _ => strength_nonneg _) hm hB hX hi h₂
    (fun i => hx.weighted_mean i (d (i + 1))) fun i => ?_
  rw [hs]
  exact (hx.weighted_variance i (d (i + 1))).le.trans
    (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _)))

end DiscountProbe

end Rati.SLT
