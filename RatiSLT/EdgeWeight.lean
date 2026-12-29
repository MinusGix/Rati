/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RadialDensity
import RatiSLT.SliceCost

/-! # Weights on either side of the signal magnitude

A reward below the radius r gets no weight. A reward strictly
above it gets reciprocal weight. A reward exactly on the edge
gets a fraction p of that weight, with p supplied by the data.
All measures are restricted to the reward interval.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
  {L K : ℕ → ℝ → ℝ} {n : ℕ}
variable {r p q : ℝ}

def outside (r : ℝ) := {x : ℝ | r < |x|}

def edge (r : ℝ) := {x : ℝ | |x| = r}

def outerWeight (r : ℝ) := (outside r).indicator reciprocalWeight

def edgeWeight (r : ℝ) := (edge r).indicator reciprocalWeight

def weight (r p x : ℝ) := outerWeight r x + p * edgeWeight r x

def outerMass (μ : Measure ℝ) (r : ℝ) := ∫ x in unitInterval, outerWeight r x ∂μ

def edgeMass (μ : Measure ℝ) (r : ℝ) := ∫ x in unitInterval, edgeWeight r x ∂μ

theorem outside_measurable (r : ℝ) : MeasurableSet (outside r) :=
  measurableSet_lt measurable_const measurable_id'.abs

theorem edge_measurable (r : ℝ) : MeasurableSet (edge r) :=
  measurableSet_eq_fun measurable_id'.abs measurable_const

theorem outer_measurable (r : ℝ) : Measurable (outerWeight r) :=
  reciprocal_measurable.indicator (outside_measurable _)

theorem on_measurable (r : ℝ) : Measurable (edgeWeight r) :=
  reciprocal_measurable.indicator (edge_measurable _)

theorem measurable (r p : ℝ) : Measurable (weight r p) :=
  (outer_measurable r).add (measurable_const.mul (on_measurable r))

theorem outer_nonneg (r x : ℝ) : 0 ≤ outerWeight r x :=
  indicator_nonneg (fun v _ => reciprocal_nonneg v) x

theorem on_nonneg (r x : ℝ) : 0 ≤ edgeWeight r x :=
  indicator_nonneg (fun v _ => reciprocal_nonneg v) x

theorem nonneg (hp : 0 ≤ p) (r x : ℝ) : 0 ≤ weight r p x :=
  add_nonneg (outer_nonneg _ _) (mul_nonneg hp (on_nonneg _ _))

theorem lt (hx : |x| < r) (p : ℝ) : weight r p x = 0 := by
  rw [weight, outerWeight, edgeWeight, indicator_of_notMem (show x ∉ outside r from hx.not_gt),
    indicator_of_notMem (show x ∉ edge r from hx.ne), mul_zero, add_zero]

theorem eq (hx : |x| = r) (p : ℝ) : weight r p x = p * reciprocalWeight x := by
  rw [weight, outerWeight, edgeWeight, indicator_of_notMem (show x ∉ outside r from hx.not_gt),
    indicator_of_mem (show x ∈ edge r from hx), zero_add]

theorem gt (hx : r < |x|) (p : ℝ) : weight r p x = reciprocalWeight x := by
  rw [weight, outerWeight, edgeWeight, indicator_of_mem (show x ∈ outside r from hx),
    indicator_of_notMem (show x ∉ edge r from hx.ne'), mul_zero, add_zero]

theorem bound (hr : 0 < r) (hp : p ∈ Icc (0 : ℝ) 1) (x : ℝ) : weight r p x ≤ r⁻¹ := by
  rcases lt_trichotomy |x| r with hx | hx | hx
  · rw [lt hx]
    positivity
  · rw [eq hx, reciprocalWeight, hx]
    exact mul_le_of_le_one_left (by positivity) hp.2
  rw [gt hx, reciprocalWeight]
  exact inv_anti₀ hr hx.le

theorem outerMass_nonneg (μ : Measure ℝ) (r : ℝ) : 0 ≤ outerMass μ r :=
  integral_nonneg (outer_nonneg _)

theorem edgeMass_nonneg (μ : Measure ℝ) (r : ℝ) : 0 ≤ edgeMass μ r :=
  integral_nonneg (on_nonneg _)

variable [IsFiniteMeasure μ]

theorem integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : 0 < r)
    (hp : p ∈ Icc (0 : ℝ) 1) : IntegrableOn (weight r p) unitInterval μ := by
  refine (integrable_const r⁻¹).mono' (measurable r p).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (nonneg hp.1 _ _)]
  exact bound hr hp x

theorem outer_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : 0 < r) :
    IntegrableOn (outerWeight r) unitInterval μ := by
  have he : weight r 0 = outerWeight r := by ext; simp [weight]
  rw [← he]
  exact integrable μ hr (left_mem_Icc.mpr zero_le_one)

theorem edge_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : 0 < r) :
    IntegrableOn (edgeWeight r) unitInterval μ := by
  have he : weight r 1 - outerWeight r = edgeWeight r := by
    ext
    simp [weight]
  rw [← he]
  exact (integrable μ hr (right_mem_Icc.mpr zero_le_one)).sub (outer_integrable _ hr)

theorem total (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : 0 < r) (p : ℝ) :
    (∫ x in unitInterval, weight r p x ∂μ) = outerMass μ r + p * edgeMass μ r := by
  rw [outerMass, edgeMass, ← integral_const_mul,
    ← integral_add (outer_integrable _ hr) ((edge_integrable _ hr).const_mul p)]
  rfl

theorem outer_pos (hr : 0 < r) :
    0 < outerMass μ r ↔ μ (outside r ∩ unitInterval) ≠ 0 := by
  have he : Function.support (outerWeight r) = outside r := by
    ext x
    rw [Function.mem_support, outerWeight]
    by_cases hx : x ∈ outside r
    · rw [indicator_of_mem hx]
      exact iff_of_true (reciprocal_pos (abs_pos.mp (hr.trans hx))).ne' hx
    rw [indicator_of_notMem hx]
    simp [hx]
  rw [outerMass, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (outer_nonneg _)) (outer_integrable μ hr), he, pos_iff_ne_zero]

theorem edgeMass_eq (μ : Measure ℝ) (r : ℝ) :
    edgeMass μ r = μ.real (unitInterval ∩ edge r) / r := by
  have he : edgeWeight r = (edge r).indicator (fun _ => r⁻¹) := by
    ext x
    by_cases hx : x ∈ edge r
    · rw [edgeWeight, indicator_of_mem hx, indicator_of_mem hx, reciprocalWeight,
        show |x| = r from hx]
    rw [edgeWeight, indicator_of_notMem hx, indicator_of_notMem hx]
  rw [edgeMass, he, setIntegral_indicator (edge_measurable r), setIntegral_const, smul_eq_mul,
    div_eq_mul_inv]

theorem edge_pos (hr : 0 < r) :
    0 < edgeMass μ r ↔ μ (edge r ∩ unitInterval) ≠ 0 := by
  rw [edgeMass_eq, inter_comm, lt_div_iff₀ hr, zero_mul, measureReal_def]
  exact ⟨fun h he => by rw [he, ENNReal.toReal_zero] at h; exact h.false,
    fun h => ENNReal.toReal_pos h (measure_ne_top _ _)⟩

end Rati.SLT.ProductModel.Edge
