/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.ConditionalProbability

/-! # Common mass after small translations

Condition a translation-invariant measure on an open set U. Keep
the points which remain in U after translation. The translated
restriction is dominated by the original probability, and the mass
of the restriction tends to one as the translation goes to zero.
No boundary regularity of U is needed.
-/

public section
namespace Rati.Math
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {U : Set E}

theorem cond_probability (hp : μ U ≠ 0) (hf : μ U ≠ ∞) :
    IsProbabilityMeasure (cond μ U) := by
  refine ⟨?_⟩
  rw [cond_apply' MeasurableSet.univ, inter_univ, ENNReal.inv_mul_cancel hp hf]

theorem cond_mem (hU : MeasurableSet U) (hp : μ U ≠ 0) (hf : μ U ≠ ∞) :
    ∀ᵐ x ∂cond μ U, x ∈ U := by
  have := cond_probability hp hf
  exact (mem_ae_iff_prob_eq_one hU).mpr (cond_apply_self hp hf)

variable [AddGroup E] [MeasurableAdd E]

/-- The overlap region, parametrized from the untranslated side. -/
def staysIn (U : Set E) (c : E) := (fun x => x + c) ⁻¹' U

theorem measurableSet_staysIn (hU : MeasurableSet U) (c : E) :
    MeasurableSet (staysIn U c) :=
  (measurable_id.add_const c) hU

theorem translate_cond_le [μ.IsAddRightInvariant] (hU : MeasurableSet U) (c : E) :
    (((cond μ U).restrict (staysIn U c)).map fun x => x + c) ≤ cond μ U := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have hm : Measurable (fun x => x + c) := measurable_id.add_const _
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs),
    cond_apply hU, cond_apply hU]
  apply mul_le_mul_right
  refine le_trans (measure_mono inter_subset_right) ?_
  rw [staysIn, ← preimage_inter, measure_preimage_add_right, inter_comm]

variable [TopologicalSpace E] [OpensMeasurableSpace E] [ContinuousAdd E]

theorem staysIn_limit (hU : IsOpen U) (hp : μ U ≠ 0) (hf : μ U ≠ ∞)
    {c : ℕ → E} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun i => (cond μ U).real (staysIn U (c i))) atTop (𝓝 1) := by
  have := cond_probability hp hf
  have h (i) := measurableSet_staysIn hU.measurableSet (c i)
  let f := fun i => (staysIn U (c i)).indicator (1 : E → ℝ)
  have ht : ∀ᵐ x ∂cond μ U, Tendsto (fun i => f i x) atTop (𝓝 (1 : ℝ)) := by
    filter_upwards [cond_mem hU.measurableSet hp hf] with x hx
    have hy := hc.const_add x
    rw [add_zero] at hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hy.eventually (hU.mem_nhds hx)] with i hi
    exact (indicator_of_mem (show x ∈ staysIn U (c i) from hi) (1 : E → ℝ)).symm
  have hd := tendsto_integral_of_dominated_convergence (μ := cond μ U)
    (F := f) (f := fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (fun i => (measurable_one.indicator (h i)).aestronglyMeasurable) (integrable_const _)
    (fun i => .of_forall fun x => by
      by_cases hh : x ∈ staysIn U (c i) <;> simp [f, hh]) ht
  simpa only [f, integral_indicator_one (h _), integral_const, probReal_univ, one_smul] using hd

theorem cond_map_diffuse {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {ν : Measure X} [NullSingletonClass ν]
    {s : Set X} (hs : MeasurableSet s) {f : X → Y} (hf : Measurable f) (hi : InjOn f s) :
    NullSingletonClass ((cond ν s).map f) := by
  refine ⟨fun y => ?_⟩
  rw [Measure.map_apply hf (measurableSet_singleton _), cond_apply hs]
  have h : (s ∩ f ⁻¹' {y}).Subsingleton := by
    intro x hx z hz
    exact hi hx.1 hz.1 ((show f x = y from hx.2).trans (show f z = y from hz.2).symm)
  rw [h.measure_zero, mul_zero]

end Rati.Math
