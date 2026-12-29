/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.ContinuousOverlap
import RatiSLT.PopulationOverlap
import Rati.Learning.MovingExperiments

/-! # Learning an individual preserves the distinguishability of populations

When one record permits consistent recovery of its latent parameter,
the limiting overlap of two record laws is the entire common mass
of the two mixing measures. Pointwise consistency is enough.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set Experiments
open scoped ENNReal Topology

variable {W : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {Q : ∀ i, LawFamily W (A i)}
    {R : Rule A W}

omit [CompactSpace W] [BorelSpace W] in
theorem recovered_expectation
    (hc : Consistent (fun i w => (Q i).law w) id R) (μ : ProbabilityMeasure W)
    {f : W → ℝ} (hf : Continuous f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun i => ((Q i).population μ).expect (f ∘ R i)) atTop
      (𝓝 (∫ w, f w ∂(μ : Measure W))) := by
  let g := fun i w => ((Q i).law w).expect (f ∘ R i)
  have hi (i) : Integrable (g i) (μ : Measure W) :=
    integrable_finsetSum _ fun a _ => ((Q i).integrable _ a).mul_const _
  have hh (i w) : ‖g i w‖ ≤ 1 := by
    have hl := ((Q i).law w).expect_mono fun a => (hb (R i a)).1
    have hu := ((Q i).law w).expect_mono fun a => (hb (R i a)).2
    rw [ProbDist.expect_const] at hl hu
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g i w from hl)]
    exact hu
  simp_rw [population, average_expect]
  exact tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun i => (hi i).aestronglyMeasurable) (integrable_const _) (fun i => .of_forall (hh i))
    (.of_forall fun w => hc.expect_limit w hf hb)

/-- The laws need not be discrete or have densities. The conclusion
is convergence of testing error for each fixed pair of populations. -/
theorem recovered_overlap (hc : Consistent (fun i w => (Q i).law w) id R)
    (μ ν : ProbabilityMeasure W) :
    Tendsto (fun i => 1 - tvDist ((Q i).population μ) ((Q i).population ν)) atTop
      (𝓝 (((μ : Measure W) ⊓ (ν : Measure W)).real univ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨f, hf, hb, he⟩ := Math.continuous_test (μ : Measure W) (ν : Measure W) hε
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((recovered_expectation hc μ hf hb).sub (recovered_expectation hc ν hf hb))
  filter_upwards [ht.eventually (gt_mem_nhds he)] with i hi
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((Q i).population_overlap μ ν)),
    sub_lt_iff_lt_add']
  have hh := abs_expect_sub_le_tvDist_of_bounds ((Q i).population μ) ((Q i).population ν)
    (f ∘ R i) (fun a => (hb (R i a)).1) (fun a => (hb (R i a)).2)
  rw [sub_zero, one_mul] at hh
  exact lt_of_le_of_lt (sub_le_sub_left ((le_abs_self _).trans hh) _) hi

theorem recovered_singular (hc : Consistent (fun i w => (Q i).law w) id R)
    {μ ν : ProbabilityMeasure W} (h : (μ : Measure W) ⟂ₘ (ν : Measure W)) :
    Tendsto (fun i => 1 - tvDist ((Q i).population μ) ((Q i).population ν))
      atTop (𝓝 0) := by
  have hh := recovered_overlap hc μ ν
  rw [Measure.mutuallySingular_iff_disjoint, disjoint_iff] at h
  rw [h] at hh
  exact hh

end Rati.SLT.LawFamily
