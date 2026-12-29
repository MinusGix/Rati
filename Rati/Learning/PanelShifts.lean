/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Experiments
import Rati.Math.UniformShifts

/-!
# Consistency must detect every direction in a finite-dimensional family

The direction of a lost contrast may vary with the sample size.
The lower bound still works for pointwise consistency. Apply
almost-uniform convergence to the error probabilities themselves.
-/

noncomputable section
namespace Rati.Learning.Panel
open Filter Set
open scoped Topology

open MeasureTheory Metric

variable {V D : Type*} [NormedAddCommGroup V] [ProperSpace V]
    [MeasurableSpace V] [BorelSpace V] [MetricSpace D]
    {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {K : ∀ i, V → ProbDist (Y i) ℝ} {F : V → D} {R : ∀ i, Y i → D}

omit [ProperSpace V] in
theorem measurable_failure (hK : ∀ i y, Continuous fun x => K i x y) (hf : Continuous F)
    (R : ∀ i, Y i → D) (ε : ℝ) (i : ℕ) :
    Measurable (fun x => (K i x).chance (fun y => ε ≤ dist (R i y) (F x))) := by
  classical
  unfold ProbDist.chance ProbDist.expect
  apply Finset.measurable_fun_sum
  intro y _
  apply (hK i y).measurable.mul
  exact Measurable.ite (measurableSet_le measurable_const (continuous_const.dist hf).measurable)
    measurable_const measurable_const

/-- A pointwise consistent procedure cannot be invariant under
translations by any unit vector, even a different one at each stage. -/
theorem detect_shifts (hK : ∀ i y, Continuous fun x => K i x y)
    (hf : Continuous F) (e : InjOn F (closedBall 0 2))
    (h : Experiments.Consistent K F R) :
    ∀ᶠ i in atTop, ∀ v : V, ‖v‖ = 1 → ∃ x ∈ ball (0 : V) 1, K i x ≠ K i (x + v) := by
  obtain ⟨ε, hε, sep⟩ := Rati.Math.separate_shifts hf e
  filter_upwards [Rati.Math.small_pair_shift (measurable_failure hK hf R ε)
    (fun x => h x ε hε)] with i hi v hv
  obtain ⟨x, hx, l, r⟩ := hi v hv
  refine ⟨x, hx, fun he => ?_⟩
  have g := Experiments.error_lower (P := K) (F := F) R i (sep v hv x hx)
  rw [he, tvDist_self] at g
  unfold Experiments.error at g
  linarith only [g, l, r]

end Rati.Learning.Panel
