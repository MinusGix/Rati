/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MassShare
import RatiSLT.SpikeJoint

/-! # Normalized joint densities and their record marginals

Condition on a contribution to the sampling mean of a posterior cost.
The data marginal is the law tilted by the reported cost. The comparison
law simulates data at a parameter in the indicated prior region.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open Rati.Learning
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}

namespace Experiment

variable (e : Experiment P S K t c C p M F D)
include e

omit [IsProbabilityMeasure P] in
theorem jointRegion_nonneg (hS : MeasurableSet S) (hν : ν S ≠ ⊤) (A : Set W) :
    0 ≤ᵐ[P.prod (ν.restrict S)] jointRegion A F := by
  let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hν.lt_top⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hS)] with z hz
  change 0 ≤ (univ ×ˢ A).indicator (Function.uncurry F) z
  by_cases hw : z ∈ univ ×ˢ A
  · rw [indicator_of_mem hw]
    exact e.nonneg z.1 _ hz
  rw [indicator_of_notMem hw]

theorem joint_share (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤)
    (hA : MeasurableSet A) (hp : 0 < ∫ ω, cost μ ν S (F ω) ∂P)
    (hq : 0 < ν.real (S ∩ A)) (G : Set (Ω × W)) :
    |massShare (P.prod (ν.restrict S)) (jointKernel μ S F) G -
      massShare (P.prod (ν.restrict S)) (jointRegion A F) G| ≤
    2 * (∫ w in S, |density P μ S F w - A.indicator (fun _ => (1 : ℝ)) w| ∂ν) /
      (∫ ω, cost μ ν S (F ω) ∂P) := by
  rw [← e.jointKernel_total hS hμ hν] at hp ⊢
  rw [← e.jointRegion_total hS hν hA] at hq
  rw [← e.joint_gap hS hμ hν hA]
  exact massShare_dist (e.kernel_prod hS hμ hS Subset.rfl hν)
    ((e.total hS Subset.rfl hν).indicator (MeasurableSet.univ.prod hA))
    hp hq (e.jointRegion_nonneg hS hν A) G

end Experiment
end Rati.SLT.Spike
