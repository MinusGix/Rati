/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.QuantileMaximum
import RatiSLT.SeparatedPriors
import RatiSLT.SlabOrder

/-! # Posterior variation from unweighted slab volumes

For mutually singular alternatives to the same atom the
larger volume determines the stochastic order of total
variation. It can have a different learning coefficient
from either decision loss.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter SingularLearningTheory
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {x : W} {K : W → ℝ} {T : ℕ → ℝ} {π ν : Measure W}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] {l m : ℝ}
variable {σ ρ : ProbabilityMeasure W} {p q : unitInterval} {a b : ℝ}

theorem spikeSlab_restrict (h : (σ : Measure W) {x} = 0) (p : unitInterval) :
    (spikeSlab x p σ : Measure W).restrict {x}ᶜ =
      ENNReal.ofReal (1 - p.val) • (σ : Measure W) := by
  have hs := (measurableSet_singleton x).compl
  have hx : ∀ᵐ w ∂(σ : Measure W), w ∈ ({x} : Set W)ᶜ := by
    simpa only [ae_iff, mem_compl_iff, not_not, ofPred_mem_eq] using h
  rw [← weighted_event _ hs, spikeSlab_weight (bounded_event hs).measurable
    (by simp [eventValue]), weighted_event _ hs, Measure.restrict_eq_self_of_ae_mem hx]

theorem slab_outside (he : EndpointScale P x K T) (hx : K x = 0)
    (hp : p.val ∈ Ioo (0 : ℝ) 1)
    (hv : HasLLCExponentsOn (σ : Measure W) univ K l m) (hl : 0 < l) :
    ProbDist.QuantileScale (fun n => (P n).law x)
      (fun n => (P n).outside (spikeSlab x p σ : Measure W) x)
      (fun n => laplaceScale l m (T n)) := by
  have h := volume_no_atom hv hl hx
  refine he.outside_scale ?_ ?_ hl
  · rw [spikeSlab_mass h]
    exact hp.1
  rw [spikeSlab_restrict h]
  exact volume_smul hv (sub_pos.mpr hp.2)

theorem slab_variation (he : EndpointScale P x K T) (hx : K x = 0)
    (hy : ∀ n y, 0 < (P n).law x y)
    (hp : p.val ∈ Ioo (0 : ℝ) 1) (hq : q.val ∈ Ioo (0 : ℝ) 1)
    (hv : HasLLCExponentsOn (σ : Measure W) univ K l m) (hl : 0 < l)
    (hw : HasLLCExponentsOn (ρ : Measure W) univ K a b) (ha : 0 < a)
    (hs : (σ : Measure W) ⟂ₘ (ρ : Measure W)) :
    ProbDist.QuantileScale (fun n => (P n).law x)
      (fun n => (P n).posteriorTV (spikeSlab x p σ : Measure W) (spikeSlab x q ρ : Measure W))
      (fun n => max (laplaceScale l m (T n)) (laplaceScale a b (T n))) := by
  have h := volume_no_atom hv hl hx
  have h' := volume_no_atom hw ha hx
  have hm : (spikeSlab x p σ : Measure W).restrict {x}ᶜ ⟂ₘ
      (spikeSlab x q ρ : Measure W).restrict {x}ᶜ := by
    rw [spikeSlab_restrict h, spikeSlab_restrict h']
    exact ((hs.smul _).symm.smul _).symm
  have hi : 0 < (spikeSlab x p σ : Measure W).real {x} := by
    rw [spikeSlab_mass h]
    exact hp.1
  have hj : 0 < (spikeSlab x q ρ : Measure W).real {x} := by
    rw [spikeSlab_mass h']
    exact hq.1
  have ht (n : ℕ) := funext (fun y => (P n).posteriorTV_eq_max hm hi hj (hy n y))
  simp_rw [ht]
  exact (slab_outside he hx hp hv hl).maximum (slab_outside he hx hq hw ha)

end Rati.SLT.LawFamily
