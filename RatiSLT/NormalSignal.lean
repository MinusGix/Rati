/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FisherClock
import Rati.Learning.OccupationSupport

/-! # Almost sure Gaussian score frequencies at any true signal

Weight a prefix by the next increment in log Fisher information.
The next probe is chosen from this prefix, so each weight is
known before observing the next action. The conclusion applies
on the growing paths of a bounded feedback rule.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory

structure NormalSignal (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) : Prop
    extends H.SignalPath u X ω where
  valid : |u| ≤ 1
  weights : Weights (H.fisherStep u X ω)
  moments : HasNormalMoments (H.fisherStep u X ω) (H.fisherScore u X ω)

theorem Follows.ae_normal_signal [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.NormalSignal u X ω := by
  filter_upwards [hx.ae_signal_path hb, hx.ae_predictable_clock hb hu] with ω hh hm ht
  have hr := hm ht
  refine ⟨hh ht, hu, ?_, ?_⟩
  · rw [fisherStep_eq]
    exact hr.weights
  rw [fisherStep_eq, fisherScore_eq]
  exact hr.moments

theorem fisher_mass (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    mass (H.fisherStep u X ω) n = log (H.fisherTime u X ω n) - log 2 := by
  unfold mass fisherStep
  rw [Finset.sum_range_sub (fun i => log (H.fisherTime u X ω i))]
  simp [fisherTime, information]

theorem SignalPath.information_top (h : H.SignalPath u X ω) (hu : |u| ≤ 1) :
    Tendsto (fun n => information (H.designs X ω n) u) atTop atTop :=
  tendsto_atTop_mono (fun _ => information_lower (h.bounded.probes_le _) hu)
    (h.strength_top.const_mul_atTop (mul_pos zero_lt_two curvature_pos))

namespace NormalSignal
variable (h : H.NormalSignal u X ω)
include h

theorem normal : SampleLimit (H.fisherStep u X ω) (H.fisherScore u X ω) id :=
  h.moments.distribution h.weights

theorem recurrent (a : ℝ) : MapClusterPt a atTop (H.fisherScore u X ω) :=
  h.moments.recurrent h.weights a

theorem frequency {A : Set ℝ} (hA : MeasurableSet A) (hb : gaussianReal 0 1 (frontier A) = 0) :
    Tendsto (fraction (H.fisherStep u X ω) (fun i => H.fisherScore u X ω i ∈ A))
      atTop (𝓝 ((gaussianReal 0 1).real A)) :=
  h.moments.frequency h.weights hA hb

theorem excursions (a : ℝ) :
    (∃ᶠ i in atTop, H.fisherScore u X ω i < -a) ∧
    (∃ᶠ i in atTop, a < H.fisherScore u X ω i) :=
  ⟨mapClusterPt_iff_frequently.mp (h.recurrent (-a - 1)) (Iio (-a))
      (Iio_mem_nhds (by linarith)),
    mapClusterPt_iff_frequently.mp (h.recurrent (a + 1)) (Ioi a)
      (Ioi_mem_nhds (by linarith))⟩

end NormalSignal
end Rati.SLT.DiscountProbe.ProbePlan
