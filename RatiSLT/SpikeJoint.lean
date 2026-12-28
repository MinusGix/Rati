/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingKernel

/-! # Lifting a cutoff from parameters to the joint law of records and draws

For fixed parameter w, the posterior kernel is between zero and the
likelihood ratio. Thus the difference from the likelihood ratio restricted
to a parameter event has a fixed sign across all records. Integrating out
the records preserves the entire L¹ distance.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}

/-- Joint density relative to the null data law times the numerator prior.
The atom has unit mass. For mass R use the denominator prior μ / R. -/
def jointKernel (μ : Measure W) (S : Set W) (F : Ω → W → ℝ) (z : Ω × W) :=
  kernel μ S (F z.1) z.2

/-- Draw w in the prior region A, then draw data under w. -/
def jointRegion (A : Set W) (F : Ω → W → ℝ) : Ω × W → ℝ :=
  (univ ×ˢ A).indicator (Function.uncurry F)

namespace Experiment

variable (e : Experiment P S K t c C p M F D)
include e

omit [IsProbabilityMeasure P] in
theorem point_gap (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (A : Set W) {w : W} (hw : w ∈ S) :
    (∫ ω, |jointKernel μ S F (ω, w) - jointRegion A F (ω, w)| ∂P) =
      |density P μ S F w - A.indicator (fun _ => (1 : ℝ)) w| := by
  by_cases ha : w ∈ A
  · have hn (ω : Ω) : kernel μ S (F ω) w ≤ F ω w := (e.kernel_mem hS μ ω hw).2
    have hh : density P μ S F w ≤ 1 := (e.density_mem hS hμ hw).2
    simp only [jointKernel, jointRegion, mem_prod, mem_univ, true_and, ha, indicator_of_mem,
      Function.uncurry_apply_pair, abs_of_nonpos (sub_nonpos.mpr (hn _)),
      abs_of_nonpos (sub_nonpos.mpr hh)]
    rw [integral_neg, integral_sub (e.integrable_kernel hS hμ hw) (e.mean w hw).1, (e.mean w hw).2]
    rfl
  · have hn (ω : Ω) := (e.kernel_mem hS μ ω hw).1
    simp only [jointKernel, jointRegion, mem_prod, mem_univ, true_and, ha, not_false_eq_true,
      indicator_of_notMem, sub_zero, abs_of_nonneg (hn _),
      abs_of_nonneg (e.density_mem hS hμ hw).1]
    rfl

theorem joint_gap (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤)
    (hA : MeasurableSet A) :
    (∫ z, |jointKernel μ S F z - jointRegion A F z| ∂P.prod (ν.restrict S)) =
      ∫ w in S, |density P μ S F w - A.indicator (fun _ => (1 : ℝ)) w| ∂ν := by
  let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hν.lt_top⟩
  have hi := e.kernel_prod hS hμ hS Subset.rfl hν
  have hj := (e.total hS Subset.rfl hν).indicator (MeasurableSet.univ.prod hA)
  refine (integral_prod_symm _ (hi.sub hj).abs).trans ?_
  exact setIntegral_congr_fun hS fun _ hw => e.point_gap hS hμ A hw

theorem joint_event (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤)
    (hA : MeasurableSet A) (G : Set (Ω × W)) :
    |(∫ z in G, jointKernel μ S F z ∂P.prod (ν.restrict S)) -
      ∫ z in G, jointRegion A F z ∂P.prod (ν.restrict S)| ≤
        ∫ w in S, |density P μ S F w - A.indicator (fun _ => (1 : ℝ)) w| ∂ν := by
  have hi : Integrable (jointKernel μ S F) (P.prod (ν.restrict S)) :=
    e.kernel_prod hS hμ hS Subset.rfl hν
  have hj : Integrable (jointRegion A F) (P.prod (ν.restrict S)) :=
    (e.total hS Subset.rfl hν).indicator (MeasurableSet.univ.prod hA)
  rw [← e.joint_gap hS hμ hν hA, ← integral_sub hi.restrict hj.restrict]
  exact abs_integral_le_integral_abs.trans (setIntegral_le_integral (hi.sub hj).abs
    (ae_of_all _ fun _ => abs_nonneg _))

theorem jointKernel_integral (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤) (G : Set Ω) :
    (∫ z in G ×ˢ univ, jointKernel μ S F z ∂P.prod (ν.restrict S)) =
      ∫ ω in G, cost μ ν S (F ω) ∂P := by
  let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hν.lt_top⟩
  have hi : Integrable (jointKernel μ S F) ((P.restrict G).prod (ν.restrict S)) :=
    (e.kernel_prod hS hμ hS Subset.rfl hν).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ hi]
  simp only [jointKernel, kernel, integral_div, cost]

theorem jointRegion_integral (hS : MeasurableSet S) (hν : ν S ≠ ⊤)
    (hA : MeasurableSet A) (G : Set Ω) :
    (∫ z in G ×ˢ univ, jointRegion A F z ∂P.prod (ν.restrict S)) =
      ∫ w in S ∩ A, ∫ ω in G, F ω w ∂P ∂ν := by
  let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hν.lt_top⟩
  have hj : Integrable (jointRegion A F) ((P.restrict G).prod (ν.restrict S)) :=
    (e.product hS Subset.rfl hν).indicator (MeasurableSet.univ.prod hA)
  rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hj,
    ← setIntegral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ A <;> simp [jointRegion, hw]

theorem jointKernel_total (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤) :
    (∫ z, jointKernel μ S F z ∂P.prod (ν.restrict S)) = ∫ ω, cost μ ν S (F ω) ∂P := by
  simpa only [univ_prod_univ, setIntegral_univ] using e.jointKernel_integral hS hμ hν univ

theorem jointRegion_total (hS : MeasurableSet S) (hν : ν S ≠ ⊤) (hA : MeasurableSet A) :
    (∫ z, jointRegion A F z ∂P.prod (ν.restrict S)) = ν.real (S ∩ A) := by
  have hh := e.jointRegion_integral hS hν hA univ
  rw [univ_prod_univ] at hh
  simp only [setIntegral_univ] at hh
  rw [hh]
  refine (setIntegral_congr_fun (g := fun _ => (1 : ℝ)) (hS.inter hA)
    (fun w hw => (e.mean w hw.1).2)).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_one]

theorem record_event (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤)
    (hA : MeasurableSet A) (G : Set Ω) :
    |(∫ ω in G, cost μ ν S (F ω) ∂P) - ∫ w in S ∩ A, ∫ ω in G, F ω w ∂P ∂ν| ≤
      ∫ w in S, |density P μ S F w - A.indicator (fun _ => (1 : ℝ)) w| ∂ν := by
  have hh := e.joint_event hS hμ hν hA (G ×ˢ univ)
  rw [e.jointKernel_integral hS hμ hν, e.jointRegion_integral hS hν hA] at hh
  exact hh

theorem moving_record (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤)
    (hA : MeasurableSet A) {R : ℝ} (hR : 0 < R) (G : Set Ω) :
    |R * (∫ ω in G, movingCost μ ν S R (F ω) ∂P) - ∫ w in S ∩ A, ∫ ω in G, F ω w ∂P ∂ν| ≤
      ∫ w in S, |density P (relative μ R) S F w - A.indicator (fun _ => (1 : ℝ)) w| ∂ν := by
  simpa only [fun ω => cost_relative μ ν S (F ω) hR, integral_const_mul] using
    e.record_event hS (relative_finite R hμ) hν hA G

end Experiment
end Rati.SLT.Spike
