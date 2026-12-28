/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SpeedFloor
import RatiSLTExamples.ThinRate

/-!
# Equivalent finite-menu experiments, opposite decisions at zero

Two continuously mixed speeds give a sign experiment in the limit.
Under the continuous reward prior the zero output is unsupported in
that experiment. On the very same fair records, the two posteriors
choose opposite actions at a fixed price with probability tending to one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open Rati.Learning MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {Θ : Type*} [Fintype Θ] [Nonempty Θ] {v : Θ → ℝ}

theorem deficiency_of_equal_reveal (hμ : μ ≪ volume) (hν : ν ≪ volume)
    (ha : ∀ᵐ α ∂μ, 0 ≤ α) (hb : ∀ᵐ α ∂ν, 0 ≤ α)
    (he : μ.real (Iio (1 / 2)) = ν.real (Iio (1 / 2))) (hv : ∀ θ, |v θ| ≤ 1) :
    Tendsto (fun n => (experiment μ v n).deficiency (experiment ν v n)) atTop (𝓝 0) := by
  have hm : limitExperiment μ v = limitExperiment ν v := by
    have h (x : ℝ) : summary μ x = summary ν x := by
      ext b
      simp only [summary, LawFamily.report, ProbDist.mix_apply, he]
    simp_rw [limitExperiment, h]
  have ht := (deficiencies hμ ha hv).1
  rw [hm] at ht
  have hu := ht.add (deficiencies hν hb hv).2
  rw [zero_add] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => Channel.deficiency_nonneg) (fun _ => Channel.deficiency_triangle _ _ _)

theorem reveal_one (ha : ∀ᵐ α ∂μ, α < 1 / 2) : μ.real (Iio (1 / 2)) = 1 :=
  (measureReal_congr (μ := μ) (s := Iio (1 / 2)) (t := univ)
    (ha.mono fun _ h => ⟨fun _ => trivial, fun _ => mem_Iio.mpr h⟩)).trans probReal_univ

theorem uniform_reveal {a : ℝ} (hb : a < 1 / 2) : (uniformSpeed hb).real (Iio (1 / 2)) = 1 := by
  apply reveal_one
  have he : ∀ᵐ α ∂uniformSpeed hb, α ≠ 1 / 2 :=
    by
      apply Eventually.filter_mono
        (show uniformSpeed hb ≪ volume from cond_absolutelyContinuous).ae_le
      simp [ae_iff]
  filter_upwards [speed_mem hb, he] with α hα hn using hα.2.lt_of_ne hn

theorem thin_equivalence {a : ℝ} (ha : 0 ≤ a) (hb : a < 1 / 2) (hv : ∀ θ, |v θ| ≤ 1) :
    Tendsto (fun n => (experiment Thin.prior v n).deficiency
      (experiment (uniformSpeed hb) v n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (experiment (uniformSpeed hb) v n).deficiency
      (experiment Thin.prior v n)) atTop (𝓝 0) := by
  have he := (reveal_one (Thin.prior_mem.mono fun _ h => h.2)).trans (uniform_reveal hb).symm
  have hu : uniformSpeed hb ≪ volume := cond_absolutelyContinuous
  exact ⟨deficiency_of_equal_reveal Thin.prior_ac hu Thin.prior_nonneg (speed_nonneg hb ha) he hv,
    deficiency_of_equal_reveal hu Thin.prior_ac (speed_nonneg hb ha) Thin.prior_nonneg he.symm hv⟩

/-- Each fixed price strictly between zero and 1/18 works. -/
theorem thin_reversal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ n, Fin n → Ω → Bool} (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n))
    {a c : ℝ} (ha : 0 ≤ a) (hb : a < 1 / 2) (hc : 0 < c) (hc' : c < 1 / 18) :
    Tendsto (fun n => P.real {ω | ¬ (
      squareCost Thin.prior n (fun i => X n i ω) < c ∧
      c < squareCost (uniformSpeed hb) n (fun i => X n i ω))}) atTop (𝓝 0) := by
  have ht := tendstoInMeasure_iff_measureReal_norm.mp (Thin.consistent hX) c hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  refine measureReal_mono fun ω hω => ?_
  rw [mem_ofPred, sub_zero, Real.norm_eq_abs]
  exact le_trans (le_of_not_gt (fun hl => hω ⟨hl,
    hc'.trans_le (uniform_floor ha hb hn _)⟩)) (le_abs_self _)

end Rati.SLT.DiscountProbe.UnknownSpeed
