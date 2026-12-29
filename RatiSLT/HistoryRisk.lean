/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LabelRisk
import RatiSLT.HistoryPosterior

/-! # Risk of predicting a unit target from a single action history

This connects the finite likelihood calculation to the value of the
whole experiment, with no independence or full-support requirement.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}
open LawFamily

variable {T : Type*} [MeasurableSpace T] {L : W → T} {b : W → ℝ}

/-- Bayes risk if the whole stream were available. -/
def fullRisk (ν : Measure W) (g : W → ℝ) :=
  labelRisk (M.joint ν) Prod.snd (g ∘ Prod.fst)

theorem unit_fst (hg : UnitCost ν g) : UnitCost (M.joint ν) (g ∘ Prod.fst) :=
  ⟨hg.measurable.comp measurable_fst, M.ae_fst hg.mem⟩

theorem integral_fst (hg : Measurable g) :
    (∫ p, g p.1 ∂M.joint ν) = ∫ w, g w ∂ν := by
  rw [← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable,
    (M.fst_preserving ν).map_eq]

theorem mse_fst (hg : Measurable g) (hb : Measurable b) :
    mse (M.joint ν) (g ∘ Prod.fst) (b ∘ Prod.fst) = mse ν g b :=
  M.integral_fst (ν := ν) (g := fun w => (g w - b w) ^ 2) (by
    exact (hg.sub hb).pow_const (2 : ℕ))

theorem reveals_iff_factors (hg : Measurable g) :
    M.Reveals ν g ↔ Factors (M.joint ν) Prod.snd (g ∘ Prod.fst) := by
  refine ⟨fun h => h.joint_eq hg, ?_⟩
  rintro ⟨r, hr, he⟩
  exact ⟨r, hr, Measure.ae_ae_of_ae_compProd (μ := ν) (κ := M.kernel)
    (p := fun p => r p.2 = g p.1) he.symm⟩

omit [IsProbabilityMeasure ν] in
theorem fullRisk_nonneg (ν : Measure W) (g : W → ℝ) : 0 ≤ M.fullRisk ν g :=
  labelRisk_nonneg _ _ _

theorem fullRisk_zero (hg : UnitCost ν g) : M.fullRisk ν g = 0 ↔ M.Reveals ν g :=
  (labelRisk_zero measurable_snd (M.unit_fst hg)).trans
    (M.reveals_iff_factors hg.measurable).symm

theorem fullRisk_pos (hg : UnitCost ν g) : 0 < M.fullRisk ν g ↔ ¬ M.Reveals ν g :=
  (labelRisk_pos measurable_snd (M.unit_fst hg)).trans
    (not_congr (M.reveals_iff_factors hg.measurable)).symm

theorem fullRisk_le (hg : UnitCost ν g) (hb : UnitCost ν b) (h : M.Reveals ν b) :
    M.fullRisk ν g ≤ mse ν g b := by
  rw [← M.mse_fst hg.measurable hb.measurable]
  exact labelRisk_le measurable_snd (M.unit_fst hg) (M.unit_fst hb) (h.joint_eq hb.measurable)

variable {M}

theorem Reveals.fullRisk_le (h : M.Reveals ν L) (hL : Measurable L) (hg : UnitCost ν g) :
    M.fullRisk ν g ≤ labelRisk ν L g :=
  M.fullRisk_le hg (labelMean_unit hL hg) (h.of_factors (labelMean_factors ν L g))

variable (M)

theorem unit_predict (hg : UnitCost ν g) (n : ℕ) :
    UnitCost (M.joint ν) (M.predict ν g n ∘ Prod.snd) :=
  ⟨(M.measurable_predict ν g n).comp measurable_snd,
    .of_forall fun _ => (M.rows n).posterior_mem hg _⟩

/-- The law-family loss is the error on the joint space. -/
theorem bayesLoss_joint (hg : UnitCost ν g) (n : ℕ) :
    (M.rows n).bayesLoss ν g =
      mse (M.joint ν) (g ∘ Prod.fst) (M.predict ν g n ∘ Prod.snd) := by
  rw [bayesLoss, squareLoss, PosteriorRisk.risk, setIntegral_univ, mse, joint,
    Measure.integral_compProd ((M.unit_fst hg).int_sq_diff (M.unit_predict hg n))]
  refine integral_congr_ae (.of_forall fun w => ?_)
  let f : Row n → ℝ := fun a => (g w - (M.rows n).posterior ν g a) ^ 2
  change ((M.rows n).law w).expect _ = ∫ s, f (history coord n s) ∂M.stream w
  rw [← integral_map ((M.hasRows w n).measurable.aemeasurable)
    (measurable_of_finite f).aestronglyMeasurable, (M.hasRows w n).map_eq, ProbDist.integral_toPMF]
  exact congrArg ((M.rows n).law w).expect (funext fun a => sub_sq_comm _ _)

theorem bayesLoss_label (hg : UnitCost ν g) (n : ℕ) :
    (M.rows n).bayesLoss ν g =
      labelRisk (M.joint ν) (history observations n) (g ∘ Prod.fst) := by
  rw [M.bayesLoss_joint hg, labelRisk, mse, mse]
  apply integral_congr_ae
  filter_upwards [M.posterior_condExp hg.integrable n] with p hp
  exact congrArg (fun t => (g p.1 - t) ^ 2) hp

theorem bayesLoss_antitone (hg : UnitCost ν g) :
    Antitone (fun n => (M.rows n).bayesLoss ν g) := by
  intro n k h
  simp only [M.bayesLoss_label hg]
  exact labelRisk_mono (measurable_observations k) (measurable_observations n)
    ⟨fun a i => a (Fin.castLE h i), measurable_of_finite _, .rfl⟩ (M.unit_fst hg)

theorem fullRisk_le_bayesLoss (hg : UnitCost ν g) (n : ℕ) :
    M.fullRisk ν g ≤ (M.rows n).bayesLoss ν g := by
  rw [M.bayesLoss_label hg]
  exact labelRisk_mono measurable_snd (measurable_observations n)
    ⟨history coord n, (continuous_history n).measurable, .rfl⟩ (M.unit_fst hg)

/-- The optimum with the entire history is approached by ordinary
finite Bayes updates. -/
theorem bayesLoss_limit (hg : UnitCost ν g) :
    Tendsto (fun n => (M.rows n).bayesLoss ν g) atTop (𝓝 (M.fullRisk ν g)) := by
  simp only [M.bayesLoss_joint hg, fullRisk, labelRisk, mse]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_
    (integrable_const _) ?_ ?_
  · intro n
    exact ((M.unit_fst hg).int_sq_diff (M.unit_predict hg n)).aestronglyMeasurable
  · intro n
    filter_upwards [(M.unit_fst hg).abs_le (M.unit_predict hg n)] with p hp
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hp
  · have ht := M.joint_predict_limit hg.integrable
    rw [records_sup] at ht
    filter_upwards [ht] with p hp
    exact (tendsto_const_nhds.sub hp).pow _

end Rati.SLT.BinaryEvidence.HistoryModel
