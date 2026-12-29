/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ResidualValue

/-! # When does a revealed label preserve decision value?

Prefix probabilities are an exact family of tests. A strict improvement
on a fixed target always has a witness consisting of a single record.
For all targets together, equality is equivalent to factorization of
all the prefix probabilities.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}
open LawFamily

variable {T : Type*} [MeasurableSpace T] {L : W → T} {b : W → ℝ}

def hit (a : Row n) (s : Stream) : ℝ := if history coord n s = a then 1 else 0

theorem measurable_hit (a : Row n) : Measurable (hit a) :=
  (measurable_of_finite (fun x => if x = a then (1 : ℝ) else 0)).comp
    (continuous_history n).measurable

theorem hit_unit (a : Row n) (s : Stream) : hit a s ∈ Icc (0 : ℝ) 1 := by
  unfold hit
  split <;> simp

theorem signal_hit (a : Row n) : M.signal (hit a) = fun w => (M.rows n).law w a := by
  funext w
  let f (b : Row n) : ℝ := if b = a then 1 else 0
  change (∫ s, f (history coord n s) ∂M.stream w) = _
  rw [← integral_map (M.hasRows w n).measurable.aemeasurable
    (measurable_of_finite f).aestronglyMeasurable, (M.hasRows w n).map_eq,
    ProbDist.integral_toPMF]
  simp [ProbDist.expect, f]

theorem unit_row (ν : Measure W) (a : Row n) :
    UnitCost ν (fun w => (M.rows n).law w a) := by
  rw [← M.signal_hit]
  exact M.unit_signal ν (measurable_hit _) (hit_unit _)

theorem prediction_label (hg : UnitCost ν g) :
    M.prediction ν g ∘ Prod.snd =ᵐ[M.joint ν]
      labelMean (M.joint ν) Prod.snd (g ∘ Prod.fst) := by
  have he := M.prediction_condExp hg.integrable
  rw [records_sup] at he
  exact he

theorem prediction_exact (hg : UnitCost ν g) (hr : M.Reveals ν g) :
    M.prediction ν g ∘ Prod.snd =ᵐ[M.joint ν] g ∘ Prod.fst :=
  (M.prediction_label hg).trans (((M.unit_fst hg).mse_zero
    (labelMean_unit measurable_snd (M.unit_fst hg))).mp ((M.fullRisk_zero hg).mpr hr)).symm

theorem sameRisk_iff_prediction (hr : M.Reveals ν L) (hL : Measurable L) (hg : UnitCost ν g) :
    M.fullRisk ν g = labelRisk ν L g ↔
      M.prediction ν g ∘ Prod.snd =ᵐ[M.joint ν] labelMean ν L g ∘ Prod.fst := by
  have hb := labelMean_unit hL hg
  have hf := ((M.reveals_iff_factors hb.measurable).mp
    (hr.of_factors (labelMean_factors ν L g))).observable
  have he : labelRisk ν L g = M.fullRisk ν g +
      mse (M.joint ν) (labelMean (M.joint ν) Prod.snd (g ∘ Prod.fst))
        (labelMean ν L g ∘ Prod.fst) :=
    (M.mse_fst hg.measurable hb.measurable).symm.trans
      ((M.unit_fst hg).mse_split measurable_snd.comap_le (M.unit_fst hb) hf)
  rw [he, eq_comm, add_eq_left,
    (labelMean_unit measurable_snd (M.unit_fst hg)).mse_zero (M.unit_fst hb)]
  exact ⟨fun h => (M.prediction_label hg).trans h, fun h => (M.prediction_label hg).symm.trans h⟩

/-- The residual moment of one particular finite record. -/
def recordMoment (ν : Measure W) (L : W → T) (g : W → ℝ) (a : Row n) :=
  ∫ w, (M.rows n).law w a * (g w - labelMean ν L g w) ∂ν

theorem record_gain (hr : M.Reveals ν L) (hL : Measurable L) (hg : UnitCost ν g)
    (a : Row n) :
    M.fullRisk ν g + 4 * M.recordMoment ν L g a ^ 2 ≤ labelRisk ν L g := by
  have h := M.residual_gain hr hL hg (measurable_hit a) (hit_unit a)
  rw [M.signal_hit] at h
  exact h

theorem posterior_eq_of_moment (hL : Measurable L) (hg : UnitCost ν g)
    {a : Row n} (h : M.recordMoment ν L g a = 0) :
    (M.rows n).posterior ν g a = (M.rows n).posterior ν (labelMean ν L g) a := by
  unfold recordMoment at h
  simp_rw [mul_comm ((M.rows n).law _ a), sub_mul] at h
  rw [integral_sub (M.integrable_weight hg.integrable a)
    (M.integrable_weight (labelMean_unit hL hg).integrable a), sub_eq_zero] at h
  simp only [posterior, PosteriorRisk.report, posteriorMean, setIntegral_univ, h]

theorem sameRisk_iff_moments (hr : M.Reveals ν L) (hL : Measurable L) (hg : UnitCost ν g) :
    M.fullRisk ν g = labelRisk ν L g ↔ ∀ n (a : Row n), M.recordMoment ν L g a = 0 := by
  constructor
  · intro he n a
    have h := M.record_gain hr hL hg a
    rw [he] at h
    nlinarith
  · intro hm
    apply (M.sameRisk_iff_prediction hr hL hg).mpr
    have hp : M.prediction ν g = M.prediction ν (labelMean ν L g) := by
      funext s
      unfold prediction predict
      simp_rw [fun n a => M.posterior_eq_of_moment hL hg (hm n a)]
    rw [hp]
    exact M.prediction_exact (labelMean_unit hL hg) (hr.of_factors (labelMean_factors ν L g))

theorem strict_iff_record (hr : M.Reveals ν L) (hL : Measurable L) (hg : UnitCost ν g) :
    M.fullRisk ν g < labelRisk ν L g ↔ ∃ n, ∃ a : Row n, M.recordMoment ν L g a ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (hr.fullRisk_le hL hg), ne_eq,
    M.sameRisk_iff_moments hr hL hg]
  push Not
  rfl

/-- A revealed label preserves all bounded quadratic decision values
exactly when the probability of each record is a function of the label. -/
theorem sufficient_iff_records (hr : M.Reveals ν L) (hL : Measurable L) :
    (∀ g, UnitCost ν g → M.fullRisk ν g = labelRisk ν L g) ↔
      ∀ n (a : Row n), Factors ν L (fun w => (M.rows n).law w a) := by
  constructor
  · intro he n a
    have hi := M.forecast_gain hr hL (measurable_hit a) (hit_unit a)
    rw [M.signal_hit, he _ (M.unit_row ν a)] at hi
    apply (labelRisk_zero hL (M.unit_row ν a)).mp
    nlinarith
  · intro h g hg
    exact (M.sameRisk_iff_moments hr hL hg).mpr fun n a =>
      label_orthogonal hL hg (M.unit_row ν a) (h n a)

end Rati.SLT.BinaryEvidence.HistoryModel
