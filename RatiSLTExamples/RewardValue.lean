/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OrderedValue
import RatiSLT.PrefixValue
import RatiSLTExamples.DiffuseReward

/-! # Value beyond learning the reward–amplitude product

For the saturating response, the first action tests the ordering of
rewards inside each product class. This works with signed rewards,
positive amplitudes and arbitrarily dependent priors.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open BinaryEvidence.HistoryModel ProbabilityTheory
open scoped ENNReal Topology

variable {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] {α : ℝ}
    {u : ℝ × ℝ → ℝ}
open LawFamily

/-- The event that the first action is positive. -/
def firstYes := hit (follow (fun _ : Fin 0 => false) true)

theorem firstYes_mean (α : ℝ) (w : ℝ × ℝ) :
    (model α).signal firstYes w = choice (leading w / (1 + w.2)) true := by
  rw [firstYes, signal_hit]
  change ((powerPlan α).readout (response w)).law 1 (0 + 1)
    (follow (fun _ : Fin 0 => false) true) = _
  rw [law_follow, law_apply]
  simp [likelihood, readout, powerPlan, fixed, decay, response, curve, leading]

theorem increasing_choice : StrictMono fun z => choice z true := by
  intro x y h
  change choice x true < choice y true
  have heq (z : ℝ) : choice z true = Real.exp z / (Real.exp z + Real.exp (-z)) := by
    simp [choice, Rati.Irrationality.boltzPolicy_apply, sign]
  rw [heq, heq, div_lt_div_iff₀ (by positivity) (by positivity)]
  have he : Real.exp x * Real.exp (-y) < Real.exp y * Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
    linarith
  nlinarith only [he]

/-- The first action probability increases with reward at fixed product,
even for negative rewards. -/
theorem firstYes_lt {w v : ℝ × ℝ} (α : ℝ) (hw : 0 < w.2) (hv : 0 < v.2)
    (he : leading w = leading v) (hx : w.1 < v.1) :
    (model α).signal firstYes w < (model α).signal firstYes v := by
  rw [firstYes_mean, firstYes_mean]
  apply increasing_choice
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  unfold leading at he ⊢
  nlinarith only [he, mul_lt_mul_of_pos_right hx (mul_pos hw hv)]

theorem firstYes_order (α : ℝ) (hy : ∀ᵐ w ∂ν, 0 < w.2)
    (hm : ∀ w v, u w < u v → w.1 < v.1) :
    ∀ᵐ p ∂labelPair ν measurable_leading, u p.1 ≠ u p.2 →
      0 < ((model α).signal firstYes p.1 - (model α).signal firstYes p.2) *
        (u p.1 - u p.2) := by
  filter_upwards [labelPair_ae measurable_leading hy,
    labelPair_same (ν := ν) measurable_leading] with p hp he
  intro hn
  rcases hn.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg
      (sub_neg.mpr (firstYes_lt α hp.1 hp.2 he (hm _ _ h))) (sub_neg.mpr h)
  · exact mul_pos
      (sub_pos.mpr (firstYes_lt α hp.2 hp.1 he.symm (hm _ _ h))) (sub_pos.mpr h)

/-- An oracle handed the exact product benefits from just one action.
The initial probe does not depend on the decay exponent. -/
theorem firstYes_value (α : ℝ) (hy : ∀ᵐ w ∂ν, 0 < w.2)
    (hu : UnitCost ν u) (hm : ∀ w v, u w < u v → w.1 < v.1) :
    (model α).testRisk ν leading firstYes u < labelRisk ν leading u ↔ ¬ Factors ν leading u :=
  (model α).test_gain measurable_leading hu (measurable_hit _) (hit_unit _)
    (firstYes_order α hy hm)

/-- The full history beats the product precisely on those monotone
reward scores which the product does not already determine. -/
theorem reward_gain_iff (ha : α ∈ Ioc (0 : ℝ) (1 / 2)) (hy : ∀ᵐ w ∂ν, 0 < w.2)
    (hu : UnitCost ν u) (hm : ∀ w v, u w < u v → w.1 < v.1) :
    (model α).fullRisk ν u < labelRisk ν leading u ↔ ¬ Factors ν leading u := by
  apply (model α).ordered_gain measurable_leading (reveals_leading ha) hu
    (Y := firstYes) (measurable_hit _) (hit_unit _)
  exact firstYes_order α hy hm

/-- In the middle regime positive risk and a strict advantage over
knowing the product go together. -/
theorem middle_value (ha : α ∈ Ioc (1 / 4 : ℝ) (1 / 2)) (hy : ∀ᵐ w ∂ν, 0 < w.2)
    (hu : UnitCost ν u) (hm : ∀ w v, u w < u v → w.1 < v.1) :
    (0 < (model α).fullRisk ν u ∧ (model α).fullRisk ν u < labelRisk ν leading u) ↔
      ¬ Factors ν leading u := by
  rw [(model α).fullRisk_pos hu, (identifies_leading ha).reveals_iff,
    reward_gain_iff ⟨by linarith [ha.1], ha.2⟩ hy hu hm, and_self]

/-- Any strictly increasing scale that is unit-valued on the prior.
A nonsingular component suffices, and atoms are allowed. -/
theorem reward_score_value (ha : α ∈ Ioc (1 / 4 : ℝ) (1 / 2)) (hy : ∀ᵐ w ∂ν, 0 < w.2)
    (hd : ¬ ν ⟂ₘ volume) {f : ℝ → ℝ} (hf : StrictMono f)
    (hb : ∀ᵐ w ∂ν, f w.1 ∈ Icc (0 : ℝ) 1) :
    0 < (model α).fullRisk ν (f ∘ Prod.fst) ∧
      (model α).fullRisk ν (f ∘ Prod.fst) < labelRisk ν leading (f ∘ Prod.fst) := by
  have hu : UnitCost ν (f ∘ Prod.fst) := ⟨hf.monotone.measurable.comp measurable_fst, hb⟩
  apply (middle_value ha hy hu (fun _ _ h => hf.lt_iff_lt.mp h)).mpr
  intro he
  have e := hf.monotone.measurable.measurableEmbedding hf.injective
  exact hd (singular_of_reward_factor (he.trans
    ⟨e.invFun, e.measurable_invFun, .of_forall fun w => (e.leftInverse_invFun w.1).symm⟩))

/-- For bounded signed rewards, the scale is affine. All sufficiently
long histories outperform every product-based rule. -/
theorem reward_beats_product (ha : α ∈ Ioc (1 / 4 : ℝ) (1 / 2)) (hy : ∀ᵐ w ∂ν, 0 < w.2)
    (hd : ¬ ν ⟂ₘ volume) (hb : ∀ᵐ w ∂ν, |w.1| ≤ 1) :
    let g := fun w : ℝ × ℝ => (w.1 + 1) / 2
    0 < (model α).fullRisk ν g ∧
      ∀ᶠ n in atTop, ∀ b, UnitCost ν b → Factors ν leading b →
        ((model α).rows n).bayesLoss ν g < mse ν g b := by
  let f := fun x : ℝ => (x + 1) / 2
  have hf : StrictMono f := by intro x y h; unfold f; linarith
  have hu : UnitCost ν (f ∘ Prod.fst) := by
    refine ⟨hf.monotone.measurable.comp measurable_fst, ?_⟩
    filter_upwards [hb] with w hw
    change (w.1 + 1) / 2 ∈ Icc (0 : ℝ) 1
    constructor <;> linarith [(abs_le.mp hw).1, (abs_le.mp hw).2]
  have h := reward_score_value ha hy hd hf hu.mem
  exact ⟨h.1, (model α).eventually_beats_label measurable_leading hu h.2⟩

/-- A threshold may be fully resolved even if the reward is uncertain.
Otherwise the first action witnesses strictly positive decision value. -/
def above (t : ℝ) (w : ℝ × ℝ) : ℝ := if t < w.1 then 1 else 0

theorem above_unit (ν : Measure (ℝ × ℝ)) (t : ℝ) : UnitCost ν (above t) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    measurable_const measurable_const, .of_forall fun w => ?_⟩
  unfold above
  split <;> simp

theorem above_lt {t : ℝ} {w v : ℝ × ℝ} (ht : above t w < above t v) :
    w.1 ≤ t ∧ t < v.1 := by
  unfold above at ht
  split_ifs at ht <;> simp_all
  linarith

theorem threshold_value (ha : α ∈ Ioc (1 / 4 : ℝ) (1 / 2))
    (hy : ∀ᵐ w ∂ν, 0 < w.2) (t : ℝ) :
    (0 < (model α).fullRisk ν (above t) ∧
      (model α).fullRisk ν (above t) < labelRisk ν leading (above t)) ↔
        ¬ Factors ν leading (above t) :=
  middle_value ha hy (above_unit ν t) fun _ _ h => (above_lt h).1.trans_lt (above_lt h).2

theorem sign_known (ha : α ∈ Ioc (0 : ℝ) (1 / 2)) (hy : ∀ᵐ w ∂ν, 0 < w.2) :
    (model α).fullRisk ν (above 0) = 0 := by
  apply ((model α).fullRisk_zero (above_unit ν 0)).mpr
  refine (reveals_leading ha).of_factors ⟨fun p => if 0 < p then 1 else 0,
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const, ?_⟩
  filter_upwards [hy] with w hw
  simp only [above, Function.comp_apply, leading, mul_pos_iff_of_pos_right hw]

theorem firstYes_sign {w v : ℝ × ℝ} (α : ℝ) (hw : 0 < w.2) (hv : 0 < v.2)
    (h : above 0 w < above 0 v) :
    (model α).signal firstYes w < (model α).signal firstYes v := by
  rw [firstYes_mean, firstYes_mean]
  apply increasing_choice
  obtain ⟨hw', hv'⟩ := above_lt h
  exact lt_of_le_of_lt
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hw' hw.le)
      (by positivity)) (div_pos (mul_pos hv' hv) (by positivity))

/-- Even in the fast regime, the first record alone improves the
prediction of a positive reward whenever there was prior uncertainty. -/
theorem first_sign_value (α : ℝ) (hy : ∀ᵐ w ∂ν, 0 < w.2) :
    ((model α).rows 1).bayesLoss ν (above 0) < labelRisk ν (fun _ => (0 : ℝ)) (above 0) ↔
      ¬ Factors ν (fun _ => (0 : ℝ)) (above 0) := by
  let L := fun _ : ℝ × ℝ => (0 : ℝ)
  let a := follow (fun _ : Fin 0 => false) true
  rw [(model α).bayesLoss_label (above_unit ν 0)]
  apply (model α).ordered_gain_on (L := L) measurable_const (above_unit ν 0)
    (Y := firstYes) (measurable_hit _) (hit_unit _) (measurable_observations 1)
    ((model α).baseline_available (ν := ν) (Z := history observations 1) (L := L)
      ⟨fun _ => 0, measurable_const, .rfl⟩ (above 0))
    ⟨fun b => if b = a then 1 else 0, measurable_of_finite _, .rfl⟩
  filter_upwards [labelPair_ae (L := L) measurable_const hy] with p hp
  intro hn
  rcases hn.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg
      (sub_neg.mpr (firstYes_sign α hp.1 hp.2 h)) (sub_neg.mpr h)
  exact mul_pos (sub_pos.mpr (firstYes_sign α hp.2 hp.1 h)) (sub_pos.mpr h)

/-- Above one half the sign cannot be recovered, yet its risk already
drops strictly after one action and stays below the no-data risk. -/
theorem fast_sign_value (ha : 1 / 2 < α) (hy : ∀ᵐ w ∂ν, 0 < w.2)
    (hn : ¬ ∃ c, ∀ᵐ w ∂ν, above 0 w = c) :
    0 < (model α).fullRisk ν (above 0) ∧
      ∀ n, 1 ≤ n → ((model α).rows n).bayesLoss ν (above 0) <
        labelRisk ν (fun _ => (0 : ℝ)) (above 0) := by
  have hf := mt (factors_const_iff (ν := ν) (g := above 0) (0 : ℝ)).mp hn
  rw [(model α).fullRisk_pos (above_unit ν 0), (identifies_constant ha).reveals_iff]
  exact ⟨hf, fun _ h => lt_of_le_of_lt ((model α).bayesLoss_antitone (above_unit ν 0) h)
    ((first_sign_value α hy).mpr hf)⟩

end Rati.SLT.DiscountProbe.Saturating
