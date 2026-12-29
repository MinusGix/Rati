/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerPosterior
import RatiSLTExamples.SaturatingPower

/-! # What the posterior learns about rewards with unknown amplitude

The prior may correlate reward and amplitude, have atoms, or be diffuse.
The classification includes all degeneracies on the zero-product axis.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open BinaryEvidence.HistoryModel
open scoped ENNReal Topology

variable {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] {α : ℝ}
    {u : ℝ × ℝ → ℝ}

def response (w : ℝ × ℝ) := curve (w.1 * w.2) w.2

theorem measurable_response (d : ℝ) : Measurable fun w => response w d := by
  unfold response curve
  fun_prop

def model (α : ℝ) := (powerPlan α).responseModel response measurable_response

theorem model_stream (α : ℝ) (w : ℝ × ℝ) :
    (model α).stream w = (plan (powerPlan α) w.1 w.2).actionLaw 1 := rfl

def leading (w : ℝ × ℝ) := w.1 * w.2

def coefficients (w : ℝ × ℝ) := (leading w, leading w * w.2)

theorem measurable_leading : Measurable leading := measurable_fst.mul measurable_snd

theorem measurable_coefficients : Measurable coefficients :=
  measurable_leading.prodMk (measurable_leading.mul measurable_snd)

omit [IsProbabilityMeasure ν] in
theorem reveals_leading (ha : α ∈ Ioc (0 : ℝ) (1 / 2)) :
    (model α).Reveals ν leading :=
  reveals_of_estimator ((powerPlan α).logitEstimate 1)
    (.of_forall fun w => product_recovery ha w.1 w.2)

omit [IsProbabilityMeasure ν] in
theorem reveals_coefficients (ha : α ∈ Ioc (0 : ℝ) (1 / 4)) :
    (model α).Reveals ν coefficients := by
  apply (reveals_leading ⟨ha.1, ha.2.trans (by norm_num)⟩).prod
  refine reveals_of_estimator (fun n a => (powerPlan α).logitEstimate 2 n a / (-2)) ?_
  refine .of_forall fun w => ?_
  filter_upwards [power_derivatives ha.1 (curve_analytic (leading w) w.2)] with s hs
  have ht := (hs 2 (by push_cast; linarith [ha.2])).div_const (-2)
  rw [show response w = curve (leading w) w.2 from rfl, curvature,
    show -2 * leading w * w.2 / -2 = leading w * w.2 by ring] at ht
  exact ht

private theorem identifies_of_same {T : Type*} [MeasurableSpace T] [StandardBorelSpace T]
    {L : ℝ × ℝ → T} (ha : 0 < α) (h : (model α).Reveals ν L)
    (hl : ∀ w z, L w = L z → sameObservables α w.1 w.2 z.1 z.2) :
    (model α).Identifies ν L := by
  refine h.identifies_on (p := fun _ => True) (.of_forall fun _ => trivial) ?_
  intro w z _ _ he hs
  rw [model_stream, model_stream] at hs
  exact (power_singular ha).mp hs (hl w z he)

/-- Through the quarter-power boundary both response coefficients are visible. -/
theorem identifies_coefficients (ha : α ∈ Ioc (0 : ℝ) (1 / 4)) :
    (model α).Identifies ν coefficients :=
  identifies_of_same ha.1 (reveals_coefficients ha)
    (fun _ _ he => ⟨fun _ => congrArg Prod.fst he, fun _ => congrArg Prod.snd he⟩)

/-- Beyond the quarter-power boundary and through one half, the product
is the maximal exactly recoverable statistic. -/
theorem identifies_leading (ha : α ∈ Ioc (1 / 4 : ℝ) (1 / 2)) :
    (model α).Identifies ν leading :=
  identifies_of_same (lt_trans (by norm_num) ha.1)
    (reveals_leading ⟨lt_trans (by norm_num) ha.1, ha.2⟩)
    (fun _ _ he => ⟨fun _ => he, fun h => (ha.1.not_ge h).elim⟩)

/-- Beyond one half, every exactly recoverable statistic is constant
almost everywhere under the prior. -/
theorem identifies_constant (ha : 1 / 2 < α) :
    (model α).Identifies ν (fun _ => (0 : ℝ)) :=
  identifies_of_same (lt_trans (by norm_num) ha) (reveals_const _ _ _)
    (fun _ _ _ => ⟨fun h => (ha.not_ge h).elim, fun h => (ha.not_ge (h.trans (by norm_num))).elim⟩)


omit [IsProbabilityMeasure ν] in
theorem reveals_reward (ha : α ∈ Ioc (0 : ℝ) (1 / 4)) (hy : ∀ᵐ w ∂ν, w.2 ≠ 0) :
    (model α).Reveals ν Prod.fst :=
  reveals_of_estimator (rewardFit (powerPlan α)) (hy.mono fun w hw => reward_recovery ha hw w.1)

omit [IsProbabilityMeasure ν] in
theorem reveals_pair (ha : α ∈ Ioc (0 : ℝ) (1 / 4)) (hp : ∀ᵐ w ∂ν, leading w ≠ 0) :
    (model α).Reveals ν id := by
  have hy : ∀ᵐ w ∂ν, w.2 ≠ 0 := hp.mono fun w h he => h (by simp [leading, he])
  exact (reveals_reward ha hy).prod (K := Prod.snd)
    (reveals_of_estimator (amplitudeFit (powerPlan α))
      (hp.mono fun _ hw => amplitude_recovery ha hw))

theorem reward_concentrates_iff (ha : 0 < α) (hy : ∀ᵐ w ∂ν, w.2 ≠ 0) :
    (model α).Concentrates ν Prod.fst ↔
      α ≤ 1 / 4 ∨ (α ≤ 1 / 2 ∧ Factors ν leading Prod.fst) ∨
      ∃ x : ℝ, ∀ᵐ w ∂ν, w.1 = x := by
  by_cases h : α ≤ 1 / 4
  · exact iff_of_true ((reveals_reward ⟨ha, h⟩ hy).concentrates measurable_fst) (Or.inl h)
  by_cases h' : α ≤ 1 / 2
  · rw [(identifies_leading ⟨lt_of_not_ge h, h'⟩).concentrates_iff measurable_fst]
    refine ⟨fun hf => Or.inr (Or.inl ⟨h', hf⟩), ?_⟩
    rintro (h₀ | ⟨_, hf⟩ | ⟨x, hx⟩)
    · exact (h h₀).elim
    · exact hf
    · exact ⟨fun _ => x, measurable_const, hx⟩
  rw [(identifies_constant (lt_of_not_ge h')).concentrates_iff measurable_fst,
    factors_const_iff]
  simp only [h, h', false_and, false_or]

theorem reward_learns_iff (ha : 0 < α) (hy : ∀ᵐ w ∂ν, w.2 ≠ 0)
    (hi : Integrable Prod.fst ν) :
    (model α).Learns ν Prod.fst ↔
      α ≤ 1 / 4 ∨ (α ≤ 1 / 2 ∧ Factors ν leading Prod.fst) ∨
      ∃ x : ℝ, ∀ᵐ w ∂ν, w.1 = x :=
  ((model α).concentrates_iff_learns measurable_fst hi).symm.trans
    (reward_concentrates_iff ha hy)

theorem known_amplitude (ha : α ∈ Ioc (0 : ℝ) (1 / 2))
    {y : ℝ} (hy : y ≠ 0) (h : ∀ᵐ w ∂ν, w.2 = y) :
    (model α).Concentrates ν Prod.fst := by
  refine ((reveals_leading ha).of_factors ?_).concentrates measurable_fst
  refine ⟨fun p => p / y, measurable_id.div_const y, ?_⟩
  filter_upwards [h] with w hw
  simp [leading, hw, hy]

end Rati.SLT.DiscountProbe.Saturating
