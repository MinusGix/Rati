/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbePrior
import RatiSLTExamples.CriticalPrices

/-! # Any residual transfer loss below one at critical mismatch

Both learners use the same reward prior. Only the latent learner
integrates out a shared uniform amplitude. The same event works
for every desired limit and every intervening safety price.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open ProductModel ScaleIdentity Local
variable {μ : Measure ℝ} {g : ℝ → ℝ} {p q : ℝ}

def residualExponent (c : ℝ) := 2 * c / (1 - c)

theorem Typical.residual_limit (ht : H.Typical X ω) {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    let μ := powerMeasure (residualExponent c)
    Tendsto (H.directLoss X ω μ) atTop (𝓝 0) ∧
    Tendsto (H.latentLoss X ω μ) atTop (𝓝 c) := by
  have hp := sub_pos.mpr hc.2
  have he : 0 ≤ residualExponent c :=
    div_nonneg (mul_nonneg zero_le_two hc.1) hp.le
  have hh := ht.power_limit ((by norm_num : (-1 : ℝ) < 0).trans_le he)
  have hq : residualExponent c / (residualExponent c + 2) = c := by
    rw [div_eq_iff (by positivity)]
    unfold residualExponent
    field_simp
    ring
  rw [max_eq_left he, hq] at hh
  exact hh

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem critical_residual (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, ∀ c ∈ Ico (0 : ℝ) 1,
      let μ := powerMeasure (residualExponent c)
      Tendsto (criticalPlan.directLoss X ω μ) atTop (𝓝 0) ∧
      Tendsto (criticalPlan.latentLoss X ω μ) atTop (𝓝 c) ∧
      ∀ s ∈ Ioo (0 : ℝ) c, ∀ᶠ n in atTop,
        criticalPlan.directLoss X ω μ n < s ∧ s < criticalPlan.latentLoss X ω μ n := by
  filter_upwards [(follows_fair hiid criticalPlan).ae_typical (power_bounded (by norm_num))]
    with ω ht c hc
  obtain ⟨hd, hl⟩ := (ht (power_grows le_rfl X ω)).residual_limit hc
  exact ⟨hd, hl, fun _ hs =>
    (hd.eventually (gt_mem_nhds hs.1)).and (hl.eventually (lt_mem_nhds hs.2))⟩

end Rati.SLT.DiscountProbe.ProbePlan
