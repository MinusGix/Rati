/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorPrecision
import RatiSLTExamples.ResidualReward

/-! # All-or-nothing precision for diffuse reward priors

In the slow regime some finite-prefix estimator meets decreasing
tolerances with probability tending to one. In the fast regime every
shrinking tolerance has vanishing success, even with all the actions.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open BinaryEvidence.HistoryModel ProbabilityTheory Rati.Learning.ConditionalExperiment
open scoped ENNReal Topology

variable {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] {α : ℝ}
    {u : ℝ × ℝ → ℝ}

theorem reward_precision_iff (ha : 0 < α) (hd : ν ≪ volume) :
    (model α).Precision ν Prod.fst ↔ α ≤ 1 / 4 :=
  ((model α).precision_iff_concentrates measurable_fst).trans (diffuse_reward ha hd)

theorem amplitude_precision_iff (ha : 0 < α) (hd : ν ≪ volume) :
    (model α).Precision ν Prod.snd ↔ α ≤ 1 / 4 :=
  ((model α).precision_iff_concentrates measurable_snd).trans (diffuse_amplitude ha hd)

theorem no_shrinking_reward (ha : 1 / 4 < α) (hd : ν ≪ volume)
    {f : ℕ → Stream → ℝ} (hf : ∀ n, Measurable (f n))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (model α).joint ν {p | |p.1.1 - f n p.2| ≤ r n}) atTop (𝓝 0) :=
  (model α).radius_limit measurable_fst
    ((marginal_densities ha hd).mono fun _ hw => hw.mono fun _ hs => hs.1) hf hr

theorem no_shrinking_amplitude (ha : 1 / 4 < α) (hd : ν ≪ volume)
    {f : ℕ → Stream → ℝ} (hf : ∀ n, Measurable (f n))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (model α).joint ν {p | |p.1.2 - f n p.2| ≤ r n}) atTop (𝓝 0) :=
  (model α).radius_limit measurable_snd
    ((marginal_densities ha hd).mono fun _ hw => hw.mono fun _ hs => hs.2) hf hr

/-- The reported set can be disconnected and its width can depend on
the history. Only its expected total Lebesgue measure must vanish. -/
theorem no_small_reward_set (ha : 1 / 4 < α) (hd : ν ≪ volume)
    {A : ℕ → Set (Stream × ℝ)} (hm : ∀ n, MeasurableSet (A n))
    (ht : Tendsto (fun n =>
      ∫⁻ s, volume (Prod.mk s ⁻¹' A n) ∂((model α).joint ν).map Prod.snd) atTop (𝓝 0)) :
    Tendsto (fun n => (model α).joint ν {p | (p.2, p.1.1) ∈ A n}) atTop (𝓝 0) :=
  (model α).small_report_limit measurable_fst
    ((marginal_densities ha hd).mono fun _ hw => hw.mono fun _ hs => hs.1) hm ht

theorem no_reward_estimator (ha : 1 / 4 < α) (hd : ν ≪ volume)
    (f : (n : ℕ) → Row n → ℝ) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂(model α).stream w,
      ¬ Tendsto (fun n => f n (history coord n s)) atTop (𝓝 w.1) :=
  (model α).no_estimator measurable_fst
    ((marginal_densities ha hd).mono fun _ hw => hw.mono fun _ hs => hs.1) f

/-- For an integrable reward the posterior mean still has an almost
sure limit, which almost surely differs from the truth. -/
theorem reward_limit_differs (ha : 1 / 4 < α) (hd : ν ≪ volume)
    (hi : Integrable Prod.fst ν) :
    let M := model α
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w,
      Tendsto (fun n => M.predict ν Prod.fst n s) atTop (𝓝 (M.prediction ν Prod.fst s)) ∧
        M.prediction ν Prod.fst s ≠ w.1 := by
  let M := model α
  have h := M.no_guess measurable_fst
    ((marginal_densities ha hd).mono fun _ hw => hw.mono fun _ hs => hs.1)
    (M.measurable_prediction ν Prod.fst)
  filter_upwards [M.ae_predict_limit hi, h] with w hw hw'
  exact hw.and hw'

end Rati.SLT.DiscountProbe.Saturating
