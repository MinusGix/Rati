/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductOddsLimit
import RatiSLTExamples.SignalCosts

/-!
# Model uncertainty persists at a nonzero signal

The exponent prior appears in the assumptions but disappears from
the limiting Bayes factor. On one event, converging model odds can
even depend on the record. Such selection is a plug-in calculation.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Set BinaryEvidence ProductModel
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {x b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  (hs : IsProbeSample P (fun i : ℕ => decay b (i + 1)) x X)
  (hb : b ∈ Icc 0 (1 / 2)) (hx : |x| ≤ 1) (hx' : x ≠ 0)
  (ha : ∀ᵐ a ∂ν, 0 ≤ a) (hp : PolynomialMass ν b)

include hs hb hx hx' ha hp

theorem model_limits :
    ∀ᵐ ω ∂P,
      let F := fun n => fullLikelihood ν (history X n ω)
      Tendsto (fun n => factor (F n)) atTop (𝓝 (-Real.log |x|)) ∧
        ∀ ρ ≥ (0 : ℝ), ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 ρ) →
          Tendsto (fun n => directProb (r n) (F n)) atTop (𝓝 (limitingProb ρ x)) ∧
          Tendsto (fun n => rewardCost (r n) 2 (F n)) atTop (𝓝 (limitingCost ρ x)) := by
  filter_upwards [decision_limits hs hb hx hx' ha hp] with ω hw
  simp_rw [direct_model_full, latent_model_full] at hw
  have hc (n : ℕ) := continuous_fullLikelihood ν (history X n ω)
  have he (n : ℕ) := fullLikelihood_pos (ν := ν) (history X n ω)
  exact ⟨factor_tendsto hx' hx hc he hw.1 hw.2,
    fun _ hρ _ hr => models_tendsto hx' hx hc he hw.1 hw.2 hr hρ⟩

omit hx in
theorem odds_decisions (hi : |x| < 1) {t : ℝ} (ht : x ^ 2 < t)
    (hu : t < ProductDecision.cost x) :
    0 < threshold x t ∧ ∀ᵐ ω ∂P, ∀ ρ ≥ (0 : ℝ), ρ ≠ threshold x t →
      ∀ᶠ n in atTop,
        let F := fullLikelihood ν (history X n ω)
        (rewardCost ρ 2 F < t ↔ ρ < threshold x t) ∧
        (t < rewardCost ρ 2 F ↔ threshold x t < ρ) := by
  refine ⟨threshold_pos hx' hi ht hu, ?_⟩
  filter_upwards [model_limits hs hb hi.le hx' ha hp] with ω hw ρ hρ hd
  have he := (hw.2 ρ hρ _ tendsto_const_nhds).2
  have h := threshold_iff hx' hi hu hρ
  rcases hd.lt_or_gt with hl | hl
  · filter_upwards [he.eventually (gt_mem_nhds (h.1.mpr hl))] with n hn
    exact ⟨iff_of_true hn hl, iff_of_false hn.not_gt hl.not_gt⟩
  filter_upwards [he.eventually (lt_mem_nhds (h.2.mpr hl))] with n hn
  exact ⟨iff_of_false hn.not_gt hl.not_gt, iff_of_true hn hl⟩

end Rati.SLT.DiscountProbe.Ages.SpeedBand
