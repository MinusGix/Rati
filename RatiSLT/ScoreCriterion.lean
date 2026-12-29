/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelScores

/-! # The closure of the finite-record statistics

For arbitrary populations on a compact space, identifying a continuous
mean is equivalent to uniform approximation of its integrand by
conditional means of scores of finite records.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open LawFamily Classification
open scoped ENNReal Topology

variable {W : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    {M : HistoryModel W} {n N : ℕ → ℕ} {g : W → ℝ} {ε : ℝ}

/-- Only lengths that eventually fit the schedule are eligible. -/
def Approximable (M : HistoryModel W) (g : W → ℝ) (n : ℕ → ℕ) : Prop :=
  ∀ ε > 0, ∃ k, (∀ᶠ i in atTop, k ≤ n i) ∧ ∃ t : Row k → ℝ,
    ∀ w, |((M.rows k).law w).expect t - g w| < ε

theorem approximation_iff (hc : M.ContinuousRows) (hg : Continuous g) :
    M.Approximable g n ↔ Panel.IdentifiedAlong M.panel (populationMean g) n := by
  constructor
  · intro ha μ ν he
    by_contra hne
    let δ := |populationMean g μ - populationMean g ν|
    have hd : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨k, hk, t, ht⟩ := ha _ (half_pos (half_pos hd))
    have hb (ρ : ProbabilityMeasure W) :
        |(M.panel.law k ρ).expect t - populationMean g ρ| ≤ δ / 2 / 2 :=
      score_bias ρ (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
        (fun w => (ht w).le)
    have h₁ := hb μ
    have h₂ := hb ν
    rw [he k hk] at h₁
    have h₃ : |populationMean g μ - populationMean g ν| ≤ δ / 2 := by
      rw [abs_le] at h₁ h₂ ⊢
      constructor <;> linarith
    exact (half_lt_self hd).not_ge h₃
  intro h ε hε
  obtain ⟨k, hk, r, hr, t, ht⟩ := score_robust hc hg h hε
  refine ⟨k, hk, t, fun w => ?_⟩
  let ρ : ProbabilityMeasure W := ⟨Measure.dirac w, inferInstance⟩
  have hh := ht ρ ((M.rows k).population ρ) (by rw [dist_self]; exact hr.1.le)
  change |((M.rows k).average (Measure.dirac w)).expect t -
    ∫ x, g x ∂Measure.dirac w| < ε at hh
  simpa only [average_expect, integral_dirac] using hh

/-- With a continuous real score, identification of the mean and
identification of the score distribution coincide when record laws
determine precisely the law of a continuous label. -/
theorem mean_label_iff {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : W → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ μ ν : ProbabilityMeasure W, (∀ k, M.panel.law k μ = M.panel.law k ν) ↔
      (μ : Measure W).map f = (ν : Measure W).map f) :
    Panel.Identified M.panel (populationMean g) ↔ ∀ x y, f x = f y → g x = g y := by
  constructor
  · intro hi x y he
    let δ (w : W) : ProbabilityMeasure W := ⟨Measure.dirac w, inferInstance⟩
    have hd : (Measure.dirac x).map f = (Measure.dirac y).map f := by
      rw [Measure.map_dirac, Measure.map_dirac, he]
    have hh : (∫ w, g w ∂Measure.dirac x) = ∫ w, g w ∂Measure.dirac y :=
      hi (δ x) (δ y) ((h _ _).mpr hd)
    simpa only [integral_dirac] using hh
  intro hs μ ν he
  have hh := featureLaw_eq.mp ((feature_identified_iff hf hg h).mpr hs μ ν he)
  have hi := congrArg (fun ρ : Measure ℝ => ∫ x, id x ∂ρ) hh
  rw [integral_map hg.measurable.aemeasurable measurable_id.aestronglyMeasurable,
    integral_map hg.measurable.aemeasurable measurable_id.aestronglyMeasurable] at hi
  exact hi

end Rati.SLT.BinaryEvidence.HistoryModel
