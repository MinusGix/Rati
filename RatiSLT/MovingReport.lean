/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TightReport

/-!
# Varying reports of a tight real statistic

A deterministic limit along simultaneous perturbations of the sample
size and the statistic suffices for convergence in law. The report need
only represent the actual output for sufficiently large sample sizes.
-/

noncomputable section
namespace Rati.SLT

open Rati.Learning MeasureTheory Set Filter
open scoped Topology ENNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {Y Z : ℕ → Ω → ℝ} {X : Ω' → ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

theorem moving_report_limit
    (hZ : TendstoInDistribution Z atTop X (fun _ => P) Q)
    (ht : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | ¬ |Z n ω| ≤ M} ≤ ENNReal.ofReal δ)
    (hY : ∀ n, AEMeasurable (Y n) P)
    (he : ∀ᶠ n in atTop, ∀ ω, Y n ω = f n (Z n ω))
    (hg : Continuous g)
    (hf : ∀ z, Tendsto (fun p : ℕ × ℝ => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (g z))) :
    TendstoInDistribution Y atTop (g ∘ X) (fun _ => P) Q := by
  have h : TightAlong P atTop Z := by
    intro δ hδ
    obtain ⟨M, hM⟩ := ht δ hδ
    refine ⟨Icc (-M) M, isCompact_Icc, ?_⟩
    filter_upwards [hM] with i hi
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le] at hi
    refine (measureReal_mono ?_).trans hi
    exact fun _ hω h' => hω (abs_le.mp h')
  refine h.limit hZ hY hg fun z => ?_
  have hz := atStatistic.stat P atTop Z z
  have hn := atStatistic.fst P atTop Z z
  refine ((hf z).comp (hn.prodMk hz)).congr' ?_
  exact (hn.eventually he).mono fun i hi => (hi i.2).symm

end Rati.SLT
