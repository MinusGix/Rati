/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryStream
import RatiSLT.DecodedPrior
import RatiSLTExamples.OscillatingSamples

/-! # Sharp tolerance of reporting errors for power-decaying probes

The result holds all the way through the critical square-root
schedule. The responses need not converge at any sampled signal.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open Rati.Learning Rati.Learning.BinaryReports Rati.Learning.DominantBlocks
open scoped ENNReal Topology

variable {Ω : Type*} {H : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {ω : Ω}
  {μ : Measure ℝ} {r a ε : ℝ} {z : ℕ → DecisionQuery} {Z : ℕ → Bool}
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : RationalSignal → ℝ} {ν : Measure ℝ}

/-- A single experiment for all normalized priors, all query listings
and all alterations of the reported choices. The fraction bound
applies to choice reports, with the underlying data left unchanged. -/
theorem power_decoding (ha : ∀ q, α q ∈ Icc (0 : ℝ) (1 / 2))
    (hx : ∀ q, Follows P (powerPlan (α q)) (signalValue q) (X q)) :
    ∀ᵐ ω ∂P, ∀ z, Function.Surjective z →
      ∀ μ ν : Measure ℝ, IsFiniteMeasure μ → IsFiniteMeasure ν →
        μ ProductModel.unitInterval = 1 → ν ProductModel.unitInterval = 1 →
          ∀ ε ≥ (0 : ℝ),
            let stream := decisionStream (schedule z) (fun q => powerPlan (α q)) X ω
            (ε < 1 / 2 → ∀ Z, Fits Z (stream μ) ε →
              (MatchesPrices z Z ν ↔ magnitudeLaw μ = magnitudeLaw ν)) ∧
            ((∃ Z, Fits Z (stream μ) ε ∧ Fits Z (stream ν) ε) ↔
              magnitudeLaw μ = magnitudeLaw ν ∨ 1 / 2 ≤ ε) := by
  filter_upwards [power_identifies ha hx] with ω hh z hz μ ν hi hj hm hn ε hε
  exact ⟨fun he _ hf => matchesPrices_iff hm hn hz hh hf he,
    common_transcript_iff hm hn (of_surjective hz) hh hε⟩

open BinaryEvidence

abbrev ProbeRows := RationalSignal → BinaryEvidence.Stream

def rowActions (q : RationalSignal) (i : ℕ) (ω : ProbeRows) : Bool := ω q i

/-- Independent copies are one concrete realization. The identification
theorem also allows dependence between rows. -/
def experimentLaw (α : RationalSignal → ℝ) : Measure ProbeRows :=
  Measure.infinitePi fun q => streamLaw (fun i => decay (α q) (i + 1) * signalValue q)

instance (α : RationalSignal → ℝ) : IsProbabilityMeasure (experimentLaw α) :=
  by unfold experimentLaw; infer_instance

theorem row_follows (α : RationalSignal → ℝ) (q : RationalSignal) :
    Follows (experimentLaw α) (powerPlan (α q)) (signalValue q) (rowActions q) := by
  have hm : MeasurePreserving (fun ω : ProbeRows => ω q) (experimentLaw α)
      (streamLaw (fun i => decay (α q) (i + 1) * signalValue q)) :=
    measurePreserving_eval_infinitePi _ q
  exact fun n => (follows_fixed (coord_sample (fun i => decay (α q) (i + 1))
    (signalValue q)) n).comp hm

theorem critical_decoding :
    ∀ᵐ ω ∂experimentLaw (fun _ => 1 / 2), ∀ z, Function.Surjective z →
      ∀ μ ν : Measure ℝ, IsFiniteMeasure μ → IsFiniteMeasure ν →
        μ ProductModel.unitInterval = 1 → ν ProductModel.unitInterval = 1 →
          ∀ ε ≥ (0 : ℝ),
            let stream := decisionStream (schedule z) (fun _ => powerPlan (1 / 2)) rowActions ω
            (ε < 1 / 2 → ∀ Z, Fits Z (stream μ) ε →
              (MatchesPrices z Z ν ↔ magnitudeLaw μ = magnitudeLaw ν)) ∧
            ((∃ Z, Fits Z (stream μ) ε ∧ Fits Z (stream ν) ε) ↔
              magnitudeLaw μ = magnitudeLaw ν ∨ 1 / 2 ≤ ε) :=
  power_decoding (α := fun _ => 1 / 2)
    (fun _ => ⟨by norm_num, le_rfl⟩) (row_follows _)

end Rati.SLT.DiscountProbe.ProbePlan
