/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriceRecovery

/-! # The magnitude laws compatible with a decoded stream

The price cuts use just the public schedule and recorded bits.
Testing the decoded costs at rational signals already suffices.
The set of normalized candidate priors consists of precisely those
with the true distribution of reward magnitudes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open Rati.Learning Rati.Learning.BinaryReports Rati.Learning.DominantBlocks
open scoped ENNReal Topology

variable {Ω : Type*} {H : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {ω : Ω}
  {μ : Measure ℝ} {r a ε : ℝ} {z : ℕ → DecisionQuery} {Z : ℕ → Bool}

variable {ν : Measure ℝ}

def MatchesCosts (V : DecisionQuery → Prop) (ν : Measure ℝ) : Prop :=
  initialPrice V = priorCost ν 1 ∧
    ∀ q, upperPrice V (signalValue q) = costProfile ν (signalValue q) 0

def MatchesPrices (z : ℕ → DecisionQuery) (Z : ℕ → Bool) := MatchesCosts (votesYes z Z)

theorem query_enumeration : ∃ z : ℕ → DecisionQuery, Function.Surjective z := by
  have h : Nonempty RationalSignal := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨z, hz⟩ := (countable_univ (α := DecisionQuery)).exists_eq_range univ_nonempty
  exact ⟨z, range_eq_univ.mp hz.symm⟩

theorem matchesCosts_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ ProductModel.unitInterval = 1) (hn : ν ProductModel.unitInterval = 1)
    (hx : IdentifiesCosts H X ω) {V : DecisionQuery → Prop}
    (hv : ReadsAnswers (queryTable H X ω μ) V) :
    MatchesCosts V ν ↔ magnitudeLaw μ = magnitudeLaw ν := by
  have hμ := hm.trans_ne one_ne_zero
  have hν := hn.trans_ne one_ne_zero
  rw [MatchesCosts, initialPrice_eq hv hm, magnitude_iff_initial hm hn]
  constructor
  · rintro ⟨hi, hh⟩
    refine ⟨(rational_costs_iff hμ hν).mp ?_, hi⟩
    intro q hq
    have hu := (upperPrice_eq hv hm hx hq).symm.trans (hh ⟨q, hq⟩)
    rw [limitingCosts_eq, limitingCosts_eq, abs_of_pos hq.1]
    change costProfile μ q 0 = costProfile ν q 0 at hu
    refine ⟨_, right_mem_Icc.mpr (profile_endpoints hμ (q : ℝ)), ?_⟩
    rw [hu]
    exact right_mem_Icc.mpr (profile_endpoints hν _)
  rintro ⟨hh, hi⟩
  refine ⟨hi, fun q => ?_⟩
  rw [upperPrice_eq hv hm hx (signalValue_mem q)]
  exact profile_of_positive_law hμ hν (samePositiveLaw_iff.mpr hh) (signalValue_mem q).1 0

theorem matchesPrices_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ ProductModel.unitInterval = 1) (hn : ν ProductModel.unitInterval = 1)
    (hz : Function.Surjective z) (hx : IdentifiesCosts H X ω)
    (hf : Fits Z (decisionStream (schedule z) H X ω μ) ε) (he : ε < 1 / 2) :
    MatchesPrices z Z ν ↔ magnitudeLaw μ = magnitudeLaw ν := by
  exact matchesCosts_iff hm hn hx (reads_answers hz hf he)

theorem ae_decodes [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ q, Follows P (H q) (signalValue q) (X q)) (hb : ∀ q, (H q).Bounded) :
    ∀ᵐ ω ∂P, (∀ q, (H q).Growing (X q) ω) →
      ∀ z, Function.Surjective z → ∀ μ : Measure ℝ, IsFiniteMeasure μ →
        μ ProductModel.unitInterval = 1 → ∀ Z ε, ε < 1 / 2 →
          Fits Z (decisionStream (schedule z) H X ω μ) ε →
            ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν ProductModel.unitInterval = 1 →
              (MatchesPrices z Z ν ↔ magnitudeLaw μ = magnitudeLaw ν) := by
  filter_upwards [ae_identifies_costs hX hb] with ω hx hg z hz μ hi hm Z ε he hf ν hj hn
  exact matchesPrices_iff hm hn hz (hx hg) hf he

end Rati.SLT.DiscountProbe.ProbePlan
