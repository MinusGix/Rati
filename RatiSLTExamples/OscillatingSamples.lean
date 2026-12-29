/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.HistoryIdentification
import RatiSLTExamples.UnstablePriors

/-! # Identification when none of the observed costs converges

Use one power schedule per rational signal, allowing different
decay rates and dependent histories. The prior can be arbitrarily
close to any fixed diffuse probability prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {Ω : Type*} {H : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {ω : Ω} {μ ν : Measure ℝ}
  {C : RationalSignal → ℝ}
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : RationalSignal → ℝ} {ε : ℝ}

theorem power_identifies (ha : ∀ q, α q ∈ Icc (0 : ℝ) (1 / 2))
    (hx : ∀ q, Follows P (powerPlan (α q)) (signalValue q) (X q)) :
    ∀ᵐ ω ∂P, IdentifiesCosts (fun q => powerPlan (α q)) X ω := by
  filter_upwards [ae_identifies_costs (H := fun q => powerPlan (α q))
    hx (fun q => power_bounded (ha q).1)] with ω hh
  exact hh fun q => power_grows (ha q).2 (X q) ω

theorem oscillating_samples [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hm : μ ProductModel.unitInterval = 1) (he : 0 < ε) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ProductModel.unitInterval = 1 ∧
      (∀ A, |ν.real A - μ.real A| < ε) ∧
      ∀ (α : RationalSignal → ℝ), (∀ q, α q ∈ Icc (0 : ℝ) (1 / 2)) →
        ∀ (P : Measure Ω), IsProbabilityMeasure P →
          ∀ X, (∀ q, Follows P (powerPlan (α q)) (signalValue q) (X q)) →
            ∀ᵐ ω ∂P, IdentifiesCosts (fun q => powerPlan (α q)) X ω ∧
              ∀ q, ¬∃ c,
                Tendsto ((powerPlan (α q)).latentLoss (X q) ω ν) atTop (𝓝 c) := by
  obtain ⟨ν, hi, hh, _, hu, hd, _⟩ :=
    prescribe_near hm (countable_range signalValue)
      (range_subset_iff.mpr signalValue_mem) he
  refine ⟨ν, hi, hh, hd, fun α ha P hP X hx => ?_⟩
  have hs (q) := power_unsettled (ha q).1
    ((abs_of_pos (signalValue_mem q).1).trans_le (signalValue_mem q).2.le) (hx q)
  filter_upwards [power_identifies ha hx, ae_all_iff.mpr hs] with ω hp ht
  refine ⟨hp, fun q => (ht q ν inferInstance (hh.trans_ne one_ne_zero)).mpr ⟨(ha q).2, ?_⟩⟩
  rw [hu, abs_of_pos (signalValue_mem q).1]
  exact mem_range_self _

end Rati.SLT.DiscountProbe.ProbePlan
