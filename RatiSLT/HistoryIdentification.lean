/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalSamples
import RatiSLT.DecisionInterval

/-! # Identification on a countable family of stochastic histories

Every row follows its own bounded predictable plan. No independence
between rows, common schedule or shared subsequence is needed. A
single event works for all priors and all choices of cluster costs.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {Ω : Type*} {H : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {ω : Ω} {μ ν : Measure ℝ}
  {C : RationalSignal → ℝ}

def ObservedCosts (H : RationalSignal → ProbePlan) (X : RationalSignal → ℕ → Ω → Bool)
    (ω : Ω) (μ : Measure ℝ) (C : RationalSignal → ℝ) :=
  ∀ q, MapClusterPt (C q) atTop ((H q).latentLoss (X q) ω μ)

def IdentifiesCosts (H : RationalSignal → ProbePlan) (X : RationalSignal → ℕ → Ω → Bool)
    (ω : Ω) : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → μ ProductModel.unitInterval ≠ 0 →
    ∀ C, ObservedCosts H X ω μ C ↔ SamplesCosts μ C

theorem ae_identifies_costs [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : ∀ q, Follows P (H q) (signalValue q) (X q)) (hb : ∀ q, (H q).Bounded) :
    ∀ᵐ ω ∂P, (∀ q, (H q).Growing (X q) ω) → IdentifiesCosts H X ω := by
  have he (q) := (hx q).ae_cost_limits (hb q)
    ((abs_of_pos (signalValue_mem q).1).trans_le (signalValue_mem q).2.le)
  filter_upwards [ae_all_iff.mpr he] with ω hh hg μ hi hm C
  exact forall_congr' fun q => hh q (hg q) μ hi hm (C q)

namespace IdentifiesCosts
variable (h : IdentifiesCosts H X ω) [IsFiniteMeasure μ]
  (hm : μ ProductModel.unitInterval ≠ 0)
include h hm

theorem upper : ObservedCosts H X ω μ (fun q => costProfile μ (signalValue q) 0) := by
  refine (h μ inferInstance hm _).mpr fun q => ?_
  rw [limitingCosts_eq, abs_of_pos (signalValue_mem q).1]
  exact right_mem_Icc.mpr (profile_endpoints hm _)

theorem read_upper (hc : ObservedCosts H X ω μ C) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    sInf (costsAbove C r) = costProfile μ r 0 :=
  ((h μ inferInstance hm _).mp hc).read_upper hm hr

theorem compatible [IsFiniteMeasure ν] (hn : ν ProductModel.unitInterval ≠ 0)
    (hc : ObservedCosts H X ω μ C) :
    ObservedCosts H X ω ν C ↔ positiveLaw μ = positiveLaw ν :=
  (h ν inferInstance hn C).trans (((h μ inferInstance hm _).mp hc).compatible hm hn)

theorem common_costs [IsFiniteMeasure ν] (hn : ν ProductModel.unitInterval ≠ 0) :
    (∃ C, ObservedCosts H X ω μ C ∧ ObservedCosts H X ω ν C) ↔
      positiveLaw μ = positiveLaw ν := by
  refine ⟨?_, fun he => ⟨_, h.upper hm, (h.compatible hm hn (h.upper hm)).mpr he⟩⟩
  rintro ⟨C, h₁, h₂⟩
  exact (h.compatible hm hn h₁).mp h₂

end IdentifiesCosts
end Rati.SLT.DiscountProbe.ProbePlan
