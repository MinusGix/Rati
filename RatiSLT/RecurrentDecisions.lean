/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EventualPrices

/-! # One bit from a recurrent deployment decision

At a quoted price observe one of the two decisions made infinitely
often. Either answer is allowed if both recur. Ties go to safety.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b d ε : ℝ}
variable {Ω : Type*} {H : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {ω : Ω}
  {Y Z : ℕ → ℝ} {e : Bool}

def Recurs (Y : ℕ → ℝ) (p : ℝ) (e : Bool) : Prop :=
  ∃ᶠ n in atTop, Y n < p ↔ e = true

theorem exists_recurs (Y : ℕ → ℝ) (p : ℝ) : ∃ e, Recurs Y p e := by
  by_cases hh : ∃ᶠ n in atTop, Y n < p
  · exact ⟨true, hh.mono fun _ hn => iff_of_true hn rfl⟩
  have he := not_frequently.mp hh
  exact ⟨false, he.frequently.mono fun _ hn => iff_of_false hn (by decide)⟩

theorem no_common_decision (hl : ∀ᶠ n in atTop, Y n < p)
    (hu : ∀ᶠ n in atTop, p < Z n) (hy : Recurs Y p e) (hz : Recurs Z p e) : False := by
  obtain ⟨_, he, hh⟩ := (hy.and_eventually hl).exists
  obtain ⟨_, h₁, h₂⟩ := (hz.and_eventually hu).exists
  exact h₂.not_gt (h₁.mpr (he.mp hh))

theorem recurrent_at_cluster (hh : MapClusterPt c atTop Y) (hp : c ≠ p) :
    Recurs Y p (decide (c < p)) := by
  rcases hp.lt_or_gt with h | h
  · exact (hh.frequently (gt_mem_nhds h)).mono fun _ hn => iff_of_true hn (decide_eq_true h)
  exact (hh.frequently (lt_mem_nhds h)).mono fun _ hn =>
    iff_of_false hn.not_gt (by simp [h.not_gt])

def RecurringDecision (H : RationalSignal → ProbePlan)
    (X : RationalSignal → ℕ → Ω → Bool)
    (ω : Ω) (μ : Measure ℝ) (q p : RationalSignal) (e : Bool) :=
  Recurs ((H q).latentLoss (X q) ω μ) (signalValue p) e

namespace IdentifiesCosts
variable (h : IdentifiesCosts H X ω) [IsFiniteMeasure μ] (hm : μ ProductModel.unitInterval ≠ 0)
include h hm

theorem row (q : RationalSignal) (y : ℝ) :
    MapClusterPt y atTop ((H q).latentLoss (X q) ω μ) ↔
      y ∈ limitingCosts μ (signalValue q) := by
  let C := fun i => costProfile μ (signalValue i) 0
  let D := Function.update C q y
  have he := h.upper hm
  have hs := (h μ inferInstance hm C).mp he
  constructor
  · intro hh
    have ho : ObservedCosts H X ω μ D := by
      intro i
      by_cases hi : i = q
      · simpa only [D, hi, Function.update_self] using hh
      rw [show D i = C i from Function.update_of_ne hi y C]
      exact he i
    simpa only [D, Function.update_self] using (h μ inferInstance hm D).mp ho q
  intro hh
  have ho : SamplesCosts μ D := by
    intro i
    by_cases hi : i = q
    · simpa only [D, hi, Function.update_self] using hh
    rw [show D i = C i from Function.update_of_ne hi y C]
    exact hs i
  simpa only [D, Function.update_self] using (h μ inferInstance hm D).mpr ho q

theorem upper_choice (q p : RationalSignal)
    (hp : costProfile μ (signalValue q) 0 ≠ signalValue p) :
    RecurringDecision H X ω μ q p (decide (costProfile μ (signalValue q) 0 < signalValue p)) :=
  recurrent_at_cluster (h.upper hm q) hp

end IdentifiesCosts
end Rati.SLT.DiscountProbe.ProbePlan
