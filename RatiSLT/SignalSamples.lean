/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DenseCosts

/-! # Reading the upper cost from countably many selected costs

For each rational signal in the open unit interval choose any one
subsequential cost. At each interior magnitude the infimum of the
chosen costs strictly to its right recovers the upper cost.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b ε : ℝ}

abbrev RationalSignal := {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}

def signalValue (q : RationalSignal) : ℝ := q.val

theorem signalValue_mem (q : RationalSignal) : signalValue q ∈ Ioo (0 : ℝ) 1 := q.property

def SamplesCosts (μ : Measure ℝ) (C : RationalSignal → ℝ) :=
  ∀ q, C q ∈ limitingCosts μ (signalValue q)

def costsAbove (C : RationalSignal → ℝ) (r : ℝ) :=
  C '' {q | r < signalValue q}

variable {C : RationalSignal → ℝ} [IsFiniteMeasure μ]
  (hμ : μ ProductModel.unitInterval ≠ 0)
  (hs : SamplesCosts μ C)
include hμ hs

theorem SamplesCosts.glb (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsGLB (costsAbove C r) (costProfile μ r 0) := by
  constructor
  · rintro _ ⟨q, hq, rfl⟩
    have hc := hs q
    rw [limitingCosts_eq, abs_of_pos (signalValue_mem q).1] at hc
    exact (profile_order hμ hq).trans hc.1
  intro c hc
  by_contra! hh
  have he := (costProfile_right hμ hr.1).eventually (gt_mem_nhds hh)
  obtain ⟨b, hb, hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min hr.2 hb)
  let i : RationalSignal := ⟨q, hr.1.trans hq, hq'.trans_le (min_le_left _ _)⟩
  have hj : costProfile μ (signalValue i) 0 < c :=
    hi ⟨hq, hq'.trans_le (min_le_right _ _)⟩
  have hu := hs i
  rw [limitingCosts_eq, abs_of_pos (signalValue_mem i).1] at hu
  exact hj.not_ge ((hc (show C i ∈ costsAbove C r from ⟨i, hq, rfl⟩)).trans hu.2)

theorem SamplesCosts.read_upper (hr : r ∈ Ioo (0 : ℝ) 1) :
    sInf (costsAbove C r) = costProfile μ r 0 := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hr.2
  let i : RationalSignal := ⟨q, hr.1.trans hq, hq'⟩
  exact (hs.glb hμ hr).csInf_eq ⟨C i, i, hq, rfl⟩

theorem SamplesCosts.compatible [IsFiniteMeasure ν] (hν : ν ProductModel.unitInterval ≠ 0) :
    SamplesCosts ν C ↔ positiveLaw μ = positiveLaw ν := by
  constructor
  · intro hh
    refine (rational_costs_iff hμ hν).mp fun q hq => ?_
    exact ⟨C ⟨q, hq⟩, hs ⟨q, hq⟩, hh ⟨q, hq⟩⟩
  intro he q
  have hp := signalValue_mem q
  rw [← (positive_limits_iff hμ hν).mpr he _ (abs_pos.mpr hp.1.ne')
    ((abs_of_pos hp.1).trans_le hp.2.le)]
  exact hs q

end Rati.SLT.DiscountProbe.ProbePlan
