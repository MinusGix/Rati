/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignedQueries

/-! # Recovering the signed tail mean from posted prices

Signed reports need not be monotone in the signal. Use only
experiments arbitrarily close to the threshold from the right.
The strict tail mean is the cut between accepted and rejected
offers, including when the mean itself equals an endpoint.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b d ε : ℝ}
variable {Ω Ω' : Type*} {H K : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {Y : RationalSignal → ℕ → Ω' → Bool}
  {ω : Ω} {η : Ω'}
variable {g : ℝ → ℝ}
open Rati.Learning Rati.Learning.BinaryReports Rati.Learning.DominantBlocks

def acceptedNear (V : SignedQuery → Prop) (r : ℝ) (p : RationalSignal) :=
  ∀ b > r, ∃ q, signalValue q ∈ Ioo r b ∧ V (q, p)

def readSigned (V : SignedQuery → Prop) (r : ℝ) :=
  1 - 2 * readPrice (acceptedNear V r)

variable {V : SignedQuery → Prop} (h : NormalRows H X ω) [IsFiniteMeasure μ]
  (hr : 0 < r) (ho : 0 < outerMass μ r)
  (hv : ReadsAnswers (signedTable H X ω μ) V)
include h hr ho hv

theorem acceptedNear_le {p : RationalSignal} (hp : acceptedNear V r p) :
    signedPrice p ≤ report μ r id 0 := by
  by_contra! hh
  obtain ⟨b, hb, he⟩ := h.near_signed hr ho (sub_pos.mpr hh)
  obtain ⟨q, hq, ha⟩ := hp b hb
  apply hv.no _ _ ha
  filter_upwards [he q hq] with n hn
  have ht : (H q).latentReport (X q) ω μ id n < signedPrice p := by
    linarith only [(abs_lt.mp hn).2]
  exact decide_eq_false ht.not_gt

theorem acceptedNear_of_lt (hm : μ ProductModel.unitInterval ≠ 0)
    {p : RationalSignal} (hp : signedPrice p < report μ r id 0) : acceptedNear V r p := by
  obtain ⟨a, ha, he⟩ := h.near_signed hr ho (sub_pos.mpr hp)
  have hl := ((outer_radius_iff hm hr).mp ho).trans_le (priorRadius_mem hm).2
  intro b hb
  obtain ⟨q, hq⟩ := rational_query hr (lt_min hl (lt_min ha hb)) (min_le_left _ _)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (hq.2.trans_le (min_le_right _ _))
  refine ⟨q, ⟨hq.1, h₂⟩, hv.yes _ ?_⟩
  filter_upwards [he q ⟨hq.1, h₁⟩] with n hn
  have ht : signedPrice p < (H q).latentReport (X q) ω μ id n := by
    linarith only [(abs_lt.mp hn).1]
  exact decide_eq_true ht

theorem readSigned_eq (hm : μ ProductModel.unitInterval ≠ 0) :
    readSigned V r = report μ r id 0 := by
  have ht := report_between hr ho (left_mem_Icc.mpr zero_le_one) (by fun_prop) (reward_bound μ)
  have hi : (1 - report μ r id 0) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have he : readPrice (acceptedNear V r) = (1 - report μ r id 0) / 2 := by
    apply readPrice_eq hi
    · intro p hp
      have hh := acceptedNear_le h hr ho hv hp
      unfold signedPrice at hh
      linarith only [hh]
    intro p hp
    apply acceptedNear_of_lt h hr ho hv hm
    unfold signedPrice
    linarith only [hp]
  rw [readSigned, he]
  ring

end Rati.SLT.DiscountProbe.ProbePlan
