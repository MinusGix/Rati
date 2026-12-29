/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RepeatedQueries
import RatiSLT.InitialCost

/-! # A binary query for a finite record

A query names a rational signal and a rational price. It requests a
decision either before any data or on the first n actions of that row.
The former comparisons can detect changes in the mass at zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b d ε : ℝ}
variable {Ω Ω' : Type*} {H K : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {Y : RationalSignal → ℕ → Ω' → Bool}
  {ω : Ω} {η : Ω'}
open Rati.Learning Rati.Learning.BinaryReports

abbrev DecisionQuery := RationalSignal × RationalSignal × Bool

def queryTable (H : RationalSignal → ProbePlan)
    (X : RationalSignal → ℕ → Ω → Bool) (ω : Ω)
    (μ : Measure ℝ) (i : DecisionQuery) (n : ℕ) :=
  decide ((H i.1).latentLoss (X i.1) ω μ (if i.2.2 then 0 else n) < signalValue i.2.1)

theorem query_initial (q p : RationalSignal) (n : ℕ) :
    queryTable H X ω μ (q, p, true) n = decide (priorCost μ 1 < signalValue p) := by
  simp [queryTable, latentLoss_empty]

theorem query_observed (q p : RationalSignal) (n : ℕ) :
    queryTable H X ω μ (q, p, false) n =
      decide ((H q).latentLoss (X q) ω μ n < signalValue p) := rfl

theorem table_of_magnitude (he : magnitudeLaw μ = magnitudeLaw ν) :
    queryTable H X ω μ = queryTable H X ω ν := by
  funext i n
  rw [queryTable, queryTable, latentLoss_of_magnitude he]

theorem query_agreement {q p : RationalSignal}
    (he : ∃ᶠ n in atTop,
      queryTable H X ω μ (q, p, false) n = queryTable K Y η ν (q, p, false) n) :
    ShareAnswer H X ω μ K Y η ν q p := by
  let A := queryTable H X ω μ (q, p, false)
  let B := queryTable K Y η ν (q, p, false)
  have hh : ∃ᶠ n in atTop, (A n = true ∧ B n = true) ∨ (A n = false ∧ B n = false) := by
    refine he.mono fun n hn => ?_
    change A n = B n at hn
    rw [hn]
    cases B n <;> simp
  have hu (e : Bool) (h : ∃ᶠ n in atTop, A n = e ∧ B n = e) :
      ShareAnswer H X ω μ K Y η ν q p := by
    refine ⟨e, h.mono fun n hn => ?_, h.mono fun n hn => ?_⟩
    · rw [← hn.1, show A n = _ from query_observed _ _ _, decide_eq_true_eq]
    rw [← hn.2, show B n = _ from query_observed _ _ _, decide_eq_true_eq]
  exact (frequently_or_distrib.mp hh).elim (hu true) (hu false)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (hm : μ ProductModel.unitInterval = 1) (hn : ν ProductModel.unitInterval = 1)
  (hx : IdentifiesCosts H X ω) (hy : IdentifiesCosts K Y η)
include hm hn hx hy

theorem table_identifies
    (he : ∀ i, ∃ᶠ n in atTop, queryTable H X ω μ i n = queryTable K Y η ν i n) :
    magnitudeLaw μ = magnitudeLaw ν := by
  rw [magnitude_iff_initial_choices hm hn]
  constructor
  · apply (dense_answers_iff (hm.trans_ne one_ne_zero) (hn.trans_ne one_ne_zero) hx hy).mp
    intro a b c d ha hab hb hc hcd hd
    obtain ⟨q, hq⟩ := rational_query ha hab hb
    obtain ⟨p, hp⟩ := rational_query hc hcd hd.le
    exact ⟨q, p, hq, hp, query_agreement (he (q, p, false))⟩
  intro p
  obtain ⟨n, hh⟩ := (he (p, p, true)).exists
  rw [query_initial, query_initial] at hh
  exact ⟨fun ht => of_decide_eq_true (hh.symm.trans (decide_eq_true ht)),
    fun ht => of_decide_eq_true (hh.trans (decide_eq_true ht))⟩

theorem distinguishing_query (he : magnitudeLaw μ ≠ magnitudeLaw ν) :
    ∃ i, ∀ᶠ n in atTop, queryTable H X ω μ i n ≠ queryTable K Y η ν i n := by
  by_contra hh
  exact he (table_identifies hm hn hx hy fun i => fun hi => hh ⟨i, hi⟩)

end Rati.SLT.DiscountProbe.ProbePlan
