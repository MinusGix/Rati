/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.QueryMajority
import RatiSLT.Transcripts

/-! # Recovering costs by majority votes and price cuts

An affirmative vote is sufficient if it recurs at the ends of
blocks for this query. The price cut includes 1 as a fallback
when no interior price qualifies. No inference at a tie is needed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open Rati.Learning Rati.Learning.BinaryReports Rati.Learning.DominantBlocks
open scoped ENNReal Topology

variable {Ω : Type*} {H : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {ω : Ω}
  {μ : Measure ℝ} {r a ε : ℝ} {z : ℕ → DecisionQuery} {Z : ℕ → Bool}

def votesYes (z : ℕ → DecisionQuery) (Z : ℕ → Bool) (i : DecisionQuery) :=
  ∃ k, z k = i ∧ ∃ᶠ j in atTop, vote Z k j = true

def readPrice (P : RationalSignal → Prop) :=
  sInf (insert (1 : ℝ) (signalValue '' {p | P p}))

def readInitial (z : ℕ → DecisionQuery) (Z : ℕ → Bool) :=
  readPrice (fun p => votesYes z Z (p, p, true))

def readUpper (z : ℕ → DecisionQuery) (Z : ℕ → Bool) (r : ℝ) :=
  readPrice (fun p => ∃ q, r < signalValue q ∧ votesYes z Z (q, p, false))

theorem readPrice_eq {P : RationalSignal → Prop} (ha : a ∈ Icc (0 : ℝ) 1)
    (hl : ∀ p, P p → a ≤ signalValue p)
    (hu : ∀ p, a < signalValue p → P p) : readPrice P = a := by
  refine IsGLB.csInf_eq ?_ (insert_nonempty _ _)
  constructor
  · rintro x (rfl | ⟨p, hp, rfl⟩)
    · exact ha.2
    exact hl _ hp
  intro c hc
  by_contra! h
  have h₁ := hc (mem_insert (1 : ℝ) _)
  obtain ⟨p, hp, hq⟩ := initial_query ha ⟨ha.1.trans h.le, h₁⟩ h
  exact hq.not_ge (hc (mem_insert_of_mem _ ⟨p, hu p hp, rfl⟩))

variable (hz : Function.Surjective z)
  (hf : Fits Z (decisionStream (schedule z) H X ω μ) ε) (he : ε < 1 / 2)
include hz hf he

theorem votes_of_deploy (i : DecisionQuery)
    (hh : ∀ᶠ n in atTop, queryTable H X ω μ i n = true) : votesYes z Z i := by
  obtain ⟨k, rfl⟩ := hz i
  exact ⟨k, rfl, (vote_eventually hf he hh).frequently⟩

omit hz in
theorem no_votes_of_reject (i : DecisionQuery)
    (hh : ∀ᶠ n in atTop, queryTable H X ω μ i n = false) : ¬votesYes z Z i := by
  rintro ⟨k, rfl, hk⟩
  obtain ⟨_, ha, hb⟩ := (hk.and_eventually (vote_eventually hf he hh)).exists
  exact (by decide : true ≠ false) (ha.symm.trans hb)

variable [IsFiniteMeasure μ] (hm : μ ProductModel.unitInterval = 1)
include hm

theorem readInitial_eq : readInitial z Z = priorCost μ 1 := by
  refine readPrice_eq (initial_range hm) ?_ ?_
  · intro p hp
    apply le_of_not_gt
    intro hl
    refine no_votes_of_reject hf he _ ?_ hp
    exact Eventually.of_forall fun n => by rw [query_initial]; exact decide_eq_false hl.not_gt
  intro p hp
  apply votes_of_deploy hz hf he
  exact Eventually.of_forall fun n => by rw [query_initial]; exact decide_eq_true hp

variable (hx : IdentifiesCosts H X ω)
include hx

theorem readUpper_eq (hr : r ∈ Ioo (0 : ℝ) 1) :
    readUpper z Z r = costProfile μ r 0 := by
  have hμ := hm.trans_ne one_ne_zero
  have hl :=
    (zeroCost_nonneg μ).trans ((zeroCost_le_profile hμ r).trans (profile_endpoints hμ r))
  have hu := pow_le_pow_left₀ (priorRadius_mem hμ).1 (priorRadius_mem hμ).2 2
  rw [one_pow] at hu
  refine readPrice_eq ⟨hl, (profile_le_radius hμ r).trans hu⟩ ?_ ?_
  · rintro p ⟨q, hq, hp⟩
    by_contra! hh
    have hs : signalValue p < costProfile μ |signalValue q| 1 := by
      rw [abs_of_pos (signalValue_mem q).1]
      exact hh.trans_le (profile_order hμ hq)
    apply no_votes_of_reject hf he _ _ hp
    filter_upwards [eventually_lt_cost hμ hs (hx.row hμ q)] with n hn
    exact decide_eq_false hn.not_gt
  intro p hp
  have hs := (costProfile_right hμ hr.1).eventually (gt_mem_nhds hp)
  obtain ⟨b, hb, hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨q, hq⟩ := rational_query hr.1 (lt_min hr.2 hb) (min_le_left _ _)
  refine ⟨q, hq.1, votes_of_deploy hz hf he _ ?_⟩
  have ht : costProfile μ |signalValue q| 0 < signalValue p := by
    rw [abs_of_pos (signalValue_mem q).1]
    exact hi ⟨hq.1, hq.2.trans_le (min_le_right _ _)⟩
  filter_upwards [eventually_cost_lt hμ ht (hx.row hμ q)] with n hn
  exact decide_eq_true hn

end Rati.SLT.DiscountProbe.ProbePlan
