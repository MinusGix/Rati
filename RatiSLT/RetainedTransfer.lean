/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RetainedTests
import RatiSLT.ArchiveActions
import Rati.Learning.BinaryTransfer

/-!
# When an arbitrary history of local replies can support an action

A survey can change at each horizon. The comparison is uniform in
the policies and the horizons, even along a sequence of different
experiments chosen for one prior and one menu.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {k j : ℕ} {μ ν : Population}

variable {b : ∀ i, Channel (Row (S.m i)) Bool ℝ}

variable {B : Type*} [Fintype B] [Nonempty B] {ℓ : Population → B → ℝ}
    {ρ : Measure Population} [IsProbabilityMeasure ρ]

theorem history_transfers {u : ℕ → ℕ}
    {P : ∀ i, Population → ProbDist (History (Outputs S.N Y) (u i)) ℝ}
    (hs : Vanishing S) (h : ∀ i, Causal L S.individual (u i) (P i)) :
    Transfers (A := fun i => History (Outputs S.N Y) (u i)) P
      (orderFeatures (RetainedOrder S L)) := by
  intro μ ν he
  exact Causal.uniformAC h (fun _ _ => record_positive _ _ _)
    (fun _ _ => record_positive _ _ _) (fun _ => record_affinity_positive _ _ _ _)
    (summable_link_deficit hs fun j hj hp => he ⟨j, hj, hp⟩)

theorem retained_transfers (hs : Vanishing S) :
    Transfers (retained L S.individual b) (orderFeatures (RetainedOrder S L)) :=
  history_transfers (u := id) hs (causal_retained b)

theorem CoversOrders.actions (h : CoversOrders S L b) (hs : Vanishing S) :
    ActionArchive (retainedFamily S L b) (RetainedOrder S L) :=
  ⟨(h.archive hs).read, retained_transfers hs⟩

/-- Conditional expected loss vanishes at every population. -/
def HistoryActs (S : Schedule) (L : Links S Y) (ℓ : Population → B → ℝ) :=
  ∃ (P : Sequence Population (History (Outputs S.N Y))) (R : Rule (History (Outputs S.N Y)) B),
    (∀ n, Causal L S.individual n (P n)) ∧ Acts P ℓ R

omit [Fintype B] in
/-- Each feedback experiment may work only pointwise. The preassigned
survey attains vanishing error uniformly. No unique optimizer is needed. -/
theorem CoversOrders.action_feedback_iff [Finite B] (h : CoversOrders S L b) (hs : Vanishing S)
    (hl : ∀ a, Continuous (fun μ => ℓ μ a)) (hn : ∀ μ a, 0 ≤ ℓ μ a) :
    HistoryActs S L ℓ ↔ ∃ R, ActsUniformly (retained L S.individual b) ℓ R := by
  constructor
  · rintro ⟨P, R, hp, hr⟩
    apply ((h.actions hs).uniform_iff hl hn).mpr
    exact (history_transfers (u := id) hs hp).common_of_acts hn hr
  rintro ⟨R, hr⟩
  exact ⟨_, R, causal_retained b, hr.acts hn⟩

theorem history_action_floor (hs : Vanishing S) (hl : BoundedLoss ℓ)
    (hn : ¬ AECommonAction ρ (orderFeatures (RetainedOrder S L)) ℓ) :
    ∃ c > 0, ∀ (n : ℕ) (P : LawFamily Population (History (Outputs S.N Y) n)),
      Causal L S.individual n P.law → c ≤ P.optimalRisk ρ ℓ := by
  by_contra! h
  choose n P hP hε using fun i : ℕ => h (1 / ((i : ℝ) + 1)) (by positivity)
  apply hn
  apply common_action_of_small_risk (P := P) hl (history_transfers (u := n) hs hP)
  intro ε he
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt he
  exact ⟨i, (hε i).trans hi⟩

/-- A single list of length the menu size witnesses failure against
every feedback policy at every horizon. -/
theorem history_action_witness (hs : Vanishing S) (hl : BoundedLoss ℓ)
    (hn : ¬ CommonActionOn (orderFeatures (RetainedOrder S L)) ℓ univ) :
    ∃ y : B → Population, ∃ c > 0, ∀ (n : ℕ)
      (P : LawFamily Population (History (Outputs S.N Y) n)),
      Causal L S.individual n P.law → c ≤ P.optimalRisk (listPrior y : Measure Population) ℓ := by
  obtain ⟨y, hy⟩ := not_forall.mp (mt common_action_lists.mp hn)
  exact ⟨y, history_action_floor hs hl hy⟩

end Rati.SLT.DiscountProbe.FreshPanel
