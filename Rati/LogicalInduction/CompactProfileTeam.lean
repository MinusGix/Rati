/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileSingle

/-!
# Counting the traders needed to express a safety condition

A team of size n imposes n implications between Fσ conditions.
Its complement costs at most one additional trader. Intersect the
conclusions with their premises and count the true conditions on
each side. A strict excess of true premises is equivalent to n+1
implications between thresholds.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}
variable {I : Type*} {B C : I → Set Bits}

theorem fsigma_any [Finite I] (h : ∀ i, FSigma (B i)) : FSigma {u | ∃ i, u ∈ B i} := by
  classical
  have step (s : Finset I) : FSigma {u | ∃ i ∈ s, u ∈ B i} := by
    induction s using Finset.induction_on with
    | empty =>
      apply Closed.fsigma
      exact fun _ _ => ⟨0, fun _ _ => by simp⟩
    | @insert a t _ ih =>
      have eq : {u | ∃ i ∈ insert a t, u ∈ B i} = B a ∪ {u | ∃ i ∈ t, u ∈ B i} := by
        ext
        simp
      rw [eq]
      exact (h a).union ih
  let := Fintype.ofFinite I
  simpa using step univ

theorem fsigma_all (h : ∀ i, FSigma (B i)) (s : Finset I) :
    FSigma {u | ∀ i ∈ s, u ∈ B i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply Closed.fsigma
    exact fun _ no => (no (by simp)).elim
  | @insert a t _ ih =>
    have eq : {u | ∀ i ∈ insert a t, u ∈ B i} = B a ∩ {u | ∀ i ∈ t, u ∈ B i} := by
      ext
      simp
    rw [eq]
    exact (h a).inter ih

open Classical in
noncomputable def hits [Fintype I] (B : I → Set Bits) (u : Bits) :=
  univ.filter (fun i => u ∈ B i)

theorem hit [Fintype I] {x : I} : x ∈ hits B u ↔ u ∈ B x := by
  classical
  simp [hits]

def AtLeast [Fintype I] (B : I → Set Bits) (k : ℕ) := {u | k ≤ #(hits B u)}

theorem threshold [Fintype I] (h : ∀ i, FSigma (B i)) (k : ℕ) : FSigma (AtLeast B k) := by
  classical
  let D (s : {s : Finset I // k ≤ #s}) := {u | ∀ i ∈ s.val, u ∈ B i}
  have eq : AtLeast B k = {u | ∃ s, u ∈ D s} := by
    ext u
    constructor
    · exact fun le => ⟨⟨hits B u, le⟩, fun _ yes => hit.mp yes⟩
    rintro ⟨s, ok⟩
    exact s.property.trans (card_le_card (show s.val ⊆ hits B u from fun i hi => hit.mpr (ok i hi)))
  rw [eq]
  exact fsigma_any fun _ => fsigma_all h _

def Team (n : ℕ) (S : Set Bits) :=
  ∃ B C : Fin n → Set Bits, (∀ i, FSigma (B i)) ∧ (∀ i, FSigma (C i)) ∧
    ∀ u, u ∈ S ↔ ∀ i, u ∈ B i ∨ u ∉ C i

theorem Team.realize (h : Team n S) :
    ∃ U : Fin n → Strategy, (∀ i, IsCausal (U i)) ∧ LocalOrders U ∧ Joint U S := by
  obtain ⟨B, C, b, c, law⟩ := h
  have one (i) : Single (B i ∪ (C i)ᶜ) := ⟨_, _, b i, c i, fun _ => Iff.rfl⟩
  choose U causal read ok using fun i => (one i).trader
  refine ⟨U, causal, read, fun P => ?_⟩
  rw [law, protects_iff]
  exact forall_congr' fun i => ok i P

theorem team_chart {U : Fin n → Strategy} (read : LocalOrders U) :
    Team n {u | Protects bits bitPayoff U (quote u)} := by
  have shape := single (sheet_reads read)
  unfold Single at shape
  choose B C b c law using shape
  refine ⟨B, C, b, c, fun u => ?_⟩
  rw [Set.mem_ofPred_eq, protects_iff]
  exact forall_congr' fun i => law i u

theorem team_iff :
    Team n S ↔ ∃ U : Fin n → Strategy, (∀ i, IsCausal (U i)) ∧ LocalOrders U ∧ Joint U S := by
  refine ⟨Team.realize, ?_⟩
  rintro ⟨U, _, read, ok⟩
  have eq : S = {u | Protects bits bitPayoff U (quote u)} := by
    ext u
    have law := ok (quote u)
    rw [tape_quote] at law
    exact law.symm
  rw [eq]
  exact team_chart read

theorem Team.compl (h : Team n S) : Team (n+1) Sᶜ := by
  obtain ⟨B, C, b, c, law⟩ := h
  let D (i) := B i ∩ C i
  refine ⟨fun k => AtLeast C (k.val+1), fun k => AtLeast D k.val, fun _ => threshold c _,
    fun _ => threshold (fun i => (b i).inter (c i)) _, fun u => ?_⟩
  have sub : hits D u ⊆ hits C u := fun _ hi => hit.mpr (hit.mp hi).2
  have iff : u ∈ S ↔ #(hits C u) ≤ #(hits D u) := by
    rw [law]
    constructor
    · intro yes
      refine card_le_card fun i hi => ?_
      have inC := hit.mp hi
      exact hit.mpr ⟨(yes i).resolve_right (not_not.mpr inC), inC⟩
    intro le i
    have eq := eq_of_subset_of_card_le sub le
    refine or_iff_not_imp_right.mpr fun inC => ?_
    exact (hit.mp (show i ∈ hits D u by rw [eq]; exact hit.mpr (not_not.mp inC))).1
  rw [Set.mem_compl_iff, iff, not_le]
  change _ ↔ ∀ k : Fin (n+1), k.val + 1 ≤ #(hits C u) ∨ ¬ k.val ≤ #(hits D u)
  refine ⟨fun lt k => or_iff_not_imp_right.mpr fun le =>
    Nat.succ_le_of_lt (lt_of_le_of_lt (not_not.mp le) lt), fun all => ?_⟩
  have le : #(hits D u) ≤ n := by simpa using card_le_univ (hits D u)
  exact (all ⟨_, Nat.lt_succ_of_le le⟩).resolve_right (not_not.mpr le_rfl)

end Rati.LogicalInduction.Compact.Profile
