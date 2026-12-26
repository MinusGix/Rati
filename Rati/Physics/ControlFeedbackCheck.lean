/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFeedbackSensor
public import Rati.Physics.ControlRigidCheck
public import Rati.Physics.ControlPrepareSearch

/-!
# Computing exactly which sensors improve blind control

Search the reachable sets once. The remaining tests use the table of
minimum images, its independent membership blocks, and reachability in
a pair graph. Neither feedback plans nor controller memory are enumerated.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors

variable {X O A : Type} [Fintype X] [DecidableEq X] (E : EditAction X A) (alphabet : List A)

/-- Run two copies with independently chosen commands at each tick. -/
def preceding (s : Finset (X × X)) :=
  s ∪ Finset.univ.filter fun p => ∃ a ∈ alphabet, ∃ b ∈ alphabet, (E.move p.1 a, E.move p.2 b) ∈ s

def reachPairs := Saturate.closure (E.preceding alphabet)

/-- All pairs of states which can occur in the same strongest guarantee. -/
def jointPairs (imgs : Finset (Finset X)) := imgs.biUnion fun U => U ×ˢ U

/-- Compute the blocks on membership in the given sets. The input table
has one column per state and one row per set. -/
def patternPairs (imgs : Finset (Finset X)) :=
  Table.components (fun a b : imgs => fun i => decide (i ∈ a.val ↔ i ∈ b.val))

def rankEdges :=
  jointPairs (E.strongest alphabet) ∩ E.reachPairs alphabet (Finset.univ.image fun x => (x, x))

def goalEdges :=
  let imgs := E.strongest alphabet
  jointPairs imgs ∩ E.reachPairs alphabet (patternPairs imgs)

def checkRank [DecidableEq O] (sense : X → O) :=
  decide (∀ p : E.rankEdges alphabet, sense p.val.1 = sense p.val.2)

def checkGoals [DecidableEq O] (sense : X → O) :=
  decide (∀ p : E.goalEdges alphabet, sense p.val.1 = sense p.val.2)

variable (all : ∀ a, a ∈ alphabet)
include all

theorem mem_reachPairs (s : Finset (X × X)) (x y : X) :
    (x, y) ∈ E.reachPairs alphabet s ↔
      ∃ u v : List A, u.length = v.length ∧ (E.execute u x, E.execute v y) ∈ s := by
  have extends_s (t) : t ⊆ E.preceding alphabet t := fun _ h => Finset.mem_union_left _ h
  constructor
  · apply Saturate.invariant (E.preceding alphabet) s
      (fun z => ∃ u v : List A, u.length = v.length ∧ (E.execute u z.1, E.execute v z.2) ∈ s)
      (fun _ h => ⟨[], [], rfl, h⟩) _ (x, y)
    intro t ok z mem
    rcases Finset.mem_union.mp mem with old | new
    · exact ok z old
    obtain ⟨_, a, _, b, _, h⟩ := Finset.mem_filter.mp new
    obtain ⟨u, v, len, hit⟩ := ok _ h
    exact ⟨a :: u, b :: v, by simp [len], hit⟩
  · rintro ⟨u, v, len, hit⟩
    induction u generalizing v x y with
    | nil =>
      have empty : v = [] := List.length_eq_zero_iff.mp len.symm
      subst v
      exact Saturate.starts _ extends_s s hit
    | cons a u ih =>
      cases v with
      | nil => simp at len
      | cons b v =>
        rw [reachPairs, ← Saturate.saturated _ extends_s s]
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, a, all a, b, all b, ?_⟩)
        exact ih _ _ v (Nat.succ.inj len) hit

theorem mem_jointPairs (x y : X) :
    (x, y) ∈ jointPairs (E.strongest alphabet) ↔ E.together x y := by
  simp only [jointPairs, Finset.mem_biUnion, E.mem_strongest alphabet all, Finset.mem_product]
  constructor
  · rintro ⟨U, best, hx, hy⟩
    exact ⟨_, best, hx, hy⟩
  · rintro ⟨D, best, hx, hy⟩
    exact ⟨D.toFinite.toFinset, by simpa using And.intro best (And.intro hx hy)⟩

theorem mem_patternPairs (x y : X) :
    (x, y) ∈ patternPairs (E.strongest alphabet) ↔ y ∈ block E.patterns x := by
  let imgs := E.strongest alphabet
  let out : ↥imgs → X → Prop := fun z i => i ∈ z.val
  have eq : Set.range out = E.patterns := by
    ext d
    constructor
    · rintro ⟨u, rfl⟩
      exact (E.mem_strongest alphabet all u.val).mp u.property
    · intro h
      let D := Set.ofPred d
      have hit : D.toFinite.toFinset ∈ imgs :=
        (E.mem_strongest alphabet all _).mpr (by simpa only [Set.Finite.coe_toFinset] using
          (show E.MinimalImage D from h))
      exact ⟨⟨_, hit⟩, funext fun i => propext (Set.Finite.mem_toFinset ..)⟩
  rw [← eq]
  apply Table.mem_components _ out _ x y
  intro a b i
  simp only [decide_eq_true_eq, out]
  exact ⟨propext, Eq.to_iff⟩

theorem mem_rankEdges (x y : X) :
    (x, y) ∈ E.rankEdges alphabet ↔ E.together x y ∧ E.Meet x y := by
  simp only [rankEdges, Finset.mem_inter, E.mem_jointPairs alphabet all,
    E.mem_reachPairs alphabet all, Meet]
  simp

theorem mem_goalEdges (x y : X) :
    (x, y) ∈ E.goalEdges alphabet ↔ E.together x y ∧ E.CanLink x y := by
  simp only [goalEdges, Finset.mem_inter, E.mem_jointPairs alphabet all,
    E.mem_reachPairs alphabet all, E.mem_patternPairs alphabet all, CanLink]

theorem checkRank_iff [DecidableEq O] (sense : X → O) :
    E.checkRank alphabet sense = true ↔ E.SameRank sense := by
  simp only [checkRank, decide_eq_true_eq, Subtype.forall, Prod.forall,
    E.mem_rankEdges alphabet all, and_imp, sameRank_iff]

theorem checkGoals_iff [DecidableEq O] (sense : X → O) :
    E.checkGoals alphabet sense = true ↔ E.SameGoals sense := by
  simp only [checkGoals, decide_eq_true_eq, Subtype.forall, Prod.forall,
    E.mem_goalEdges alphabet all, and_imp, sameGoals_iff_blocks]

theorem rankSensor_eq_iff (x y : X) :
    E.rankSensor x = E.rankSensor y ↔ y ∈ Saturate.component (E.rankEdges alphabet) x := by
  rw [Saturate.mem_component _ _ (E.mem_rankEdges alphabet all)]
  exact ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

theorem goalSensor_eq_iff (x y : X) :
    E.goalSensor x = E.goalSensor y ↔ y ∈ Saturate.component (E.goalEdges alphabet) x := by
  rw [Saturate.mem_component _ _ (E.mem_goalEdges alphabet all)]
  exact ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

end Rati.Physics.EditAction
