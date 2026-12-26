/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFactors
import Mathlib.Order.Zorn

/-!
# Reconstructing independent blocks from attainable pairs

A pair is rigid if exchanging entries while preserving both responses
in the family only preserves or swaps the original pair. Coordinates of
disagreement must stay together. Under finite character, every edge of
the minimal-conflict graph is witnessed by such a pair. In particular
one can compute all blocks of a finite table using just its rows.
-/

@[expose] public section

namespace Rati.Physics.ControlFactors

variable {I : Type} {V : I → Type}
  {R : Set ((i : I) → V i)} {x y : (i : I) → V i} {i j : I}

/-- The same two entries in each column, in either order. -/
def Exchange (x y z t : (i : I) → V i) : Prop :=
  ∀ i, (z i = x i ∧ t i = y i) ∨ (z i = y i ∧ t i = x i)

def Rigid (R : Set ((i : I) → V i)) (x y : (i : I) → V i) : Prop :=
  ∀ z ∈ R, ∀ t ∈ R, Exchange x y z t → z = x ∨ z = y

/-- A positive witness for two coordinates that cannot be separated. -/
def RigidLink (R : Set ((i : I) → V i)) (i j : I) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, Rigid R x y ∧ x i ≠ y i ∧ x j ≠ y j

theorem Cut.rigid {B : Set I} (h : Cut R B) (edge : RigidLink R i j) : i ∈ B ↔ j ∈ B := by
  obtain ⟨x, hx, y, hy, pair, ni, nj⟩ := edge
  have swap : Exchange x y (splice B x y) (splice B y x) := by
    intro k
    by_cases hk : k ∈ B <;> simp [hk]
  rcases pair _ (h x hx y hy) _ (h y hy x hx) swap with l | r
  · have inside (k) (ne : x k ≠ y k) : k ∈ B := by
      by_contra out
      exact ne ((congrFun l k).symm.trans (splice_outside out))
    exact iff_of_true (inside _ ni) (inside _ nj)
  · have outside (k) (ne : x k ≠ y k) : k ∉ B :=
      fun inside => ne ((splice_inside inside).symm.trans (congrFun r k))
    exact iff_of_false (outside _ ni) (outside _ nj)

private theorem chain_covers {c : Set (Set I)} (hc : IsChain (· ⊆ ·) c)
    (live : c.Nonempty) (U : Finset I) :
    ∃ B ∈ c, ∀ i ∈ U, i ∈ ⋃₀ c → i ∈ B := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨b, hb⟩ := live
    exact ⟨b, hb, by simp⟩
  | @insert i U _ ih =>
    obtain ⟨b, hb, cover⟩ := ih
    by_cases h : i ∈ ⋃₀ c
    · obtain ⟨a, ha, hi⟩ := h
      rcases hc.total ha hb with sub | sub
      · exact ⟨b, hb, by rw [Finset.forall_mem_insert]; exact ⟨fun _ => sub hi, cover⟩⟩
      · refine ⟨a, ha, ?_⟩
        simp only [Finset.forall_mem_insert]
        exact ⟨fun _ => hi, fun k hk mem => sub (cover k hk mem)⟩
    · exact ⟨b, hb, by rw [Finset.forall_mem_insert]; exact ⟨fun a => (h a).elim, cover⟩⟩

/-- Replace the second response by an attainable one agreeing with it
on U and maximally agreeing with x away from U. No topology on the
response types, cardinal bound or enumeration of coordinates is needed. -/
theorem FiniteCharacter.tighten (fin : FiniteCharacter R) (x : (i : I) → V i)
    (hy : y ∈ R) (U : Set I) :
    ∃ p ∈ R, (∀ k ∈ U, p k = y k) ∧ ∀ z ∈ R, (∀ k ∈ U, z k = p k) →
      (∀ k, z k = x k ∨ z k = p k) → z = p := by
  let sides : Set (Set I) := {B | B ⊆ Uᶜ ∧ splice B x y ∈ R}
  have start : ∅ ∈ sides := by
    have eq : splice ∅ x y = y := funext fun k => splice_outside (Set.notMem_empty k)
    exact ⟨Set.empty_subset _, eq.symm ▸ hy⟩
  have upper (c) (sub : c ⊆ sides) (hc : IsChain (· ⊆ ·) c) (live : c.Nonempty) :
      ∃ B ∈ sides, ∀ D ∈ c, D ⊆ B := by
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun D hD => (sub hD).1, ?_⟩,
      fun _ hD => Set.subset_sUnion_of_mem hD⟩
    by_contra bad
    obtain ⟨T, _, impossible⟩ := fin _ _ (mt fits_univ.mp bad)
    obtain ⟨B, mem, cover⟩ := chain_covers hc live T
    refine impossible ⟨_, (sub mem).2, fun k hk => ?_⟩
    by_cases h : k ∈ ⋃₀ c
    · rw [splice_inside h, splice_inside (cover k hk h)]
    · rw [splice_outside h, splice_outside (fun m : k ∈ B => h ⟨B, mem, m⟩)]
  obtain ⟨B, _, ⟨outside, ok⟩, maxB⟩ := zorn_subset_nonempty sides upper _ start
  let p := splice B x y
  have keep (k) (hk : k ∈ U) : p k = y k :=
    splice_outside (fun mem => outside mem hk)
  refine ⟨p, ok, keep, fun z hz stay between => ?_⟩
  let D : Set I := {k | k ∉ U ∧ z k = x k}
  have bigger : B ⊆ D := by
    intro k hk
    exact ⟨outside hk, (between k).elim id fun e => e.trans (splice_inside hk)⟩
  have eq : splice D x y = z := by
    funext k
    by_cases h : k ∈ D
    · exact (splice_inside h).trans h.2.symm
    rw [splice_outside h]
    by_cases hu : k ∈ U
    · exact ((stay k hu).trans (keep k hu)).symm
    · exact ((between k).resolve_left (fun e => h ⟨hu, e⟩) |>.trans
        (splice_outside (mt (@bigger k) h))).symm
  have same : D = B := Set.Subset.antisymm (maxB (y := D)
    ⟨fun _ h => h.1, eq.symm ▸ hz⟩ bigger) bigger
  exact eq.symm.trans (congrArg (fun S => splice S x y) same)

/-- From two positions in a minimal conflict, take a response realizing
all but one demand and a second response realizing all but the other.
Any exchange that really separates the two positions solves the conflict. -/
theorem Linked.rigid (fin : FiniteCharacter R) (h : Linked R i j) (ne : i ≠ j) :
    RigidLink R i j := by
  classical
  obtain ⟨d, U, conflict, hi, hj⟩ := h
  obtain ⟨a, ha, left⟩ := conflict.2 _ (Finset.erase_ssubset hi)
  obtain ⟨b, hb, right⟩ := conflict.2 _ (Finset.erase_ssubset hj)
  obtain ⟨p, hp, keep, tight⟩ := fin.tighten a hb ↑U
  have l (k) (hk : k ∈ U) (nk : k ≠ i) : a k = d k :=
    left k (Finset.mem_erase.mpr ⟨nk, hk⟩)
  have r (k) (hk : k ∈ U) (nk : k ≠ j) : p k = d k :=
    (keep k hk).trans (right k (Finset.mem_erase.mpr ⟨nk, hk⟩))
  have forced (z) (hz : z ∈ R) (between : ∀ k, z k = a k ∨ z k = p k)
      (at_i : z i = p i) : z = p := by
    apply tight _ hz _ between
    intro k hk
    rcases between k with leftZ | rightZ
    · by_cases ki : k = i
      · exact ki ▸ at_i
      by_cases kj : k = j
      · subst k
        refine (conflict.1 ⟨z, hz, fun k mem => ?_⟩).elim
        by_cases ki : k = i
        · subst k
          exact at_i.trans (r i hi ne)
        by_cases kj : k = j
        · subst k
          exact leftZ.trans (l j hj ne.symm)
        exact (between k).elim (fun e => e.trans (l k mem ki))
          (fun e => e.trans (r k mem kj))
      · exact leftZ.trans ((l k hk ki).trans (r k hk kj).symm)
    · exact rightZ
  refine ⟨a, ha, p, hp, ?_, ?_, ?_⟩
  · intro z hz t ht ex
    rcases ex i with one | two
    · have eq := forced t ht (fun k => (ex k).elim
        (fun u => .inr u.2) (fun u => .inl u.2)) one.2
      left
      funext k
      rcases ex k with h | h
      · exact h.1
      · exact h.1.trans ((congrFun eq k).symm.trans h.2)
    · exact .inr (forced z hz (fun k => (ex k).elim
        (fun u => .inl u.1) (fun u => .inr u.1)) two.1)
  · intro same
    refine conflict.1 ⟨a, ha, fun k hk => ?_⟩
    by_cases ki : k = i
    · subst k
      exact same.trans (r i hi ne)
    exact l k hk ki
  · intro same
    refine conflict.1 ⟨p, hp, fun k hk => ?_⟩
    by_cases kj : k = j
    · subst k
      exact same.symm.trans (l j hj ne.symm)
    exact r k hk kj

theorem cut_iff_rigid (fin : FiniteCharacter R) (B : Set I) :
    Cut R B ↔ ∀ i j, RigidLink R i j → (i ∈ B ↔ j ∈ B) := by
  refine ⟨fun h _ _ => h.rigid, fun h => (cut_iff_linked fin _).mpr ?_⟩
  intro i j edge
  by_cases eq : i = j
  · rw [eq]
  · exact h i j (edge.rigid fin eq)

/-- Compute exactly the conflict blocks using only pairs of rows and
alternative pairs with the same unordered entries in every column. -/
theorem block_iff_rigid (fin : FiniteCharacter R) :
    j ∈ block R i ↔ Relation.EqvGen (RigidLink R) i j := by
  constructor
  · intro path
    change Relation.EqvGen (Linked R) i j at path
    induction path with
    | rel i j link =>
      by_cases eq : i = j
      · subst j
        exact .refl _
      · exact .rel _ _ (link.rigid fin eq)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ l r => exact .trans _ _ _ l r
  · intro path
    apply (block_iff fin).mpr
    intro B h
    induction path with
    | rel _ _ edge => exact h.rigid edge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ l r => exact l.trans r

end Rati.Physics.ControlFactors
