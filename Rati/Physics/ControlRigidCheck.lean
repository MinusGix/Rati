/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlRigid
public import Rati.Physics.ControlSaturate
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-!
# Computing the independent blocks of a response table

Only comparisons within a column are needed. This works for duplicate
rows and for response types with no global decidable equality.
-/

@[expose] public section

namespace Rati.Physics

namespace Saturate

variable {I : Type} [DecidableEq I] (edges : Finset (I × I))

def adjacent (s : Finset I) :=
  s ∪ ((edges.filter fun e => e.1 ∈ s).image Prod.snd) ∪
    ((edges.filter fun e => e.2 ∈ s).image Prod.fst)

private theorem start (s : Finset I) : s ⊆ adjacent edges s :=
  fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)

variable [Fintype I]

def component (i : I) := closure (adjacent edges) {i}

theorem mem_component (R : I → I → Prop) (ok : ∀ i j, (i, j) ∈ edges ↔ R i j) (i j : I) :
    j ∈ component edges i ↔ Relation.EqvGen R i j := by
  constructor
  · refine invariant (adjacent edges) {i} (Relation.EqvGen R i) ?_ ?_ j
    · exact fun x mem => (Finset.mem_singleton.mp mem).symm ▸ Relation.EqvGen.refl i
    intro s h k mem
    rcases Finset.mem_union.mp mem with left | right
    · rcases Finset.mem_union.mp left with old | right
      · exact h k old
      obtain ⟨⟨u,v⟩, hit, rfl⟩ := Finset.mem_image.mp right
      obtain ⟨e, inS⟩ := Finset.mem_filter.mp hit
      exact .trans _ _ _ (h u inS) (.rel _ _ ((ok u v).mp e))
    · obtain ⟨⟨u,v⟩, hit, rfl⟩ := Finset.mem_image.mp right
      obtain ⟨e, inS⟩ := Finset.mem_filter.mp hit
      exact .trans _ _ _ (h v inS) (.symm _ _ (.rel _ _ ((ok u v).mp e)))
  · let s := component edges i
    have step : adjacent edges s = s := saturated _ (start edges) {i}
    have seed : i ∈ s := starts _ (start edges) {i} (Finset.mem_singleton_self i)
    intro path
    suffices i ∈ s ↔ j ∈ s from this.mp seed
    generalize i = x at path ⊢
    induction path with
    | rel x y h =>
      have link := (ok x y).mpr h
      constructor
      · intro hx
        rw [← step]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨link, hx⟩, rfl⟩))
      · intro hy
        rw [← step]
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr ⟨link, hy⟩, rfl⟩)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ l r => exact l.trans r

def connectedPairs : Finset (I × I) :=
  Finset.univ.biUnion fun i => (component edges i).image fun j => (i, j)

theorem mem_connectedPairs (R : I → I → Prop) (ok : ∀ i j, (i, j) ∈ edges ↔ R i j) (i j : I) :
    (i, j) ∈ connectedPairs edges ↔ Relation.EqvGen R i j := by
  simp [connectedPairs, mem_component edges R ok]

end Saturate

namespace ControlFactors.Table

variable {I K : Type} [Fintype K] [Fintype I] (same : K → K → I → Bool)

def rigid (a b : K) : Bool :=
  -- Only look for the opposite row if c is strictly between a and b.
  decide (∀ c : K, (∀ i, same c a i) ∨ (∀ i, same c b i) ∨
    ¬ (∀ i, same c a i ∨ same c b i) ∨
    ∀ d : K, ¬ ∀ i, (same c a i ∧ same d b i) ∨ (same c b i ∧ same d a i))

variable [DecidableEq I]

def edges : Finset (I × I) :=
  let pairs := (Finset.univ : Finset (K × K)).filter fun p => rigid same p.1 p.2
  pairs.biUnion fun p =>
    let diff := Finset.univ.filter fun i => ¬ same p.1 p.2 i
    diff ×ˢ diff

def components := Saturate.connectedPairs (edges same)

variable {V : I → Type} (out : K → (i : I) → V i)
  (correct : ∀ a b i, same a b i = true ↔ out a i = out b i)
include correct

omit [DecidableEq I] in
theorem rigid_iff (a b : K) :
    rigid same a b = true ↔ Rigid (Set.range out) (out a) (out b) := by
  simp only [rigid, decide_eq_true_eq, correct, Rigid, Set.forall_mem_range, Exchange, funext_iff]
  constructor
  · intro h c d ex
    rcases h c with l | r | outside | missing
    · exact .inl l
    · exact .inr r
    · exact (outside (fun i => (ex i).elim (fun e => .inl e.1) (fun e => .inr e.1))).elim
    · exact (missing d ex).elim
  · intro h c
    by_cases eq : (∀ i, out c i = out a i) ∨ ∀ i, out c i = out b i
    · exact eq.elim Or.inl (fun r => .inr (.inl r))
    · exact .inr (.inr (.inr (fun d ex => eq (h c d ex))))

theorem mem_edges (i j : I) :
    (i, j) ∈ edges same ↔ RigidLink (Set.range out) i j := by
  simp only [edges, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
    Finset.mem_product, rigid_iff same out correct, correct, RigidLink]
  constructor
  · rintro ⟨a,b,h,p,q⟩
    exact ⟨_, ⟨a,rfl⟩, _, ⟨b,rfl⟩, h, p, q⟩
  · rintro ⟨_, ⟨a,rfl⟩, _, ⟨b,rfl⟩, h, p, q⟩
    exact ⟨a,b,h,p,q⟩

theorem mem_components (i j : I) :
    (i, j) ∈ components same ↔ j ∈ block (Set.range out) i :=
  (Saturate.mem_connectedPairs _ _ (mem_edges same out correct) i j).trans
    (block_iff_rigid (finiteCharacter_of_finite _)).symm

section Distinct
omit correct

variable [∀ i, DecidableEq (V i)] (rows : Finset ((i : I) → V i))

/-- For a table of distinct responses we can recognize products by counting.
In a product, the only edges are loops on the nonconstant columns. -/
def distinctEdges : Finset (I × I) :=
  let sizes := fun i => (rows.image fun f => f i).card
  if (∏ i, sizes i) = rows.card then
    (Finset.univ.filter fun i => 1 < sizes i).diag
  else
    edges (fun a b : rows => fun z => decide (a.val z = b.val z))

omit [DecidableEq I] in
private theorem product_cut
    (full : (∏ i, (rows.image fun f => f i).card) = rows.card) (B : Set I) :
    Cut (V := V) ↑rows B := by
  classical
  let t := fun i => rows.image fun f => f i
  have eq : rows = Fintype.piFinset t :=
    Finset.eq_of_subset_of_card_le
      (fun f hf => Fintype.mem_piFinset.mpr fun _ => Finset.mem_image.mpr ⟨f, hf, rfl⟩)
      (by rw [Fintype.card_piFinset]; exact full.le)
  rw [eq]
  simp only [Cut, Finset.mem_coe, Fintype.mem_piFinset]
  intro a ha b hb i
  by_cases hi : i ∈ B
  · rw [splice_inside hi]
    exact ha i
  · rw [splice_outside hi]
    exact hb i

omit [Fintype I] [DecidableEq I] in
private theorem loop_iff (i : I) (cut : Cut (V := V) ↑rows {i}) :
    RigidLink (V := V) ↑rows i i ↔ 1 < (rows.image fun f => f i).card := by
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨a, ha, b, hb, _, ne, _⟩
    exact ⟨_, Finset.mem_image.mpr ⟨a, ha, rfl⟩, _, Finset.mem_image.mpr ⟨b, hb, rfl⟩, ne⟩
  · rintro ⟨_, ma, _, mb, ne⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ma
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp mb
    have diff : splice {i} a b i ≠ b i := by simpa
    refine ⟨_, cut a ha b hb, b, hb, ?_, diff, diff⟩
    intro c _ d _ pair
    have outside (j) (hj : j ≠ i) : c j = b j :=
      (pair j).elim (fun h => h.1.trans (splice_outside hj)) (fun h => h.1)
    rcases pair i with same | swap
    · left
      funext j
      by_cases hj : j = i
      · subst j
        exact same.1
      · exact (outside j hj).trans (splice_outside hj).symm
    · right
      funext j
      by_cases hj : j = i
      · subst j
        exact swap.1
      · exact outside j hj

theorem mem_distinctEdges (i j : I) :
    (i, j) ∈ distinctEdges rows ↔ RigidLink (V := V) ↑rows i j := by
  unfold distinctEdges
  dsimp only
  split
  · rename_i full
    have cut := product_cut rows full {i}
    simp only [Finset.mem_diag, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨varies, rfl⟩
      exact (loop_iff rows i cut).mpr varies
    · intro edge
      have eq := (cut.rigid edge).mp (Set.mem_singleton i)
      subst j
      exact ⟨(loop_iff rows i cut).mp edge, rfl⟩
  · have eq : (rows : Set ((i : I) → V i)) = Set.range (fun r : rows => r.val) := by
      ext f
      exact ⟨fun h => ⟨⟨f, h⟩, rfl⟩, fun ⟨r, e⟩ => e ▸ r.property⟩
    rw [eq]
    exact mem_edges _ (fun r : rows => r.val) (fun _ _ _ => decide_eq_true_iff) i j

end Distinct

end ControlFactors.Table
end Rati.Physics
