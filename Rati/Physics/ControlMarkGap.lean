/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkStorage

/-!
# One bit with access to the state, arbitrarily many labels without it

The context (a,b) says that writing b has the same effect as writing a.
All other letters are recorded faithfully. No physical state belongs to
more than two minimum images. Nevertheless every two such images overlap.
Every state occurs and every resettable autonomous readout is constant.
-/

@[expose] public section

namespace Rati.Physics.EditAction.PairWriter

variable {I U : Type} [DecidableEq I]

def fuse (r : I × I) (i : I) := if i = r.2 then r.1 else i

theorem fuse_twice (r : I × I) (i : I) : fuse r (fuse r i) = fuse r i := by
  by_cases eq : i = r.2
  · by_cases same : r.1 = r.2 <;> simp [fuse, eq, same]
  · simp [fuse, eq]

abbrev State (I : Type) [DecidableEq I] :=
  {p : (I × I) × I // fuse p.1 p.2 = p.2}

def record (r : I × I) (i : I) : State I := ⟨(r, fuse r i), fuse_twice r i⟩

def edits (I : Type) [DecidableEq I] : EditAction (State I) I :=
  ⟨fun x i => record x.val.1 i⟩

def sheet (i : I) : Set (State I) := Set.range fun r => record r i

theorem recorded (x : State I) : record x.val.1 x.val.2 = x :=
  Subtype.ext (Prod.ext rfl x.property)

theorem outside (x y : State I) :
    (edits I).env x = (edits I).env y ↔ x.val.1 = y.val.1 := by
  constructor
  · obtain ⟨g, eq, _⟩ := ((edits I).invariant_iff (fun z => z.val.1)).mp (fun _ _ => rfl)
    exact fun h => (congrFun eq x).symm.trans ((congrArg g h).trans (congrFun eq y))
  · intro eq
    have step : (edits I).move x y.val.2 = y := by
      change record x.val.1 _ = y
      rw [eq, recorded]
    exact ((edits I).fixed x y.val.2).symm.trans (congrArg _ step)

theorem determines {i j : I} (sub : sheet i ⊆ sheet j) : i = j := by
  have mem : record (i, i) i ∈ sheet i := ⟨_, rfl⟩
  obtain ⟨r, eq⟩ := sub mem
  obtain rfl : r = (i, i) := congrArg (fun z => z.val.1) eq
  have hit : fuse (i, i) j = fuse (i, i) i := congrArg (fun z => z.val.2) eq
  by_cases same : j = i
  · exact same.symm
  · simpa [fuse, same] using hit.symm

theorem meet (i j : I) : (sheet i ∩ sheet j).Nonempty := by
  refine ⟨record (i, j) i, ⟨_, rfl⟩, (i, j), Subtype.ext (Prod.ext rfl ?_)⟩
  change fuse (i, j) j = fuse (i, j) i
  simp [fuse]

theorem can_sheet (i : I) : (edits I).Can (sheet i) :=
  ⟨[i], fun x => ⟨x.val.1, rfl⟩⟩

variable [Nonempty I]

theorem can_iff (D : Set (State I)) :
    (edits I).Can D ↔ ∃ i, sheet i ⊆ D := by
  constructor
  · rintro ⟨w, ok⟩
    cases w using List.reverseRecOn with
    | nil =>
      obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨i, fun x _ => ok x⟩
    | append_singleton w i =>
      refine ⟨i, ?_⟩
      rintro _ ⟨r, rfl⟩
      have got := ok (record r i)
      rw [execute_append] at got
      change record ((edits I).execute w (record r i)).val.1 i ∈ D at got
      rw [(outside _ _).mp ((edits I).env_execute _ _)] at got
      exact got
  · rintro ⟨i, h⟩
    exact ⟨[i], fun x => h ⟨x.val.1, rfl⟩⟩

theorem minimal (i : I) : (edits I).MinimalImage (sheet i) := by
  refine ⟨can_sheet i, fun D sub hit => ?_⟩
  obtain ⟨j, h⟩ := (can_iff D).mp hit
  rwa [← determines (h.trans sub)]

noncomputable def marks : I ≃ (edits I).Mark := by
  apply Equiv.ofBijective (fun i => ⟨sheet i, minimal i⟩)
  refine ⟨fun _ _ eq => determines (congrArg Subtype.val eq).le, ?_⟩
  rintro ⟨D, best⟩
  obtain ⟨i, sub⟩ := (can_iff D).mp best.1
  exact ⟨i, Subtype.ext (Set.Subset.antisymm sub (best.2 _ sub (can_sheet i)))⟩

theorem covered : (edits I).Covered := fun x =>
  ⟨_, minimal x.val.2, x.val.1, recorded x⟩

theorem trivial_code (x y : State I) : (edits I).code x = (edits I).code y := by
  obtain ⟨_, a, b⟩ := meet x.val.2 y.val.2
  exact ((edits I).code_same (minimal x.val.2) ⟨_, recorded x⟩ a).trans
    ((edits I).code_same (minimal y.val.2) b ⟨_, recorded y⟩)

/-- Despite one attainable sheet for every distinct letter, no
nonconstant autonomous readout can be set from an unknown start. -/
theorem constant {read : State I → U} (reset : (edits I).Resettable read) (x y) :
    read x = read y := by
  obtain ⟨f, rfl, _⟩ := reset.factors
  exact congrArg f (trivial_code x y)

omit [Nonempty I] in
private theorem decode (x : State I) (i : I) (h : x ∈ sheet i) :
    (if i = x.val.1.2 then x.val.1.2 else x.val.2) = i := by
  obtain ⟨r, rfl⟩ := h
  change (if i = r.2 then r.2 else fuse r i) = i
  by_cases eq : i = r.2 <;> simp [eq, fuse]

variable [Finite I]

instance : Nonempty (State I) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨record (i, i) i⟩

theorem one_bit : (edits I).WithStorage Bool := by
  apply ((edits I).withStorage_iff _).mpr
  intro x
  let name (d : (edits I).MarksAt x) := marks.symm d.val
  let flag (d) := decide (name d = x.val.1.2)
  have back (d) : (if flag d then x.val.1.2 else x.val.2) = name d := by
    have mem : x ∈ (marks (name d)).val := by
      simp only [name, Equiv.apply_symm_apply]
      exact d.property
    simp only [flag, decide_eq_true_eq]
    exact decode x _ mem
  refine ⟨⟨flag, fun d b eq => ?_⟩⟩
  apply Subtype.ext
  apply marks.symm.injective
  change name d = name b
  rw [← back d, eq, back b]

theorem blind_iff (U : Type) : (edits I).BlindStorage U ↔ Nonempty (I ↪ U) := by
  have inter (d b : (edits I).Mark) : (d.val ∩ b.val).Nonempty := by
    obtain ⟨i, rfl⟩ := marks.surjective d
    obtain ⟨j, rfl⟩ := marks.surjective b
    exact meet i j
  rw [(edits I).blind_iff_of_intersecting inter]
  exact ⟨fun ⟨e⟩ => ⟨marks.toEmbedding.trans e⟩, fun ⟨e⟩ => ⟨marks.symm.toEmbedding.trans e⟩⟩

theorem needs_bit [Nontrivial I] : ¬ (edits I).WithStorage Unit := by
  intro ok
  obtain ⟨i, j, ne⟩ := exists_pair_ne I
  obtain ⟨x, a, b⟩ := meet i j
  obtain ⟨e⟩ := ((edits I).withStorage_iff Unit).mp ok x
  have same : (⟨marks i, a⟩ : (edits I).MarksAt x) = ⟨marks j, b⟩ :=
    e.injective (Subsingleton.elim _ _)
  exact ne (marks.injective (congrArg Subtype.val same))

end Rati.Physics.EditAction.PairWriter
