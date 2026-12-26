/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkStorage

/-!
# Which blind memories are sufficient?

A recorder consists of a table updating the tag from its current value
and the edit, and a nonempty set of admissible pairs (mark, tag). The
set is invariant and each pair can be forced from all the others.
Distinct marks carrying the same tag must be disjoint. We prove that
these conditions suffice to realize an implementation, and that a
recorder can be recovered from *any* suitable implementation.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A U : Type} (E : EditAction X A) [Finite X]

def tracker (update : U → A → U) : EditAction (E.Mark × U) A :=
  ⟨fun z a => (E.nextMark z.1 a, update z.2 a)⟩

/-- Conditions on a bounded table and a subset of its product with
the canonical marks. A mark may occur with several different tags. -/
structure Recorder (update : U → A → U) (S : Set (E.Mark × U)) : Prop where
  exists_pair : S.Nonempty
  closed : ∀ z ∈ S, ∀ a, (E.tracker update).move z a ∈ S
  force : ∀ z ∈ S, ∃ w, ∀ q ∈ S, (E.tracker update).execute w q = z
  decode : ∀ z ∈ S, ∀ q ∈ S, z.2 = q.2 → ∀ x, x ∈ z.1.val → x ∈ q.1.val → z = q

variable {E} {update : U → A → U} {S : Set (E.Mark × U)}

namespace Recorder

/-- Underlying states are pairs of an admissible entry and a point
in its mark. -/
@[ext] structure Entry (S : Set (E.Mark × U)) where
  key : S
  point : X
  mem : point ∈ key.val.1.val

variable (r : E.Recorder update S)

include r in
/-- Every possible mark must occur with at least one tag. Advance
any admissible pair by a word forcing the desired mark. -/
theorem covers (d : E.Mark) : ∃ z ∈ S, z.1 = d := by
  obtain ⟨z, hz⟩ := r.exists_pair
  obtain ⟨w, hit⟩ := d.property.realized
  obtain ⟨u, old⟩ := z.1.property.realized
  have stay (v : List A) (q) (hq : q ∈ S) :
      (E.tracker update).execute v q ∈ S := by
    induction v generalizing q with
    | nil => exact hq
    | cons a v ih => exact ih _ (r.closed q hq a)
  have mark (v : List A) (q) : ((E.tracker update).execute v q).1.val =
      E.execute v '' q.1.val := by
    induction v generalizing q with
    | nil => exact (Set.image_id _).symm
    | cons a v ih => exact (ih ((E.tracker update).move q a)).trans (Set.image_image ..)
  refine ⟨_, stay w z hz, Subtype.ext ?_⟩
  rw [mark, ← old, ← image_append, d.property.after hit]

def machine : EditAction (Entry S) A where
  move z a := ⟨⟨_, r.closed _ z.key.property a⟩, E.move z.point a, z.point, z.mem, rfl⟩

theorem machine_presents : E.Presents r.machine Entry.point := by
  obtain ⟨z, hz⟩ := r.exists_pair
  obtain ⟨w, inside⟩ := z.1.property.1
  exact ⟨fun _ _ => rfl, w, fun x => ⟨⟨⟨z, hz⟩, _, inside x⟩, rfl⟩⟩

theorem key_exec (z : Entry S) (w : List A) :
    (r.machine.execute w z).key.val = (E.tracker update).execute w z.key.val := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih => exact ih _

theorem machine_writable : r.machine.WritablePart Entry.key := by
  constructor
  · intro k
    obtain ⟨w, ok⟩ := r.force _ k.property
    exact ⟨w, fun z => Subtype.ext ((r.key_exec _ _).trans (ok _ z.key.property))⟩
  · intro z a
    have advance (y : Entry S) (eq : y.key = z.key) :
        (r.machine.move y a).key = (r.machine.move z a).key :=
      Subtype.ext (congrArg (fun k : S => (E.tracker update).move k.val a) eq)
    have mem (y : Entry S) (eq : y.key = z.key) : y.point ∈ z.key.val.1.val :=
      eq ▸ y.mem
    refine ⟨fun y eq => advance y eq, fun x hx y hy eq => ?_, ?_⟩
    · exact Entry.ext (Eq.trans hx (Eq.symm hy))
        ((z.key.val.1.property.transport [a]).injOn (mem x hx) (mem y hy)
          (congrArg Entry.point eq))
    · intro q eq
      have hit : q.point ∈ E.execute [a] '' z.key.val.1.val := by
        change q.key = _ at eq
        change q.point ∈ (r.machine.move z a).key.val.1.val
        exact eq ▸ q.mem
      obtain ⟨x, hx, yes⟩ := hit
      exact ⟨⟨z.key, x, hx⟩, rfl, Entry.ext (Eq.symm eq) yes⟩

include r in
theorem fits : E.BlindStorage U := by
  let tag (z : Entry S) := z.key.val.2
  refine ⟨_, _, _, _, _, tag, r.machine_presents, r.machine_writable, fun x y eq => ?_, ?_⟩
  · have same : x.point = y.point := congrArg Prod.fst eq
    exact Entry.ext (Subtype.ext (r.decode _ x.key.property _ y.key.property
      (congrArg (fun u : X × U => u.2) eq) x.point x.mem (same.symm ▸ y.mem))) same
  · obtain ⟨z, hz⟩ := r.exists_pair
    obtain ⟨w, hit⟩ := r.machine_writable.write ⟨z, hz⟩
    exact ⟨fun _ _ eq a => congrArg (fun u => update u a) eq, w,
      fun x y => congrArg (fun k : S => k.val.2) ((hit x).trans (hit y).symm)⟩

end Recorder

variable (E) [Nonempty X]

/-- Remove the implementation type and the auxiliary writable
coordinate from the existence test. -/
theorem blindStorage_iff (U : Type) : E.BlindStorage U ↔
    ∃ (update : U → A → U) (S : Set (E.Mark × U)), E.Recorder update S := by
  refine ⟨?_, fun ⟨_, _, r⟩ => r.fits⟩
  rintro ⟨Y, V, P, project, read, tag, h, p, inj, mem⟩
  let _ := h.nonempty
  let _ : Nonempty U := Nonempty.map tag h.nonempty
  have defined (a : A) : ∃ f, (fun y => tag (P.move y a)) = f ∘ tag :=
    (Function.factorsThrough_iff _).mp (fun _ _ eq => mem.stable _ _ eq a)
  choose f eq using defined
  let update (u : U) (a : A) := f a u
  let key (y : Y) := ((h.lift p y).mark, tag y)
  have advance (y : Y) (a) : key (P.move y a) = (E.tracker update).move (key y) a :=
    Prod.ext (congrArg Marked.mark (h.lift_respects p y a)) (congrFun (eq a) y)
  have play (w : List A) (y : Y) :
      key (P.execute w y) = (E.tracker update).execute w (key y) := by
    induction w generalizing y with
    | nil => rfl
    | cons a w ih =>
      change key (P.execute w (P.move y a)) =
        (E.tracker update).execute w ((E.tracker update).move (key y) a)
      rw [ih, advance]
  obtain ⟨g, factor, _⟩ := mem.factors
  have same {x y : Y} (e : read x = read y) : key x = key y :=
    Prod.ext (Subtype.ext (congrArg (fun v => project '' {z | read z = v}) e))
      ((congrFun factor x).symm.trans
        ((congrArg g ((p.same_code _ _).mp e)).trans (congrFun factor y)))
  refine ⟨update, Set.range key, Set.range_nonempty _, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩ a
    exact ⟨_, advance y a⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨w, ok⟩ := p.write (read y)
    refine ⟨w, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (play w x).symm.trans (same (ok x))
  · rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ agree x ⟨s, hs, left⟩ ⟨t, ht, right⟩
    have ls := same (x := s) (y := y) hs
    have rt := same (x := t) (y := z) ht
    have hit := inj (a₁ := s) (a₂ := t) (Prod.ext (left.trans right.symm)
      ((congrArg Prod.snd ls).trans (agree.trans (congrArg Prod.snd rt).symm)))
    exact ls.symm.trans ((congrArg key hit).trans rt)

end Rati.Physics.EditAction
