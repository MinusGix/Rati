/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlCells

/-!
# Splitting off an exactly writable part

The values that are freely settable form a coordinate, with a bijective
transport of the remaining uncertainty along each edit. Such a description
of the entire machine exists precisely when every state lies in exactly
one minimum image. The writable coordinate is then canonical.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A V U : Type} (E : EditAction X A)

/-- A word can force any value of this coordinate. Each edit sends a
fiber bijectively onto a fiber. -/
structure WritablePart (read : X → V) : Prop where
  write : ∀ v, v ∈ E.writes read
  bij : ∀ x a, Set.BijOn (fun z => E.move z a)
    {y | read y = read x} {y | read y = read (E.move x a)}

/-- No points outside the union of strongest guarantees. -/
def Covered : Prop := ∀ x, ∃ D, E.MinimalImage D ∧ x ∈ D

variable {E} {read : X → V} {D : Set X}

namespace WritablePart

variable (p : E.WritablePart read)
include p

theorem stable : E.Stable read :=
  fun x y same a => (p.bij y a).mapsTo (x := x) same

theorem transport (x : X) (w : List A) : Set.BijOn (E.execute w)
    {y | read y = read x} {y | read y = read (E.execute w x)} := by
  induction w generalizing x with
  | nil => exact Set.bijOn_id _
  | cons a w ih => exact (ih (E.move x a)).comp (p.bij x a)

theorem saturated {w : List A} {x y : X} (hx : x ∈ E.image w) (eq : read y = read x) :
    y ∈ E.image w := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨k, _, hit⟩ := (p.transport z w).surjOn (a := y) eq
  exact ⟨k, hit⟩

variable [Nonempty X]

theorem onto : Function.Surjective read := by
  intro v
  obtain ⟨w, ok⟩ := p.write v
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨_, ok x⟩

theorem captures : E.Captures read := by
  intro B
  constructor
  · rintro ⟨w, hit⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨_, p.write (read (E.execute w x)), fun y eq => ?_⟩
    obtain ⟨z, same⟩ := p.saturated (w := w) ⟨x, rfl⟩ eq
    exact same ▸ hit z
  · rintro ⟨_, ⟨w, ok⟩, hit⟩
    exact ⟨w, fun x => hit _ (ok x)⟩

theorem minimal (v : V) : E.MinimalImage {x | read x = v} := by
  refine ⟨p.write v, ?_⟩
  intro B sub can x hx
  obtain ⟨m, _, ok⟩ := (p.captures B).mp can
  obtain ⟨y, eq⟩ := p.onto m
  have same : read y = v := sub (ok y eq)
  exact ok x (Eq.trans hx (same.symm.trans eq))

theorem covered : E.Covered := fun x => ⟨_, p.minimal (read x), rfl⟩

theorem separated : E.Separated := p.captures.separated

/-- Every such description induces the same identification of states. -/
theorem same_code (x y : X) : read x = read y ↔ E.code x = E.code y :=
  ⟨fun eq => E.code_same (p.minimal (read y)) eq rfl,
    fun eq => p.separated.saturated (p.minimal (read y)) (x := y) rfl eq.symm⟩

theorem unique {other : X → U} (q : E.WritablePart other) :
    ∃! e : V ≃ U, ∀ x, e (read x) = other x := by
  choose rep get using fun v => p.onto v
  let f (v) := other (rep v)
  have eq (x) : f (read x) = other x :=
    (q.same_code _ _).mpr ((p.same_code _ _).mp (get _))
  have inj : Function.Injective f := fun a b same =>
    (get a).symm.trans (((p.same_code _ _).mpr ((q.same_code _ _).mp same)).trans (get b))
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨x, rfl⟩ := q.onto u
    exact ⟨_, eq x⟩
  refine ⟨Equiv.ofBijective f ⟨inj, onto⟩, eq, fun e he => Equiv.ext fun v => ?_⟩
  obtain ⟨x, rfl⟩ := p.onto v
  exact (he x).trans (eq x).symm

end WritablePart

variable [Finite X]

theorem MinimalImage.transport (ok : E.MinimalImage D) (w : List A) :
    Set.BijOn (E.execute w) D (E.execute w '' D) := by
  obtain ⟨v, least, rfl⟩ := (E.minimal_iff_minimum D).mp ok
  exact ((E.minimum_iff_injective v).mp least w).bijOn_image

/-- Directed reachability inside each invariant context ensures coverage.
The action need not admit a uniform register. -/
theorem Mobile.covered (mobile : E.Mobile) : E.Covered := by
  intro x
  obtain ⟨w, hw⟩ := E.exists_minimum
  let y : E.Fiber (E.env x) := ⟨E.execute w x, E.env_execute w x⟩
  obtain ⟨u, eq⟩ := mobile (E.env x) y ⟨x, rfl⟩
  refine ⟨_, (E.minimal_iff_minimum _).mpr
    ⟨w ++ u, E.minimum_append hw u, rfl⟩, x, ?_⟩
  rw [execute_append]
  exact (E.play_val y u).symm.trans (congrArg Subtype.val eq)

variable (E) [Nonempty X]

theorem writable_code_iff : E.WritablePart E.code ↔ E.Separated ∧ E.Covered := by
  refine ⟨fun p => ⟨p.separated, p.covered⟩, ?_⟩
  rintro ⟨sep, all⟩
  have min (x) : E.MinimalImage {y | E.code y = E.code x} := by
    obtain ⟨_, ok, hx⟩ := all x
    rw [← sep.fiber ok hx]
    exact ok
  constructor
  · intro v
    obtain ⟨x, rfl⟩ := E.code_onto v
    exact (min x).1
  · intro x a
    have eq := sep.fiber ((min x).follow [a]) (x := E.move x a) ⟨x, rfl, rfl⟩
    rw [← eq]
    exact (min x).transport [a]

theorem writablePart_iff : (∃ (V : Type) (read : X → V), E.WritablePart read) ↔
    E.Separated ∧ E.Covered :=
  ⟨fun ⟨_, _, p⟩ => ⟨p.separated, p.covered⟩,
    fun h => ⟨_, _, E.writable_code_iff.mpr h⟩⟩

namespace WritablePart

variable {E}

omit [Finite X] in
/-- A skew product. The first coordinate is fully writable. Each edit
updates that coordinate autonomously and permutes the remaining data
within invariant contexts. The permutation may depend on the old value.
A fixed word writing the reference value provides the second coordinate. -/
theorem normal_form (p : E.WritablePart read) (base : V) :
    ∃ e : X ≃ V × {z // read z = base},
      (∀ x, (e x).1 = read x ∧ E.env (e x).2.val = E.env x) ∧
      ∀ v a, ∃ (u : V) (perm : Equiv.Perm {z // read z = base}),
        (∀ x, read x = v → e (E.move x a) = (u, perm (e x).2)) ∧
        ∀ z, E.env (perm z).val = E.env z.val := by
  obtain ⟨w, ok⟩ := p.write base
  let h (x) : {z // read z = base} := ⟨E.execute w x, ok x⟩
  have good (v : V) : Set.BijOn (E.execute w) {z | read z = v} {z | read z = base} := by
    obtain ⟨x, rfl⟩ := p.onto v
    simpa only [ok] using p.transport x w
  have bij : Function.Bijective (fun x => (read x, h x)) := by
    constructor
    · intro x y eq
      have same : read x = read y := congrArg Prod.fst eq
      exact (good _).injOn (x₁ := x) (x₂ := y) same rfl
        (congrArg (fun z => z.2.val) eq)
    · rintro ⟨v, z⟩
      obtain ⟨x, hx, same⟩ := (good v).surjOn z.property
      exact ⟨x, Prod.ext hx (Subtype.ext same)⟩
  let e := Equiv.ofBijective _ bij
  refine ⟨e, fun x => ⟨rfl, E.env_execute w x⟩, fun v a => ?_⟩
  obtain ⟨x, rfl⟩ := p.onto v
  let b := (good (read x)).equiv _
  let next := (p.bij x a).equiv _
  let out := (good (read (E.move x a))).equiv _
  let perm := b.symm.trans (next.trans out)
  have send (y) (hy : read y = read x) : perm (h y) = h (E.move y a) := by
    change out (next (b.symm (b ⟨y, hy⟩))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨read (E.move x a), perm, fun y hy => Prod.ext (p.stable _ _ hy a) (send y hy).symm,
    fun z => ?_⟩
  obtain ⟨y, hy, hit⟩ := (good (read x)).surjOn z.property
  have eq : h y = z := Subtype.ext hit
  rw [← eq, send y hy]
  exact (E.env_execute w _).trans ((E.fixed y a).trans (E.env_execute w y).symm)

end WritablePart

end Rati.Physics.EditAction
