/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlResets
public import Rati.Physics.ControlSimulation
public import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Recovering state relabellings and transporting the control factors

With all constant maps available, an abstract isomorphism of intervention
monoids is induced by a unique bijection on physical states. Preservation
of duration then gives matching menus at every deadline if both systems
can wait. Matching menus transport the center and its atoms, even when
the menus were matched by some other argument.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {S O A T U B : Type} {P : Plant S O A} {Q : Plant T U B}

namespace Effect

/-- Right zeros are definable just from composition. -/
def zeros (m : P.Effect ≃* Q.Effect) :
    {x : P.Effect // ∀ y, y * x = x} ≃ {u : Q.Effect // ∀ v, v * u = u} where
  toFun x := ⟨m x.val, fun y => by
    obtain ⟨w, rfl⟩ := m.surjective y
    rw [← map_mul, x.property]⟩
  invFun x := ⟨m.symm x.val, fun y => by
    obtain ⟨w, rfl⟩ := m.symm.surjective y
    rw [← map_mul, x.property]⟩
  left_inv x := Subtype.ext (m.symm_apply_apply _)
  right_inv x := Subtype.ext (m.apply_symm_apply _)

/-- No state identification is supplied. Right multiplication recovers
how every intervention acts on each state. -/
theorem reconstruct [Nonempty S] [Nonempty T] (p : P.Resettable) (q : Q.Resettable)
    (m : P.Effect ≃* Q.Effect) :
    ∃! e : S ≃ T, ∀ (f : P.Effect) s, e (f.act s) = (m f).act (e s) := by
  let e := p.points.trans ((zeros m).trans q.points.symm)
  have points (s : S) : m (p.point s) = q.point (e s) :=
    congrArg Subtype.val (q.points.apply_symm_apply (zeros m (p.points s))).symm
  refine ⟨e, fun f s => ?_, fun u ok => ?_⟩
  · have eq := map_mul m (p.point s) f
    rw [p.point_mul, points, points, q.point_mul] at eq
    exact congrArg (fun z => z.act (e s)) eq
  · apply Equiv.ext
    intro s
    have eq := ok (p.point s) s
    rwa [points, Resettable.point_act, Resettable.point_act] at eq

/-- Durations and composition suffice for all exact-time predictions under
the stated hypotheses, even with different interfaces. -/
theorem reconstruct_timed [Nonempty S] [Nonempty T]
    (p : P.Resettable) (q : Q.Resettable) (idleP : P.Implements 1 id)
    (idleQ : Q.Implements 1 id) (m : P.Effect ≃* Q.Effect)
    (time : ∀ f, (m f).duration = f.duration) :
    ∃! e : S ≃ T, (∀ (f : P.Effect) s, e (f.act s) = (m f).act (e s)) ∧ P.Equivalent Q e := by
  obtain ⟨e, action, unique⟩ := reconstruct p q m
  refine ⟨e, ⟨action, ?_⟩, fun u hu => unique u hu.1⟩
  intro n f g eq
  constructor
  · intro ok
    let x : P.Effect := ⟨f, n, ok⟩
    have same : (m x).act = g := funext fun t => by
      obtain ⟨s, rfl⟩ := e.surjective t
      exact (action x s).symm.trans (eq s)
    rw [← same, (m x).by_deadline idleQ, time]
    exact x.least ok
  · intro ok
    let y : Q.Effect := ⟨g, n, ok⟩
    obtain ⟨x, hx⟩ := m.surjective y
    have same : x.act = f := funext fun s => e.injective
      ((action x s).trans (by rw [hx]; exact (eq s).symm))
    rw [← same, x.by_deadline idleP, ← time, hx]
    exact y.least ok

end Effect

namespace Equivalent

variable {e : S ≃ T} (h : P.Equivalent Q e)

/-- Carry the replacement operation across the state bijection. -/
def transport (h : P.Equivalent Q e) (d : P.Decomposition) : Q.Decomposition where
  pick x y := e (d.pick (e.symm x) (e.symm y))
  diag x := by simp [d.diag]
  rect x y z w := by simp [d.rect]
  preserve n f ok x y := by
    have eq := d.preserve n _ (h.symm.forward ok) (e.symm x) (e.symm y)
    simpa using congrArg e eq
  merge n f g p q := by
    have ok := d.merge n _ _ (h.symm.forward p) (h.symm.forward q)
    simpa using h.forward ok

include h

@[simp] theorem transport_pick (d : P.Decomposition) (x y : T) :
    (h.transport d).pick x y = e (d.pick (e.symm x) (e.symm y)) := rfl

@[simp] theorem transport_back (d : P.Decomposition) :
    h.symm.transport (h.transport d) = d := by
  apply Decomposition.ext
  intro x y
  simp

theorem compatible {d f : P.Decomposition} (ok : d.Compatible f) :
    (h.transport d).Compatible (h.transport f) := by
  intro x y z w
  simp only [transport_pick, Equiv.symm_apply_apply, ok _ _ _ _]

theorem central {d : P.Decomposition} (ok : d.Central) : (h.transport d).Central := by
  intro g
  have eq : h.transport (h.symm.transport g) = g := h.symm.transport_back _
  exact eq ▸ h.compatible (ok (h.symm.transport g))

/-- The central decompositions, including their refinement order, are
intrinsic to the timed menu. -/
def centerIso (h : P.Equivalent Q e) : P.Center ≃o Q.Center where
  toFun d := ⟨h.transport d.split, h.central d.central⟩
  invFun d := ⟨h.symm.transport d.split, h.symm.central d.central⟩
  left_inv d := Subtype.ext (h.transport_back d.split)
  right_inv d := Subtype.ext (h.symm.transport_back d.split)
  map_rel_iff' := by
    intro d f
    change (∀ x y, (h.transport f.split).left x y → (h.transport d.split).left x y) ↔
      ∀ x y, f.split.left x y → d.split.left x y
    simp only [Decomposition.left_iff, transport_pick]
    constructor
    · intro le x y eq
      simpa using le (e x) (e y) (by simp [eq])
    · intro le x y eq
      have same := congrArg e.symm eq
      rw [Equiv.symm_apply_apply] at same
      rw [le _ _ same, Equiv.apply_symm_apply]

/-- In particular, the canonical components correspond one for one. -/
def factorEquiv (h : P.Equivalent Q e) : P.Factor ≃ Q.Factor where
  toFun a := ⟨h.centerIso a.val, (h.centerIso.isAtom_iff _).mpr a.property⟩
  invFun b := ⟨h.centerIso.symm b.val, (h.centerIso.symm.isAtom_iff _).mpr b.property⟩
  left_inv a := Subtype.ext (h.centerIso.symm_apply_apply a.val)
  right_inv a := Subtype.ext (h.centerIso.apply_symm_apply a.val)

theorem same_component (a : P.Factor) (x y : S) :
    Q.coordinate (h.factorEquiv a) (e x) = Q.coordinate (h.factorEquiv a) (e y) ↔
      P.coordinate a x = P.coordinate a y := by
  change (h.transport a.val.split).left (e x) (e y) ↔ a.val.split.left x y
  simp [Decomposition.left_iff]

end Equivalent
end Rati.Physics.Embedded.Plant
