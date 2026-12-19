/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.EditCost

/-!
# Incompatibility of additive and parallel products

Even after a change of factors, the same positive integral cost cannot
admit both a nontrivial additive product and a nontrivial product with
the maximum cost law. No cancellation or finiteness of the monoid is needed.
-/

@[expose] public section

namespace Rati.Physics.EditFactors.Cost

variable {M : Type} [Monoid M] (C : Cost M)

/-- Both sides can be completed in the time needed by the slower one. -/
structure MaxSplit (X Y : Set M) : Prop extends Direct X Y where
  time : ∀ x ∈ X, ∀ y ∈ Y, C.price (x * y) = max (C.price x) (C.price y)

variable {C} {X Y L R : Set M}

theorem Direct.symm (h : Direct X Y) : Direct Y X where
  unitL := h.unitR
  unitR := h.unitL
  mulL := h.mulR
  mulR := h.mulL
  commute y hy x hx := (h.commute x hx y hy).symm
  onto z := by
    obtain ⟨x, hx, y, hy, eq⟩ := h.onto z
    exact ⟨y, hy, x, hx, (h.commute x hx y hy).symm.trans eq⟩
  unique y hy x hx v hv u hu eq := by
    rw [← h.commute x hx y hy, ← h.commute u hu v hv] at eq
    exact (h.unique _ hx _ hy _ hu _ hv eq).symm

theorem Direct.inter (h : Direct X Y) {x : M} (l : x ∈ X) (r : x ∈ Y) : x = 1 :=
  (h.unique x l 1 h.unitR 1 h.unitL x r (by rw [one_mul, mul_one])).1

theorem Split.symm (h : C.Split L R) : C.Split R L where
  toDirect := h.toDirect.symm
  add y hy x hx := by rw [← h.commute x hx y hy, h.add x hx y hy, Nat.add_comm]

theorem MaxSplit.symm (h : C.MaxSplit X Y) : C.MaxSplit Y X where
  toDirect := h.toDirect.symm
  time y hy x hx := by rw [← h.commute x hx y hy, h.time x hx y hy, max_comm]

private theorem cheapest (C : Cost M) (one : 1 ∈ X) (nontriv : X ≠ {1}) :
    ∃ x ∈ X, x ≠ 1 ∧ ∀ y ∈ X, y ≠ 1 → C.price x ≤ C.price y := by
  classical
  have found : ∃ n, ∃ x ∈ X, x ≠ 1 ∧ C.price x = n := by
    by_contra! all
    exact nontriv (Set.ext fun y => ⟨fun hy => by
      change y = 1
      by_contra ne
      exact all _ y hy ne rfl, fun h => (show y = 1 from h) ▸ one⟩)
  obtain ⟨x, hx, ne, eq⟩ := Nat.find_spec found
  exact ⟨x, hx, ne, fun y hy ny => eq.le.trans (Nat.find_min' found ⟨y, hy, ny, rfl⟩)⟩

/-- All strictly cheaper elements belong to the other factor, so they
cannot multiply to a cheapest nonidentity element of this one. -/
theorem MaxSplit.has_atom (h : C.MaxSplit X Y) (nontriv : X ≠ {1}) :
    ∃ i : C.Edit, i.val ∈ X := by
  obtain ⟨x, hx, ne, low⟩ := cheapest C h.unitL nontriv
  have cheaper (z : M) (lt : C.price z < C.price x) : z ∈ Y := by
    obtain ⟨u, hu, v, hv, rfl⟩ := h.onto z
    rw [h.time u hu v hv] at lt
    have : u = 1 := by
      by_contra nu
      exact lt.not_ge ((low u hu nu).trans (le_max_left _ _))
    rwa [this, one_mul]
  refine ⟨⟨x, ne, ?_⟩, hx⟩
  intro u v eq add
  by_contra! both
  have pu := mt (C.free u).mp both.1
  have pv := mt (C.free v).mp both.2
  exact ne (h.inter hx (eq ▸ h.mulR u (cheaper u (by omega)) v (cheaper v (by omega))))

/-- A nonidentity element of an additive factor cannot run in parallel
with a nonidentity element of its complement. -/
private theorem apart (h : C.Split L R) {x y : M} (hx : x ∈ L) (hy : y ∈ R)
    (nx : x ≠ 1) (ny : y ≠ 1) (time : C.price (x * y) = max (C.price x) (C.price y)) :
    False := by
  have px := mt (C.free x).mp nx
  have py := mt (C.free y).mp ny
  rw [h.add x hx y hy] at time
  omega

private theorem same_side (p : C.MaxSplit X Y) (h : C.Split L R)
    {a b : C.Edit} (ax : a.val ∈ X) (by' : b.val ∈ Y) (al : a.val ∈ L) (bl : b.val ∈ L) :
    R = {1} := by
  by_contra nontriv
  obtain ⟨r, hr, nr, low⟩ := cheapest C h.unitR nontriv
  -- The projections of r are no more expensive than r. If one is outside
  -- L, it must be purely in R, contradicting the opposite parallel atom.
  have pure (z : M) (le : C.price z ≤ C.price r) : z ∈ L ∨ z ∈ R ∧ z ≠ 1 := by
    obtain ⟨u, hu, v, hv, rfl⟩ := h.onto z
    by_cases e : v = 1
    · left
      rwa [e, mul_one]
    have small := low v hv e
    rw [h.add u hu v hv] at le
    have unit := (C.free u).mp (by omega)
    right
    rw [unit, one_mul]
    exact ⟨hv, e⟩
  obtain ⟨x, hx, y, hy, eq⟩ := p.onto r
  have time := p.time x hx y hy
  rw [eq] at time
  rcases pure x (time.symm ▸ le_max_left _ _ : C.price x ≤ C.price r) with xl | ⟨xr, nx⟩
  · rcases pure y (time.symm ▸ le_max_right _ _ : C.price y ≤ C.price r) with yl | ⟨yr, ny⟩
    · exact nr (h.inter (eq ▸ h.mulL x xl y yl) hr)
    · exact apart h al yr a.property.1 ny (p.time _ ax _ hy)
  · exact apart h bl xr b.property.1 nx (p.symm.time _ by' _ hx)

/-- No nontrivial additive decomposition exists, even across *different*
submonoids from those used to exhibit the parallel decomposition. -/
theorem MaxSplit.no_additive (p : C.MaxSplit X Y) (nx : X ≠ {1}) (ny : Y ≠ {1})
    (h : C.Split L R) : L = {1} ∨ R = {1} := by
  obtain ⟨a, ax⟩ := p.has_atom nx
  obtain ⟨b, by'⟩ := p.symm.has_atom ny
  rcases h.local_edit a with al | ar <;> rcases h.local_edit b with bl | br
  · exact .inr (same_side p h ax by' al bl)
  · exact (apart h al br a.property.1 b.property.1 (p.time _ ax _ by')).elim
  · exact (apart h.symm ar bl a.property.1 b.property.1 (p.time _ ax _ by')).elim
  · exact .inl (same_side p h.symm ax by' ar br)

end Rati.Physics.EditFactors.Cost
