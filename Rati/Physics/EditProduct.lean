/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.EditParallel

/-!
# The operation combining two effects in a direct product

The two algebraic projections and the mixed effect are determined by the
submonoids. This applies both to serial and to parallel products.
-/

@[expose] public section

namespace Rati.Physics.EditFactors.Cost

variable {M : Type} [Monoid M] {L R : Set M}

namespace Direct

variable (d : Direct L R)

noncomputable def fst (x : M) := (d.onto x).choose
noncomputable def snd (x : M) := (d.onto x).choose_spec.2.choose

theorem fst_mem (x : M) : d.fst x ∈ L := (d.onto x).choose_spec.1
theorem snd_mem (x : M) : d.snd x ∈ R := (d.onto x).choose_spec.2.choose_spec.1

theorem pair (x : M) : d.fst x * d.snd x = x := (d.onto x).choose_spec.2.choose_spec.2

theorem parts {x y : M} (hx : x ∈ L) (hy : y ∈ R) :
    d.fst (x * y) = x ∧ d.snd (x * y) = y :=
  d.unique _ (d.fst_mem _) _ (d.snd_mem _) x hx y hy (d.pair _)

private theorem mult (x y : M) :
    d.fst (x * y) = d.fst x * d.fst y ∧ d.snd (x * y) = d.snd x * d.snd y := by
  refine d.unique _ (d.fst_mem _) _ (d.snd_mem _)
    _ (d.mulL _ (d.fst_mem x) _ (d.fst_mem y)) _ (d.mulR _ (d.snd_mem x) _ (d.snd_mem y)) ?_
  rw [d.pair, mul_assoc, ← mul_assoc (d.fst y), d.commute _ (d.fst_mem y) _ (d.snd_mem x),
    mul_assoc (d.snd x), d.pair, ← mul_assoc, d.pair]

/-- Take the first part of one effect and the second part of another. -/
noncomputable def combine (x y : M) := d.fst x * d.snd y

@[simp] theorem combine_self (x : M) : d.combine x x = x := d.pair x

theorem combine_combine (x y z w : M) :
    d.combine (d.combine x y) (d.combine z w) = d.combine x w := by
  unfold combine
  rw [(d.parts (d.fst_mem x) (d.snd_mem y)).1, (d.parts (d.fst_mem z) (d.snd_mem w)).2]

theorem combine_mul (x y z w : M) :
    d.combine (x * z) (y * w) = d.combine x y * d.combine z w := by
  unfold combine
  rw [(d.mult x z).1, (d.mult y w).2, mul_assoc, ← mul_assoc (d.fst z),
    d.commute _ (d.fst_mem z) _ (d.snd_mem y), mul_assoc (d.snd y), mul_assoc]

theorem combine_one (x : M) : d.combine x 1 = x ↔ x ∈ L := by
  have parts := d.parts d.unitL d.unitR
  rw [one_mul] at parts
  rw [combine, parts.2, mul_one]
  refine ⟨fun h => h ▸ d.fst_mem x, fun hx => ?_⟩
  simpa only [mul_one] using (d.parts hx d.unitR).1

theorem one_combine (x : M) : d.combine 1 x = x ↔ x ∈ R := by
  have parts := d.parts d.unitL d.unitR
  rw [one_mul] at parts
  rw [combine, parts.1, one_mul]
  refine ⟨fun h => h ▸ d.snd_mem x, fun hx => ?_⟩
  simpa only [one_mul] using (d.parts d.unitL hx).2

end Direct

theorem MaxSplit.combine_le {C : Cost M} (h : C.MaxSplit L R) (x y : M) :
    C.price (h.toDirect.combine x y) ≤ max (C.price x) (C.price y) := by
  let d := h.toDirect
  have cost (z) : C.price z = max (C.price (d.fst z)) (C.price (d.snd z)) :=
    (congrArg C.price (d.pair z).symm).trans (h.time _ (d.fst_mem z) _ (d.snd_mem z))
  rw [Direct.combine, h.time _ (d.fst_mem _) _ (d.snd_mem _)]
  exact max_le_max ((le_max_left _ _).trans (cost x).symm.le)
    ((le_max_right _ _).trans (cost y).symm.le)

end Rati.Physics.EditFactors.Cost
