/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkCheck
public import Rati.Physics.ControlRecorder
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Deciding blind storage

Enumerate update tables and supports inside the product of strongest
guarantees and memory values. On a closed support, run ordinary preparation
search with singleton targets. In particular no search over unbounded
auxiliary implementation types is required.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A U : Type}

section Restricted

variable {Y : Type} (T : EditAction Y A) (S : Finset Y)
  (closed : ∀ z ∈ S, ∀ a, T.move z a ∈ S)

def restricted : EditAction S A :=
  ⟨fun z a => ⟨T.move z.val a, closed _ z.property a⟩⟩

theorem restricted_execute (z : S) (w : List A) :
    ((T.restricted S closed).execute w z).val = T.execute w z.val := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih => exact ih _

variable [DecidableEq Y] (alphabet : List A)

def forceAll : Bool :=
  let R := T.restricted S closed
  decide (∀ z : S, R.prepare? alphabet {z} ≠ none)

theorem forceAll_iff (all : ∀ a, a ∈ alphabet) :
    T.forceAll S closed alphabet = true ↔
      ∀ z ∈ S, ∃ w, ∀ q ∈ S, T.execute w q = z := by
  classical
  let R := T.restricted S closed
  change decide (∀ z : S, R.prepare? alphabet {z} ≠ none) = true ↔ _
  simp only [decide_eq_true_eq, ne_eq, R.prepare_none alphabet all, not_not, Can,
    Finset.mem_coe, Finset.mem_singleton]
  constructor
  · intro ok z hz
    obtain ⟨w, hit⟩ := ok ⟨z, hz⟩
    exact ⟨w, fun q hq => (T.restricted_execute S closed ⟨q, hq⟩ w).symm.trans
      (congrArg Subtype.val (hit _))⟩
  · intro ok z
    obtain ⟨w, hit⟩ := ok z.val z.property
    exact ⟨w, fun q => Subtype.ext
      ((T.restricted_execute S closed q w).trans (hit _ q.property))⟩

end Restricted

namespace Recorder

variable (E : EditAction X A) [DecidableEq X] (update : U → A → U)

/-- Concrete representation of marks by finite subsets. -/
def table : EditAction (Finset X × U) A :=
  ⟨fun p a => (p.1.image (fun x => E.move x a), update p.2 a)⟩

structure Valid (B : Finset (Finset X × U)) : Prop where
  has : B.Nonempty
  closed : ∀ z ∈ B, ∀ a, (table E update).move z a ∈ B
  force : ∀ z ∈ B, ∃ w, ∀ q ∈ B, (table E update).execute w q = z
  decode : ∀ z ∈ B, ∀ q ∈ B, z.2 = q.2 → ∀ x ∈ z.1, x ∈ q.1 → z = q

variable [Finite X]

noncomputable def encode (p : E.Mark × U) : Finset X × U :=
  (p.1.val.toFinite.toFinset, p.2)

omit [DecidableEq X] in
theorem injective : Function.Injective (encode (U := U) E) := by
  rintro ⟨d, u⟩ ⟨b, v⟩ h
  have same : d.val.toFinite.toFinset = b.val.toFinite.toFinset := congrArg Prod.fst h
  exact Prod.ext (Subtype.ext (d.val.toFinite.coe_toFinset.symm.trans
    ((congrArg (fun s : Finset X => (s : Set X)) same).trans b.val.toFinite.coe_toFinset)))
    (congrArg (fun z : Finset X × U => z.2) h)

theorem encode_step (p : E.Mark × U) (a : A) :
    encode E ((E.tracker update).move p a) = (table E update).move (encode E p) a := by
  refine Prod.ext ?_ rfl
  change (E.execute [a] '' p.1.val).toFinite.toFinset = p.1.val.toFinite.toFinset.image _
  apply Finset.coe_injective
  rw [Set.Finite.coe_toFinset, Finset.coe_image, Set.Finite.coe_toFinset]
  rfl

theorem encode_execute (p : E.Mark × U) (w : List A) :
    encode E ((E.tracker update).execute w p) = (table E update).execute w (encode E p) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    change encode E ((E.tracker update).execute w ((E.tracker update).move p a)) =
      (table E update).execute w ((table E update).move (encode E p) a)
    rw [ih, encode_step]

omit [DecidableEq X] in
theorem encode_mem (p : E.Mark × U) (x : X) : x ∈ (encode E p).1 ↔ x ∈ p.1.val := by
  simp [encode]

theorem valid_iff {S : Set (E.Mark × U)} {B : Finset (Finset X × U)}
    (same : (B : Set _) = encode E '' S) :
    Valid E update B ↔ E.Recorder update S := by
  have mem (z) : encode E z ∈ B ↔ z ∈ S := by
    rw [← Finset.mem_coe, same]
    exact ⟨fun ⟨q, hq, e⟩ => injective E e ▸ hq, fun hz => ⟨z, hz, rfl⟩⟩
  have back (z) (hz : z ∈ B) : ∃ q ∈ S, encode E q = z := by
    change z ∈ encode E '' S
    rwa [← same]
  constructor
  · intro v
    obtain ⟨p, hp⟩ := v.has
    obtain ⟨z, hz, _⟩ := back p hp
    refine ⟨⟨z, hz⟩, fun q hq a => (mem _).mp ?_, ?_, ?_⟩
    · rw [encode_step]
      exact v.closed _ ((mem _).mpr hq) a
    · intro q hq
      obtain ⟨w, ok⟩ := v.force _ ((mem _).mpr hq)
      exact ⟨w, fun d hd => injective E
        ((encode_execute E update d w).trans (ok _ ((mem _).mpr hd)))⟩
    · intro q hq d hd eq x hx hy
      exact injective E (v.decode _ ((mem _).mpr hq) _ ((mem _).mpr hd) eq x
        ((encode_mem E _ _).mpr hx) ((encode_mem E _ _).mpr hy))
  · intro r
    obtain ⟨z, hz⟩ := r.exists_pair
    refine ⟨⟨_, (mem _).mpr hz⟩, ?_, ?_, ?_⟩
    · intro q hq a
      obtain ⟨d, hd, rfl⟩ := back q hq
      rw [← encode_step, mem]
      exact r.closed d hd a
    · intro q hq
      obtain ⟨d, hd, rfl⟩ := back q hq
      obtain ⟨w, ok⟩ := r.force d hd
      refine ⟨w, fun b hb => ?_⟩
      obtain ⟨i, hi, rfl⟩ := back b hb
      rw [← encode_execute, ok i hi]
    · intro q hq b hb eq x hx hy
      obtain ⟨d, hd, rfl⟩ := back q hq
      obtain ⟨i, hi, rfl⟩ := back b hb
      exact congrArg _ (r.decode _ hd _ hi eq x ((encode_mem E _ _).mp hx)
        ((encode_mem E _ _).mp hy))

variable [Fintype A] [DecidableEq U] (alphabet : List A) (B : Finset (Finset X × U))

def check : Bool :=
  let T := table E update
  if h : ∀ z ∈ B, ∀ a, T.move z a ∈ B then
    decide (B.Nonempty ∧ ∀ z ∈ B, ∀ q ∈ B, z.2 = q.2 → ∀ x ∈ z.1, x ∈ q.1 → z = q) &&
      T.forceAll B h alphabet
  else false

omit [Finite X] in
theorem check_iff (all : ∀ a, a ∈ alphabet) :
    check E update alphabet B = true ↔ Valid E update B := by
  unfold check
  dsimp only
  split
  · rename_i h
    rw [Bool.and_eq_true, decide_eq_true_eq, forceAll_iff _ _ _ _ all]
    exact ⟨fun ⟨⟨z, d⟩, w⟩ => ⟨z, h, w, d⟩, fun v => ⟨⟨v.has, v.decode⟩, v.force⟩⟩
  · rename_i bad
    exact ⟨by simp, fun v => (bad v.closed).elim⟩

/-- Reject missing marks and decoding collisions before trying any
tables. The bounded quantifiers run over the proposed support. -/
def viable (imgs : Finset (Finset X)) : Bool :=
  decide (B.image Prod.fst = imgs ∧
    ∀ z ∈ B, ∀ q ∈ B, z.2 = q.2 → ∀ x ∈ z.1, x ∈ q.1 → z = q)

omit [Fintype A] [Finite X] in
theorem Valid.viable_of {imgs : Finset (Finset X)} (v : Valid E update B)
    (eq : B.image Prod.fst = imgs) : viable B imgs = true :=
  decide_eq_true ⟨eq, v.decode⟩

end Recorder

open Recorder

variable (E : EditAction X A) [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  (alphabet : List A) (U : Type) [Fintype U] [DecidableEq U]

/-- Exhaustive reference test for small machines. The subset search is
exponential in the number of mark and memory pairs. -/
def checkBlind : Bool :=
  let imgs := E.strongest alphabet
  let pairs := imgs ×ˢ (Finset.univ : Finset U)
  let candidates := pairs.powerset.filter fun B => viable B imgs
  decide (∃ B ∈ candidates, ∃ update : U → A → U, check E update alphabet B = true)

theorem checkBlind_iff [Nonempty X] (all : ∀ a, a ∈ alphabet) :
    E.checkBlind alphabet U = true ↔ E.BlindStorage U := by
  let pairs := E.strongest alphabet ×ˢ (Finset.univ : Finset U)
  have names (p : E.Mark × U) : encode E p ∈ pairs := by
    rw [Finset.mem_product, and_iff_left (Finset.mem_univ _), E.mem_strongest alphabet all]
    exact (show (↑(encode E p).1 : Set X) = p.1.val from p.1.val.toFinite.coe_toFinset).symm ▸
      p.1.property
  have range (z) (hz : z ∈ pairs) : ∃ p : E.Mark × U, encode E p = z := by
    have min := (E.mem_strongest alphabet all _).mp (Finset.mem_product.mp hz).1
    refine ⟨(⟨_, min⟩, z.2), Prod.ext ?_ rfl⟩
    exact Finset.coe_injective (Set.Finite.coe_toFinset (Set.toFinite (z.1 : Set X)))
  let candidates := pairs.powerset.filter fun B => viable B (E.strongest alphabet)
  change decide (∃ B ∈ candidates, ∃ update : U → A → U, check E update alphabet B = true) =
    true ↔ _
  simp only [candidates, decide_eq_true_eq, Finset.mem_filter, Finset.mem_powerset,
    check_iff _ _ _ _ all, blindStorage_iff]
  constructor
  · rintro ⟨B, ⟨sub, _⟩, update, v⟩
    let S := encode E ⁻¹' (B : Set (Finset X × U))
    have same : (B : Set _) = encode E '' S := by
      refine Set.Subset.antisymm (fun z hz => ?_) ?_
      · obtain ⟨p, rfl⟩ := range z (sub hz)
        exact ⟨p, hz, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact hp
    exact ⟨_, S, (valid_iff E update same).mp v⟩
  · rintro ⟨update, S, r⟩
    let B := (encode E '' S).toFinite.toFinset
    have eq : (B : Set _) = encode E '' S := Set.Finite.coe_toFinset _
    have sub : B ⊆ pairs := by
      rw [← Finset.coe_subset, eq]
      rintro _ ⟨p, _, rfl⟩
      exact names p
    have v := (valid_iff E update eq).mpr r
    refine ⟨B, ⟨sub, ?_⟩, update, v⟩
    apply Valid.viable_of _ _ _ v
    refine Finset.ext fun D => ?_
    rw [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (Finset.mem_product.mp (sub hz)).1
    · intro hd
      let d : E.Mark := ⟨D, (E.mem_strongest alphabet all D).mp hd⟩
      obtain ⟨z, hz, same⟩ := r.covers d
      have ok : encode E z ∈ (B : Set _) := by rw [eq]; exact ⟨z, hz, rfl⟩
      refine ⟨_, ok, Finset.coe_injective ?_⟩
      exact z.1.val.toFinite.coe_toFinset.trans (congrArg Subtype.val same)

end Rati.Physics.EditAction
