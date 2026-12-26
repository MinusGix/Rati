/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlDriverBounds
public import Rati.Physics.ControlRequestBlocks
import Mathlib.Data.Fintype.Pi

/-!
# The canonical components of a menu of installed laws

A coordinate specifies the next reading for a particular request and
current reading. For finite local registers and edit alphabets, every
impossibility has a finite witness, even for infinitely many requests,
readings and hidden states. The row classification therefore applies to
arbitrary simultaneous choices in the resulting components.
-/

@[expose] public section

namespace Rati.Physics

namespace ControlFactors

variable {H K Q I : Type} {V : I → Type}

/-- One implementation shared across requests. After choosing it, each
request selects a starting slot. -/
def loaded (U : H → K → Set ((i : I) → V i)) (Q : Type) : Set (Responses Q V) :=
  {x | ∃ h, ∀ q, ∃ k, rows x q ∈ U h k}

theorem loaded_reindexable (U : H → K → Set ((i : I) → V i)) (Q : Type) :
    Reindexable (loaded U Q) := by
  rintro f x ⟨h, ok⟩
  exact ⟨h, fun q => ok (f q)⟩

/-- For one implementation and slot, each column merely has to have
an allowed value. In particular the slot may determine an exact row. -/
def Box (S : Set ((i : I) → V i)) : Prop :=
  S.Nonempty → ∀ y, (∀ i, ∃ z ∈ S, z i = y i) → y ∈ S

private theorem Box.miss {S : Set ((i : I) → V i)} {x : (i : I) → V i} {D : Set I}
    (box : Box S) (live : S.Nonempty) (bad : ¬ Fits S x D) :
    ∃ i ∈ D, ∀ y ∈ S, y i ≠ x i := by
  by_contra! ok
  obtain ⟨z, hz⟩ := live
  have good : splice D x z ∈ S := by
    apply box ⟨z, hz⟩
    intro i
    by_cases mem : i ∈ D
    · rw [splice_inside mem]
      exact ok i mem
    · exact ⟨z, hz, (splice_outside mem).symm⟩
  exact bad ⟨_, good, fun _ hi => splice_inside hi⟩

/-- One failed request per implementation. At most one cell per
nonempty slot of that implementation suffices to witness the failure. -/
theorem loaded_obstruction [Fintype H] [Fintype K]
    {U : H → K → Set ((i : I) → V i)} (box : ∀ h k, Box (U h k))
    {x : Responses Q V} {D : Set (Q × I)} (bad : ¬ Fits (loaded U Q) x D) :
    ∃ W : Finset (Q × I), ↑W ⊆ D ∧ W.card ≤ Fintype.card H * Fintype.card K ∧
      ¬ Fits (loaded U Q) x ↑W := by
  classical
  have fail (h : H) : ∃ q, ∀ k, ¬ Fits (U h k) (rows x q) {i | (q, i) ∈ D} := by
    by_contra! yes
    unfold Fits at yes
    choose slot y ok agree using yes
    exact bad ⟨fun p => y p.1 p.2, ⟨h, fun q => ⟨_, ok q⟩⟩,
      fun ⟨q, i⟩ hmem => agree q i hmem⟩
  choose q rejects using fail
  let J := {p : H × K // (U p.1 p.2).Nonempty}
  have miss (p : J) := (box p.val.1 p.val.2).miss p.property (rejects p.val.1 p.val.2)
  choose col inside diff using miss
  let cell (p : J) := (q p.val.1, col p)
  refine ⟨Finset.univ.image cell, ?_, Finset.card_image_le.trans ?_, ?_⟩
  · intro i hi
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi
    exact inside p
  · simpa using Fintype.card_le_of_injective (Subtype.val : J → H × K) Subtype.val_injective
  · rintro ⟨y, ⟨h, ok⟩, agree⟩
    obtain ⟨k, hk⟩ := ok (q h)
    let p : J := ⟨(h, k), _, hk⟩
    exact diff p _ hk (agree _ (Finset.mem_image_of_mem cell (Finset.mem_univ p)))

end ControlFactors

namespace EditAction

open ControlFactors

variable {K A X Y Q : Type} (E : EditAction X A) (step : X → X) (read : X → Y)

/-- A word constrains a proposed law only on readings actually reached
after release. Neither surjectivity nor preservation of read is assumed. -/
theorem realizes_iff_steps (w : List A) (f : Y → Y) :
    E.Realizes step read f w ↔
      (∀ x, read (E.execute w x) = read x) ∧
        ∀ x n, read (history step (E.execute w x) (n + 1)) =
          f (read (history step (E.execute w x) n)) := by
  refine ⟨fun ok => ⟨fun x => ok x 0, fun x n => ?_⟩, ?_⟩
  · rw [ok, ok, history_succ]
  · rintro ⟨start, next⟩ x n
    exact congrFun ((history_iff f (read x) (fun i => read (history step (E.execute w x) i))).mpr
      ⟨start x, next x⟩) n

def laws (D : Driver K A) (k : K) : Set (Y → Y) :=
  {f | ∃ w, D.Emits k w ∧ E.Realizes step read f w}

theorem laws_box (D : Driver K A) (k : K) :
    Box (V := fun _ : Y => Y) (E.laws step read D k) := by
  rintro ⟨_, w, run, works⟩ y cover
  refine ⟨w, run, (E.realizes_iff_steps _ _ _ _).mpr
    ⟨((E.realizes_iff_steps _ _ _ _).mp works).1, fun x n => ?_⟩⟩
  obtain ⟨z, ⟨v, emits, hz⟩, eq⟩ := cover (read (history step (E.execute w x) n))
  have same := run.unique emits
  subst v
  exact (((E.realizes_iff_steps _ _ _ _).mp hz).2 x n).trans eq

/-- Rows are requests, columns are current readings, entries are next
readings. The whole table must be installed on a single physical driver. -/
def menu (K Q : Type) : Set (Q × Y → Y) := {x | E.Installed step read (Function.curry x) K}

theorem menu_eq (K Q : Type) :
    E.menu step read K Q =
      loaded (V := fun _ : Y => Y) (E.laws (K := K) step read) Q := by
  ext x
  constructor
  · rintro ⟨D, boot, run⟩
    refine ⟨D, fun q => ?_⟩
    obtain ⟨w, emitted, works⟩ := run q
    refine ⟨boot q, w, emitted, fun y n => ?_⟩
    rw [← emitted.release E step]
    exact works y n
  · rintro ⟨D, ok⟩
    unfold laws at ok
    simp only [Set.mem_ofPred_eq] at ok
    choose boot words emitted works using ok
    refine ⟨D, boot, fun q => ⟨_, emitted q, fun y n => ?_⟩⟩
    rw [(emitted q).release]
    exact works q y n

theorem menu_reindexable (K Q : Type) :
    Reindexable (V := fun _ : Y => Y) (E.menu step read K Q) := by
  rw [menu_eq]
  exact loaded_reindexable _ _

theorem menu_obstruction [Fintype K] [Fintype A] {x : Q × Y → Y} {D : Set (Q × Y)}
    (bad : ¬ Fits (E.menu step read K Q) x D) :
    ∃ W : Finset (Q × Y), ↑W ⊆ D ∧
      W.card ≤ (Fintype.card A * Fintype.card K + 1) ^ Fintype.card K * Fintype.card K ∧
      ¬ Fits (E.menu step read K Q) x ↑W := by
  classical
  have inj : Function.Injective (Driver.issue : Driver K A → K → Option (A × K)) := by
    rintro ⟨x⟩ ⟨y⟩ eq
    exact congrArg Driver.mk eq
  let _ := Fintype.ofInjective _ inj
  rw [menu_eq] at bad ⊢
  obtain ⟨W, sub, size, fail⟩ := loaded_obstruction (E.laws_box step read) bad
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod] at le
  exact ⟨W, sub, size.trans (Nat.mul_le_mul_right _ le), fail⟩

theorem menu_finiteCharacter [Finite K] [Finite A] (Q : Type) :
    FiniteCharacter (E.menu step read K Q) := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite A
  intro x D bad
  obtain ⟨W, sub, _, fail⟩ := E.menu_obstruction step read bad
  exact ⟨W, sub, fail⟩

/-- This tests complete request families by their independent pieces,
even for infinite request sets and readings. Each piece can use its
own witness. The conclusion provides a *single* implementation. -/
theorem installed_iff_blocks [Finite K] [Finite A] (Q : Type)
    (live : (E.menu step read K Q).Nonempty) (f : Q → Y → Y) :
    E.Installed step read f K ↔
      ∀ q e, Fits (E.menu step read K Q) (Function.uncurry f)
        {p | columns (V := fun _ => Y) (E.menu step read K Q) e p.2 ∧
          (q = p.1 ∨ Shared (V := fun _ => Y) (E.menu step read K Q) e)} := by
  have fin := E.menu_finiteCharacter (K := K) step read Q
  have re := E.menu_reindexable step read K Q
  change Function.uncurry f ∈ E.menu step read K Q ↔ _
  rw [mem_iff_blocks fin live]
  simp only [Prod.forall]
  have eq (q : Q) (e : Y) :
      block (E.menu step read K Q) (q, e) =
        {p | columns (V := fun _ => Y) (E.menu step read K Q) e p.2 ∧
          (q = p.1 ∨ Shared (V := fun _ => Y) (E.menu step read K Q) e)} :=
    Set.ext fun ⟨_, _⟩ => re.block_iff_columns fin
  simp only [eq]

end EditAction
end Rati.Physics
