/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlSpectrum
public import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi

/-!
# Intrinsic components of an embedded control system

A component is an atom of the Boolean algebra of central decompositions.
When this algebra is finite, the components jointly recover every state and
every menu of effects at a fixed time. All decompositions can be represented
as cuts of one faithful view exactly when they obey pairwise interchange.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {S O A : Type} (P : Plant S O A)

/-- No assumption on the number of commands, readings or programs. -/
instance finiteCenter [Finite S] : Finite P.Center :=
  Finite.of_injective (fun d : P.Center => d.split.pick)
    (fun _ _ eq => Center.ext fun x y => congrFun (congrFun eq x) y)

/-- An indivisible central factor. -/
abbrev Factor := {d : P.Center // IsAtom d}

/-- Read a component by the replacement it can make in every other state.
This needs no reference state and identifies exactly the left equivalence. -/
def coordinate (a : P.Factor) : S → (S → S) := a.val.split.pick

/-- All central factors are recognized by which side they are on.
This definition also makes sense before assuming finiteness. -/
def support (d : P.Center) : Set P.Factor := {a | a.val ≤ d}

theorem on_support (d : P.Center) :
    d.split.On (V := fun _ => S → S) P.coordinate (P.support d) := by
  intro x y
  constructor
  · intro a ha
    exact (Center.le_iff a.val d).mp ha _ _ (d.split.pick_left x y)
  · intro a ha
    have other : a.val ≤ dᶜ := le_compl_iff_disjoint_right.mpr
      (a.property.not_le_iff_disjoint.mp ha)
    exact (Center.le_iff ..).mp other _ _ (d.split.pick_right x y)

theorem on_factor (a : P.Factor) :
    a.val.split.On (V := fun _ => S → S) P.coordinate {a} := by
  have eq : P.support a.val = {a} := by
    ext b
    exact (a.property.le_iff_eq b.property.ne_bot).trans Subtype.val_inj
  rw [← eq]
  exact P.on_support _

section Finite

variable [Finite P.Center]

/-- The full powerset of the intrinsic components, including the two
trivial cuts, parameterizes all central decompositions. -/
noncomputable def powerset : P.Center ≃o Set P.Factor := by
  let _ := Fintype.ofFinite P.Center
  let _ := Fintype.toCompleteBooleanAlgebra P.Center
  let _ := CompleteBooleanAlgebra.toCompleteAtomicBooleanAlgebra (α := P.Center)
  exact CompleteAtomicBooleanAlgebra.toSetOfIsAtom

theorem powerset_apply (d : P.Center) : P.powerset d = P.support d := rfl

theorem coordinate_injective : Function.Injective (fun s a => P.coordinate a s) := by
  classical
  let _ := Fintype.ofFinite P.Factor
  let all := Finset.univ.sup (fun a : P.Factor => a.val)
  have cover : all = ⊤ := by
    apply P.powerset.injective
    ext a
    rw [powerset_apply, powerset_apply]
    change a.val ≤ all ↔ a.val ≤ ⊤
    exact iff_of_true (Finset.le_sup (f := fun a : P.Factor => a.val) (Finset.mem_univ a)) le_top
  intro x y same
  have eq : all.split.left x y := by
    apply Finset.sup_induction (p := fun d : P.Center => d.split.left x y)
    · exact (Decomposition.left_iff ..).mpr rfl
    · exact fun d hd e he => (d.left_sup e x y).mpr ⟨hd, he⟩
    · exact fun a _ => congrFun same a
  rw [cover, Decomposition.left_iff] at eq
  exact eq

/-- There is a unique way to select exactly these components. -/
theorem decomposition_of_set (B : Set P.Factor) :
    ∃! d : P.Decomposition, d.On (V := fun _ => S → S) P.coordinate B := by
  obtain ⟨d, rfl⟩ := P.powerset.surjective B
  exact (P.parallel_iff_decomposition P.coordinate_injective _).mp
    ((P.on_support d).parallel P.coordinate_injective)

/-- These coordinates describe exactly the center, even if other,
incompatible decompositions exist. -/
theorem central_iff (d : P.Decomposition) :
    d.Central ↔ ∃ B, d.On (V := fun _ => S → S) P.coordinate B := by
  refine ⟨fun h => ⟨_, P.on_support ⟨d, h⟩⟩, ?_⟩
  rintro ⟨B, onB⟩
  obtain ⟨e, rfl⟩ := P.powerset.surjective B
  have eq := (P.decomposition_of_set (P.support e)).unique onB (P.on_support e)
  exact eq.symm ▸ e.central

theorem parallel_coordinates (B : Set P.Factor) :
    P.Parallel (V := fun _ => S → S) P.coordinate B :=
  (P.parallel_iff_decomposition P.coordinate_injective _).mpr (P.decomposition_of_set B)

/-- Every independent choice of a state for each factor gives precisely one
physical state. The representatives can disagree about all other factors. -/
theorem assemble_states [Nonempty S] (choose : P.Factor → S) :
    ∃! s, ∀ a, P.coordinate a s = P.coordinate a (choose a) := by
  let R := states (V := fun _ => S → S) P.coordinate
  have live : R.Nonempty := Set.range_nonempty _
  have one (a : P.Factor) : ControlFactors.Cut R {a} := (P.parallel_coordinates _).state
  have h := (ControlFactors.mem_iff_singletons (ControlFactors.finiteCharacter_of_finite R)
    live one (fun a => P.coordinate a (choose a))).mpr
    (fun a => ⟨_, ⟨choose a, rfl⟩, rfl⟩)
  obtain ⟨s, eq⟩ := h
  exact ⟨s, fun a => congrFun eq a, fun t ok =>
    P.coordinate_injective (funext fun a => (ok a).trans (congrFun eq a).symm)⟩

/-- At a common deadline, independently choose an achievable effect per
factor. There is exactly one combined *transformation*, possibly many programs. -/
theorem assemble_effects [Nonempty A] (n : ℕ) (f : P.Factor → S → S)
    (ok : ∀ a, P.Implements n (f a)) :
    ∃! g, P.Implements n g ∧ ∀ a s, P.coordinate a (g s) = P.coordinate a (f a s) := by
  let R := P.effects (V := fun _ => S → S) P.coordinate n
  obtain ⟨b⟩ := ‹Nonempty A›
  have live : R.Nonempty := ⟨_, Plan.fixed (fun _ => b), rfl⟩
  have one (a : P.Factor) : ControlFactors.Cut R {a} := (P.parallel_coordinates _).merge n
  have h : (fun a s => P.coordinate a (f a s)) ∈ R := by
    apply (ControlFactors.mem_iff_singletons (ControlFactors.finiteCharacter_of_finite R)
      live one _).mpr
    intro a
    obtain ⟨p, hp⟩ := ok a
    exact ⟨_, ⟨p, rfl⟩, by rw [← hp]; rfl⟩
  obtain ⟨p, eq⟩ := h
  refine ⟨p.run P, ⟨⟨p, rfl⟩, fun a s => congrFun (congrFun eq a) s⟩, fun g hg => ?_⟩
  exact funext fun s => P.coordinate_injective (funext fun a =>
    (hg.2 a s).trans (congrFun (congrFun eq a) s).symm)

end Finite

end Rati.Physics.Embedded.Plant
