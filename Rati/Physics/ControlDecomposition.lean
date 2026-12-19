/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlProduct
public import Rati.Physics.ControlEffects

/-!
# State decompositions without prespecified sites

An ordered factorization of a set is encoded by the operation which takes
the left part of one state and the right part of another. Its laws are
those of a rectangular band. We impose two operational conditions. Every
achievable effect acts componentwise, and two effects available at a common
deadline can be combined at the same deadline.

Compatibility is the interchange law of two such operations. It is forced
when the system can uniformly prepare each state alongside the identity.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {S O A I : Type} {V : I → Type} {P : Plant S O A}

/-- A two-sided Cartesian decomposition compatible with control. -/
structure Decomposition (P : Plant S O A) where
  pick : S → S → S
  diag : ∀ x, pick x x = x
  rect : ∀ x y z w, pick (pick x y) (pick z w) = pick x w
  preserve : ∀ n f, P.Implements n f → ∀ x y, f (pick x y) = pick (f x) (f y)
  merge : ∀ n f g, P.Implements n f → P.Implements n g →
    P.Implements n (fun s => pick (f s) (g s))

namespace Decomposition

variable (d e : P.Decomposition)

@[ext] theorem ext {d e : P.Decomposition} (h : ∀ x y, d.pick x y = e.pick x y) : d = e := by
  cases d
  cases e
  cases funext fun x => funext (h x)
  rfl

@[simp] theorem left_pick (x y z : S) : d.pick (d.pick x y) z = d.pick x z :=
  (congrArg (d.pick (d.pick x y)) (d.diag z).symm).trans (d.rect ..)

@[simp] theorem right_pick (x y z : S) : d.pick x (d.pick y z) = d.pick x z :=
  (congrArg (fun t => d.pick t (d.pick y z)) (d.diag x).symm).trans (d.rect ..)

/-- Exchange sides. -/
def flip : P.Decomposition where
  pick x y := d.pick y x
  diag := d.diag
  rect _ _ _ _ := d.rect ..
  preserve _ _ ok x y := d.preserve _ _ ok y x
  merge _ _ _ f g := d.merge _ _ _ g f

@[simp] theorem flip_pick (x y : S) : d.flip.pick x y = d.pick y x := rfl
@[simp] theorem flip_flip : d.flip.flip = d := rfl

/-- Equality on the first factor. The same replacement is made in every context. -/
def left : Setoid S where
  r x y := d.pick x = d.pick y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

theorem left_iff (x y : S) : d.left x y ↔ d.pick x y = y := by
  constructor
  · exact fun eq => (congrFun eq y).trans (d.diag y)
  · intro eq
    exact funext fun z => (d.left_pick x y z).symm.trans (congrArg (fun s => d.pick s z) eq)

theorem pick_left (x y : S) : d.left (d.pick x y) x := funext (d.left_pick x y)
theorem pick_right (x y : S) : d.flip.left (d.pick x y) y := d.flip.pick_left y x

theorem reconstruct {x y z : S} (l : d.left z x) (r : d.flip.left z y) :
    z = d.pick x y := by
  have h := (d.diag z).symm.trans (congrFun l z)
  exact h.trans (congrFun r x)

theorem product (x y : S) : ∃! z, d.left z x ∧ d.flip.left z y :=
  ⟨_, ⟨d.pick_left x y, d.pick_right x y⟩, fun _ h => d.reconstruct h.1 h.2⟩

theorem autonomous : P.Autonomous d.left := by
  intro n p s t same
  rw [left_iff, ← d.preserve n _ ⟨p, rfl⟩, (d.left_iff s t).mp same]

/-- Applying the two replacements in either order selects the same four corners. -/
def Compatible : Prop :=
  ∀ x y z w, d.pick (e.pick x y) (e.pick z w) = e.pick (d.pick x z) (d.pick y w)

/-- A decomposition compatible with every physically valid decomposition. -/
def Central : Prop := ∀ e, d.Compatible e

theorem compatible_self : d.Compatible d := fun _ _ _ _ => (d.rect ..).trans (d.rect ..).symm

theorem Compatible.symm {d e : P.Decomposition} (h : d.Compatible e) : e.Compatible d :=
  fun x y z w => (h x z y w).symm

theorem Compatible.flip {d e : P.Decomposition} (h : d.Compatible e) : d.flip.Compatible e :=
  fun x y z w => h z w x y

theorem Central.flip {d : P.Decomposition} (h : d.Central) : d.flip.Central :=
  fun e => (h e).flip

/-- Compatibility is equivalent to preserving each side of the other
decomposition when either argument varies. -/
theorem compatible_iff : d.Compatible e ↔
    (∀ z x y, d.pick (e.pick x y) z = e.pick (d.pick x z) (d.pick y z)) ∧
    (∀ z x y, d.pick z (e.pick x y) = e.pick (d.pick z x) (d.pick z y)) := by
  constructor
  · intro h
    exact ⟨fun z x y => by simpa only [e.diag] using h x y z z,
      fun z x y => by simpa only [e.diag] using h z z x y⟩
  · rintro ⟨l, r⟩ x y z w
    rw [l, r, r, e.rect]

/-- Each constant replacement and the identity can be performed at a common
deadline. The deadline can depend on the state to be prepared. -/
def Preparable (P : Plant S O A) : Prop :=
  ∀ s : S, ∃ n, P.Implements n id ∧ P.Implements n (fun _ => s)

/-- Any two states can be merged by some effect at a deadline at which
the identity is also possible. Different pairs can use different programs. -/
def Synchronizing (P : Plant S O A) : Prop :=
  ∀ x y, ∃ n f, P.Implements n id ∧ P.Implements n f ∧ f x = f y

theorem synchronizing_of_reset {n : ℕ} {s : S}
    (idle : P.Implements n id) (reset : P.Implements n (fun _ => s)) : Synchronizing P :=
  fun _ _ => ⟨n, _, idle, reset, rfl⟩

/-- If two pairs can be merged separately, sequential composition can merge
both at once. The second program is chosen for the updated states. -/
theorem Synchronizing.two (h : Synchronizing P) (x y z w : S) :
    ∃ n f, P.Implements n id ∧ P.Implements n f ∧ f x = f y ∧ f z = f w := by
  obtain ⟨u, f, i, p, xy⟩ := h x y
  obtain ⟨v, g, j, q, zw⟩ := h (f z) (f w)
  exact ⟨u + v, g ∘ f, i.seq j, p.seq q, congrArg g xy, zw⟩

/-- Apply a synchronizing operation only to the second side. Every other
decomposition respects this partial operation, which leaves the first side
unchanged and erases the competing second-side inputs. -/
private theorem interchange_left (h : Synchronizing P) (x y z w : S) :
    d.left (e.pick (d.pick x y) (d.pick z w)) (e.pick x z) := by
  obtain ⟨n, f, idle, run, xy, zw⟩ := h.two x y z w
  let partialReset (s : S) := d.pick s (f s)
  have ok : P.Implements n partialReset := d.merge n _ _ idle run
  have erase (a b : S) (same : f a = f b) :
      partialReset (d.pick a b) = partialReset a := by
    unfold partialReset
    rw [d.preserve n _ run, d.rect, same]
  have eq := e.preserve n _ ok (d.pick x y) (d.pick z w)
  rw [erase x y xy, erase z w zw, ← e.preserve n _ ok] at eq
  have keep (s : S) : d.left (partialReset s) s := d.pick_left _ _
  refine d.left.trans (d.left.symm (keep _)) ?_
  rw [eq]
  exact keep _

/-- Pairwise merging suffices for interchange on arbitrary plant state spaces.
There need not be a single program that erases every state at once. -/
theorem central_of_synchronizing (h : Synchronizing P) : d.Central := by
  intro e x z y w
  exact (d.reconstruct (d.interchange_left e h x y z w)
    (d.flip.interchange_left e h y x w z)).symm

/-- In particular it suffices to have uniform preparation of every state. -/
theorem central_of_preparable (h : Preparable P) : d.Central := by
  apply d.central_of_synchronizing
  intro x y
  obtain ⟨n, idle, reset⟩ := h x
  exact synchronizing_of_reset idle reset x y

/-- Relative to a particular view, this operation takes the B coordinates
from its first argument and the rest from its second. -/
def On (view : (i : I) → S → V i) (B : Set I) : Prop :=
  ∀ x y, sameOn view B (d.pick x y) x ∧ sameOn view Bᶜ (d.pick x y) y

variable {view : (i : I) → S → V i} {B D : Set I}

/-- The interchange identity holds for any two coordinate selections,
independently of the implementation model. -/
theorem interchange_of_selection {f g : S → S → S}
    (a : ∀ x y, sameOn view B (f x y) x ∧ sameOn view Bᶜ (f x y) y)
    (b : ∀ x y, sameOn view D (g x y) x ∧ sameOn view Dᶜ (g x y) y)
    (faithful : Function.Injective (fun s i => view i s)) :
    ∀ x y z w, f (g x y) (g z w) = g (f x z) (f y w) := by
  intro x y z w
  apply faithful
  funext i
  dsimp only
  by_cases hi : i ∈ B
  · rw [(a _ _).1 i hi]
    by_cases hj : i ∈ D
    · rw [(b _ _).1 i hj, (b _ _).1 i hj, (a _ _).1 i hi]
    · rw [(b _ _).2 i hj, (b _ _).2 i hj, (a _ _).1 i hi]
  · rw [(a _ _).2 i hi]
    by_cases hj : i ∈ D
    · rw [(b _ _).1 i hj, (b _ _).1 i hj, (a _ _).2 i hi]
    · rw [(b _ _).2 i hj, (b _ _).2 i hj, (a _ _).2 i hi]

theorem On.compatible {d e : P.Decomposition}
    (a : d.On view B) (b : e.On view D) (faithful : Function.Injective (fun s i => view i s)) :
    d.Compatible e :=
  interchange_of_selection a b faithful

theorem On.left_eq {d : P.Decomposition}
    (a : d.On view B) (faithful : Function.Injective (fun s i => view i s)) :
    d.left = sameOn view B := by
  apply Setoid.ext
  intro x y
  rw [left_iff]
  constructor
  · intro e i hi
    exact ((a x y).1 i hi).symm.trans (congrArg (view i) e)
  · intro same
    apply faithful
    funext i
    by_cases hi : i ∈ B
    · exact ((a _ _).1 i hi).trans (same i hi)
    · exact (a _ _).2 i hi

theorem On.flip {d : P.Decomposition} (a : d.On view B) : d.flip.On view Bᶜ :=
  fun x y => ⟨(a y x).2, by rw [compl_compl]; exact (a y x).1⟩

theorem On.parallel {d : P.Decomposition}
    (a : d.On view B) (faithful : Function.Injective (fun s i => view i s)) :
    P.Parallel view B := by
  refine ⟨?_, a.left_eq faithful ▸ d.autonomous, a.flip.left_eq faithful ▸ d.flip.autonomous, ?_⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    refine ⟨d.pick s t, ?_⟩
    funext i
    by_cases hi : i ∈ B
    · rw [ControlFactors.splice_inside hi]; exact (a s t).1 i hi
    · rw [ControlFactors.splice_outside hi]; exact (a s t).2 i hi
  · intro n
    rw [cut_effects_iff]
    intro p q
    obtain ⟨r, eq⟩ := d.merge n _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    refine ⟨r, fun s => ?_⟩
    rw [eq]
    exact a _ _

end Decomposition

/-- Operational equivalence of the named and intrinsic definitions.
Every parallel cut of faithful coordinates supplies one unique state selector. -/
theorem parallel_iff_decomposition (P : Plant S O A) {view : (i : I) → S → V i}
    (faithful : Function.Injective (fun s i => view i s)) (B : Set I) :
    P.Parallel view B ↔ ∃! d : P.Decomposition, d.On view B := by
  refine ⟨fun h => ?_, fun ⟨_, onB, _⟩ => onB.parallel faithful⟩
  let l := sameOn view B
  let r := sameOn view Bᶜ
  choose pick sides using combine_states view h.state
  have unique (x y z : S) (a : l z x) (b : r z y) : z = pick x y := by
    apply faithful
    funext i
    by_cases hi : i ∈ B
    · exact (a i hi).trans ((sides x y).1 i hi)
    · exact (b i hi).trans ((sides x y).2 i hi)
  have onB (x y : S) := And.intro (l.symm (sides x y).1) (r.symm (sides x y).2)
  let d : P.Decomposition := {
    pick
    diag := fun x => (unique x x x (l.refl _) (r.refl _)).symm
    rect := fun x y z w => unique x w _
      (l.trans (onB _ _).1 (onB x y).1) (r.trans (onB _ _).2 (onB z w).2)
    preserve := by
      rintro n _ ⟨p, rfl⟩ x y
      exact unique _ _ _ (h.left n p _ _ (onB x y).1) (h.right n p _ _ (onB x y).2)
    merge := by
      rintro n _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      obtain ⟨z, ok⟩ := (P.cut_effects_iff view n B).mp (h.merge n) p q
      exact ⟨z, funext fun s => unique _ _ _ (ok s).1 (ok s).2⟩ }
  exact ⟨d, onB, fun e he => Decomposition.ext fun x y => unique x y _ (he x y).1 (he x y).2⟩

end Rati.Physics.Embedded.Plant
