/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlDecomposition
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Atoms

/-!
# The center of the operational decompositions

Two incompatible decompositions can both be valid. Keep exactly the
decompositions which commute with every valid one. These form a Boolean
algebra, before imposing finiteness or choosing any names for state variables.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {S O A : Type} {P : Plant S O A}

namespace Decomposition

/-- Take only the part selected by both decompositions. -/
def meet (d e : P.Decomposition) (h : d.Compatible e) : P.Decomposition where
  pick x y := d.pick (e.pick x y) y
  diag x := by rw [e.diag, d.diag]
  rect x y z w := by rw [h.symm _ _ _ _, d.rect, e.rect]
  preserve n f ok x y := by rw [d.preserve n f ok, e.preserve n f ok]
  merge n f g p q := d.merge n _ _ (e.merge n f g p q) q

theorem Central.meet {d e : P.Decomposition} (a : d.Central) (b : e.Central) :
    (d.meet e (a e)).Central := by
  intro r x y z w
  change d.pick (e.pick (r.pick x y) (r.pick z w)) (r.pick z w) = _
  rw [b r, a r]
  rfl

end Decomposition

/-- The first factors of all decompositions compatible with every other one. -/
def Center (P : Plant S O A) := {d : P.Decomposition // d.Central}

namespace Center

def split (d : P.Center) : P.Decomposition := d.val
theorem central (d : P.Center) : d.split.Central := d.property

@[ext] theorem ext {d e : P.Center} (h : ∀ x y, d.split.pick x y = e.split.pick x y) :
    d = e := Subtype.ext (Decomposition.ext h)

instance : Top P.Center where
  top := ⟨{
    pick := fun x _ => x
    diag := fun _ => rfl
    rect := fun _ _ _ _ => rfl
    preserve := fun _ _ _ _ _ => rfl
    merge := fun _ _ _ h _ => h }, fun _ _ _ _ _ => rfl⟩

instance : Compl P.Center where
  compl d := ⟨d.split.flip, d.central.flip⟩

instance : Bot P.Center := ⟨(⊤ : P.Center)ᶜ⟩

instance : Min P.Center where
  min d e := ⟨d.split.meet e.split (d.central _), d.central.meet e.central⟩

instance : Max P.Center where
  max d e := (dᶜ ⊓ eᶜ)ᶜ

@[simp] theorem top_pick (x y : S) : (⊤ : P.Center).split.pick x y = x := rfl
@[simp] theorem bot_pick (x y : S) : (⊥ : P.Center).split.pick x y = y := rfl
@[simp] theorem compl_pick (d : P.Center) (x y : S) :
    dᶜ.split.pick x y = d.split.pick y x := rfl

theorem inf_pick (d e : P.Center) (x y : S) :
    (d ⊓ e).split.pick x y = d.split.pick (e.split.pick x y) y := rfl

theorem sup_pick (d e : P.Center) (x y : S) :
    (d ⊔ e).split.pick x y = d.split.pick x (e.split.pick x y) := rfl

theorem swap_inf (d e : P.Center) : d ⊓ e = e ⊓ d := by
  apply ext
  intro x y
  simpa only [inf_pick, e.split.diag] using
    (((e.split.compatible_iff d.split).mp (e.central _)).1 y x y).symm

theorem swap_sup (d e : P.Center) : d ⊔ e = e ⊔ d :=
  congrArg Compl.compl (swap_inf dᶜ eᶜ)

/-- A smaller factor needs only information retained by the larger one. -/
instance : LE P.Center where
  le d e := ∀ x y, e.split.left x y → d.split.left x y

theorem le_iff (d e : P.Center) :
    d ≤ e ↔ ∀ x y, e.split.left x y → d.split.left x y := Iff.rfl

theorem meet_of_le {d e : P.Center} (h : d ≤ e) : d ⊓ e = d := by
  apply ext
  intro x y
  exact congrFun (h _ _ (e.split.pick_left x y)) y

instance : PartialOrder P.Center where
  le_refl _ _ _ h := h
  le_trans _ _ _ h j x y eq := h _ _ (j x y eq)
  le_antisymm d e l r :=
    (meet_of_le l).symm.trans ((swap_inf d e).trans (meet_of_le r))

theorem upper (d e : P.Center) : d ≤ d ⊔ e := by
  intro x y h
  rw [Decomposition.left_iff] at h ⊢
  have eq := congrArg (fun s => d.split.pick s y) h
  simpa only [sup_pick, Decomposition.left_pick, d.split.diag] using eq

theorem lower (d e : P.Center) : d ⊓ e ≤ e := by
  intro x y h
  rw [Decomposition.left_iff] at h ⊢
  rw [inf_pick, h, d.split.diag]

instance : Lattice P.Center where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left := upper
  le_sup_right d e := by rw [swap_sup]; exact upper _ _
  sup_le d e f l r := by
    intro x y eq
    rw [Decomposition.left_iff, sup_pick, (e.split.left_iff x y).mp (r _ _ eq)]
    exact (d.split.left_iff x y).mp (l _ _ eq)
  inf_le_left d e := by rw [swap_inf]; exact lower _ _
  inf_le_right := lower
  le_inf d e f l r := by
    intro x y eq
    have left := r _ _ (f.split.pick_left x y)
    have right := l (f.split.pick x y) y ((e.split.left_iff _ _).mpr
      (((e ⊓ f).split.left_iff x y).mp eq))
    exact d.split.left.trans (d.split.left.symm left) right

/-- The interchange law pushes an intersection through a union. -/
instance : BooleanAlgebra P.Center where
  le_sup_inf d e f := by
    apply le_of_eq
    apply ext
    intro x y
    rw [inf_pick, sup_pick, sup_pick, Decomposition.left_pick, sup_pick, inf_pick]
    rw [((e.split.compatible_iff d.split).mp (e.central _)).1, Decomposition.right_pick]
  inf_compl_le_bot d := by
    apply le_of_eq
    apply ext
    intro x y
    rw [inf_pick, compl_pick, Decomposition.left_pick, d.split.diag, bot_pick]
  top_le_sup_compl d := by
    apply le_of_eq
    apply ext
    intro x y
    rw [sup_pick, compl_pick, Decomposition.right_pick, d.split.diag, top_pick]
  le_top d x y eq := by
    have same := ((⊤ : P.Center).split.left_iff x y).mp eq
    change x = y at same
    exact same ▸ d.split.left.refl _
  bot_le d x y _ := (Decomposition.left_iff ..).mpr rfl

theorem left_sup (d e : P.Center) (x y : S) :
    (d ⊔ e).split.left x y ↔ d.split.left x y ∧ e.split.left x y := by
  refine ⟨fun h => ⟨(le_iff ..).mp le_sup_left _ _ h, (le_iff ..).mp le_sup_right _ _ h⟩, ?_⟩
  simp only [Decomposition.left_iff, sup_pick]
  exact fun ⟨l, r⟩ => by rw [r, l]

end Center
end Rati.Physics.Embedded.Plant
