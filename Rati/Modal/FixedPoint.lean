/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.ProvabilityAlgebra

/-!
# Modal Fixed-Point Theory (Bernardi Uniqueness & Sambin–De Jongh)

This module proves the core fixed-point theorems of Gödel–Löb provability logic purely
algebraically inside any Heyting `ProvabilityAlgebra`:

* `biHimp`: Heyting bi-implication `a ⇔ b := (a ⇨ b) ⊓ (b ⇨ a)`.
* `NonExpansive`: Functions preserving bi-implication (`x ⇔ y ≤ f x ⇔ f y`).
* `Modalized`: Contractive/guarded functions (`□(x ⇔ y) ≤ f x ⇔ f y`).
* `modalized_unique_fix`: **Bernardi's Uniqueness Theorem** — every modalized function has at most
  one fixed point.
* `box_comp_fix` and `comp_box_fix`: **Explicit Sambin–De Jongh Fixed-Point Theorems** — for any
  non-expansive `g`, both `x ↦ □(g x)` and `x ↦ g (□x)` have explicit, unique fixed points
  (`□(g ⊤)` and `g (□(g ⊤))`, respectively).
-/

namespace Rati.Modal.ProvabilityAlgebra

open scoped Provability

/-- Heyting bi-implication `a ⇔ b := (a ⇨ b) ⊓ (b ⇨ a)`. -/
def biHimp {α : Type*} [HeytingAlgebra α] (a b : α) : α := (a ⇨ b) ⊓ (b ⇨ a)

scoped[Provability] infix:60 " ⇔ " => Rati.Modal.ProvabilityAlgebra.biHimp

variable {α : Type*} [Rati.Modal.ProvabilityAlgebra α]

/-! ### Heyting Bi-Implication -/

theorem biHimp_comm (a b : α) : (a ⇔ b) = (b ⇔ a) :=
  inf_comm _ _

theorem biHimp_refl (a : α) : (a ⇔ a) = ⊤ := by
  simp [biHimp]

theorem biHimp_top (a : α) : (a ⇔ ⊤) = a := by
  simp [biHimp]

theorem biHimp_eq_top_iff {a b : α} : (a ⇔ b) = ⊤ ↔ a = b := by
  simp only [biHimp, inf_eq_top_iff, himp_eq_top_iff]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

theorem biHimp_le_left (a b : α) : (a ⇔ b) ≤ a ⇨ b := inf_le_left

theorem biHimp_le_right (a b : α) : (a ⇔ b) ≤ b ⇨ a := inf_le_right

theorem biHimp_inf_le_right (a b : α) : (a ⇔ b) ⊓ a ≤ b :=
  (inf_le_inf_right a inf_le_left).trans himp_inf_le

theorem biHimp_inf_le_left (a b : α) : (a ⇔ b) ⊓ b ≤ a :=
  (inf_le_inf_right b inf_le_right).trans himp_inf_le

theorem box_biHimp (a b : α) : □(a ⇔ b) ≤ □a ⇔ □b := by
  rw [biHimp, box_inf]
  exact inf_le_inf (box_himp a b) (box_himp b a)

/-! ### Non-Expansive & Modalized (Guarded) Maps -/

/-- A map `f : α → α` is *non-expansive* if equivalence of inputs implies equivalence of outputs:
`x ⇔ y ≤ f x ⇔ f y`. Every Heyting connective is non-expansive. -/
def NonExpansive (f : α → α) : Prop :=
  ∀ x y : α, (x ⇔ y) ≤ (f x ⇔ f y)

/-- A map `f : α → α` is *modalized* (guarded / contractive) if `□(x ⇔ y) ≤ f x ⇔ f y`. -/
def Modalized (f : α → α) : Prop :=
  ∀ x y : α, □(x ⇔ y) ≤ (f x ⇔ f y)

theorem nonExpansive_id : NonExpansive (id : α → α) :=
  fun _ _ => le_rfl

theorem nonExpansive_const (c : α) : NonExpansive (fun _ : α => c) :=
  fun _ _ => by rw [biHimp_refl]; exact le_top

theorem nonExpansive_comp {f g : α → α} (hf : NonExpansive f) (hg : NonExpansive g) :
    NonExpansive (f ∘ g) :=
  fun x y => (hg x y).trans (hf (g x) (g y))

theorem nonExpansive_himp_const (c : α) : NonExpansive (fun x : α => x ⇨ c) := by
  intro x y
  refine le_inf ?_ ?_
  · rw [le_himp_iff, le_himp_iff]
    calc
      ((x ⇔ y) ⊓ (x ⇨ c)) ⊓ y = (x ⇨ c) ⊓ ((x ⇔ y) ⊓ y) := by ac_rfl
      _ ≤ (x ⇨ c) ⊓ x := inf_le_inf_left _ (biHimp_inf_le_left x y)
      _ ≤ c := himp_inf_le
  · rw [le_himp_iff, le_himp_iff]
    calc
      ((x ⇔ y) ⊓ (y ⇨ c)) ⊓ x = (y ⇨ c) ⊓ ((x ⇔ y) ⊓ x) := by ac_rfl
      _ ≤ (y ⇨ c) ⊓ y := inf_le_inf_left _ (biHimp_inf_le_right x y)
      _ ≤ c := himp_inf_le

theorem nonExpansive_const_himp (c : α) : NonExpansive (fun x : α => c ⇨ x) := by
  intro x y
  refine le_inf ?_ ?_
  · rw [le_himp_iff, le_himp_iff]
    calc
      ((x ⇔ y) ⊓ (c ⇨ x)) ⊓ c = (x ⇔ y) ⊓ ((c ⇨ x) ⊓ c) := by ac_rfl
      _ ≤ (x ⇔ y) ⊓ x := inf_le_inf_left _ himp_inf_le
      _ ≤ y := biHimp_inf_le_right x y
  · rw [le_himp_iff, le_himp_iff]
    calc
      ((x ⇔ y) ⊓ (c ⇨ y)) ⊓ c = (x ⇔ y) ⊓ ((c ⇨ y) ⊓ c) := by ac_rfl
      _ ≤ (x ⇔ y) ⊓ y := inf_le_inf_left _ himp_inf_le
      _ ≤ x := biHimp_inf_le_left x y

theorem nonExpansive_compl : NonExpansive (fun x : α => xᶜ) := by
  simpa [← himp_bot] using nonExpansive_himp_const (⊥ : α)

theorem nonExpansive_inf {f g : α → α} (hf : NonExpansive f) (hg : NonExpansive g) :
    NonExpansive (fun x => f x ⊓ g x) := by
  intro x y
  refine le_inf ?_ ?_
  · rw [le_himp_iff]
    refine le_inf ?_ ?_
    · exact ((inf_le_inf_right _ (hf x y)).trans (inf_le_inf_left _ inf_le_left)).trans
        (biHimp_inf_le_right _ _)
    · exact ((inf_le_inf_right _ (hg x y)).trans (inf_le_inf_left _ inf_le_right)).trans
        (biHimp_inf_le_right _ _)
  · rw [le_himp_iff]
    refine le_inf ?_ ?_
    · exact ((inf_le_inf_right _ (hf x y)).trans (inf_le_inf_left _ inf_le_left)).trans
        (biHimp_inf_le_left _ _)
    · exact ((inf_le_inf_right _ (hg x y)).trans (inf_le_inf_left _ inf_le_right)).trans
        (biHimp_inf_le_left _ _)

theorem modalized_box : Modalized (box (α := α)) :=
  fun x y => box_biHimp x y

theorem modalized_comp_nonExpansive {f g : α → α} (hf : Modalized f) (hg : NonExpansive g) :
    Modalized (f ∘ g) :=
  fun x y => (box_mono (hg x y)).trans (hf (g x) (g y))

theorem nonExpansive_comp_modalized {f g : α → α} (hf : NonExpansive f) (hg : Modalized g) :
    Modalized (f ∘ g) :=
  fun x y => (hg x y).trans (hf (g x) (g y))

/-! ### Bernardi Uniqueness & Sambin–De Jongh Explicit Fixed Points -/

/-- **Bernardi's Uniqueness Theorem**: Any modalized function `f : α → α` has at most one
fixed point. -/
theorem modalized_unique_fix {f : α → α} (hf : Modalized f) {x y : α}
    (hx : f x = x) (hy : f y = y) : x = y := by
  have h : □(x ⇔ y) ≤ x ⇔ y := by
    simpa [hx, hy] using hf x y
  exact biHimp_eq_top_iff.mp (lob_rule h)

/-- **Explicit Fixed Point Theorem (Inner Form)**: For any non-expansive `h : α → α`,
`x := □(h ⊤)` is the unique fixed point of `y ↦ □(h y)`. -/
theorem box_comp_fix {h : α → α} (hh : NonExpansive h) :
    □(h (□(h ⊤))) = □(h ⊤) := by
  let x := □(h ⊤)
  have heq : x ≤ (h x ⇔ h ⊤) := by
    have hx : x = (x ⇔ ⊤) := (biHimp_top x).symm
    exact hx.le.trans (hh x ⊤)
  refine le_antisymm ?_ ?_
  · have h1 : h x ≤ x ⇨ h ⊤ := by
      rw [le_himp_iff, inf_comm]
      exact (inf_le_inf_right (h x) (heq.trans (biHimp_le_left _ _))).trans himp_inf_le
    calc
      □(h x) ≤ □(□(h ⊤) ⇨ h ⊤) := box_mono h1
      _ ≤ □(h ⊤) := box_lob (h ⊤)
  · have h2 : x ≤ h ⊤ ⇨ h x := heq.trans (biHimp_le_right _ _)
    have h3 : □x ≤ □(h ⊤) ⇨ □(h x) := (box_mono h2).trans (box_himp _ _)
    have h4 : x ≤ x ⇨ □(h x) := (box_box (h ⊤)).trans h3
    exact le_himp_iff.mp h4 |> fun h => (le_inf le_rfl le_rfl).trans h

/-- Uniqueness corollary for `y = □(h y)`: any solution equals `□(h ⊤)`. -/
theorem eq_box_top_of_eq_box_comp {h : α → α} (hh : NonExpansive h) {y : α}
    (hy : y = □(h y)) : y = □(h ⊤) :=
  modalized_unique_fix (modalized_comp_nonExpansive modalized_box hh) hy.symm (box_comp_fix hh)

/-- **Explicit Fixed Point Theorem (Outer Form / Sambin–De Jongh)**: For any non-expansive
`g : α → α`, `x := g (□(g ⊤))` is the unique fixed point of `y ↦ g (□y)`. -/
theorem comp_box_fix {g : α → α} (hg : NonExpansive g) :
    g (□(g (□(g ⊤)))) = g (□(g ⊤)) := by
  rw [box_comp_fix hg]

/-- Uniqueness corollary for `y = g (□y)`: any solution equals `g (□(g ⊤))`. -/
theorem eq_comp_box_top_of_eq_comp_box {g : α → α} (hg : NonExpansive g) {y : α}
    (hy : y = g (□y)) : y = g (□(g ⊤)) :=
  modalized_unique_fix (nonExpansive_comp_modalized hg modalized_box) hy.symm (comp_box_fix hg)

end Rati.Modal.ProvabilityAlgebra
