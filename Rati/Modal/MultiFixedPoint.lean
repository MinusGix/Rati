/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Rati.Modal.FixedPoint

/-!
# Multi-Variable & Arbitrary-Nesting Sambin–De Jongh Fixed-Point Theory

This module extends `Rati.Modal.FixedPoint` from 1-variable shallow equations to **arbitrary
simultaneous, arbitrarily deeply nested modalized systems** over any Heyting `ProvabilityAlgebra`
(simultaneously covering intuitionistic `iGL` and classical `GL`).

## Part 1: Purely Algebraic Multi-Variable Fixed-Point Engine

* `boxdot` (`⊡a := a ⊓ □a`): Strong necessity, satisfying `⊡a ≤ □(⊡a)` and `□a ≤ □(⊡a)`.
* `tupEq x y`: Componentwise Heyting bi-implication `Finset.univ.inf (fun i => x i ⇔ y i)`
  over any `Fintype ι`.
* `BoxdotLip`, `BoxdotLipFun`, `BoxdotLipSys`, `ModalizedFun`, `ModalizedSys`: The exact
  algebraic regularity classes closed under all Heyting connectives, composition, and `□`.
* `modalizedSys_uniform_unique` & `modalizedSys_unique_fix`: **Uniform & Simultaneous
  Multi-Variable Bernardi Uniqueness** over any `Fintype ι`.
* `box_comp_fix_boxdotLip`: **Deep 1-Variable Explicit Fixed-Point Theorem** —
  `□(h (□(h ⊤))) = □(h ⊤)` for arbitrary `BoxdotLip h` (arbitrary nesting depth of `□`).
* `boxedSysFixFin` & `boxedSysFix`: **Multi-Variable Boxed-System Fixed-Point Theorem** solving
  `u i = □(H u i)` over any `Fintype ι`, plus **Parametric Regularity** (`paramFix_boxdotLip`,
  `paramBoxedFix_modalized`) and **Bekić's Lemma** (`bekic_boxedSys`).
* `factorizedSysFix`: **General Factorized System Fixed-Point Theorem** solving
  `x = G (fun k => □(H x k))` for arbitrary `Fintype ι, κ`.
-/

namespace Rati.Modal.ProvabilityAlgebra

open scoped Provability

variable {α : Type*} [Rati.Modal.ProvabilityAlgebra α]

/-! ### Additional Heyting Bi-Implication Lemmas -/

theorem biHimp_trans (a b c : α) : (a ⇔ b) ⊓ (b ⇔ c) ≤ (a ⇔ c) := by
  refine le_inf ?_ ?_
  · rw [le_himp_iff]
    calc
      ((a ⇔ b) ⊓ (b ⇔ c)) ⊓ a = (b ⇔ c) ⊓ ((a ⇔ b) ⊓ a) := by ac_rfl
      _ ≤ (b ⇔ c) ⊓ b := inf_le_inf_left _ (biHimp_inf_le_right a b)
      _ ≤ c := biHimp_inf_le_right b c
  · rw [le_himp_iff]
    calc
      ((a ⇔ b) ⊓ (b ⇔ c)) ⊓ c = (a ⇔ b) ⊓ ((b ⇔ c) ⊓ c) := by ac_rfl
      _ ≤ (a ⇔ b) ⊓ b := inf_le_inf_left _ (biHimp_inf_le_left b c)
      _ ≤ a := biHimp_inf_le_left a b

theorem biHimp_inf_biHimp (a b c d : α) : (a ⇔ b) ⊓ (c ⇔ d) ≤ (a ⊓ c) ⇔ (b ⊓ d) := by
  refine le_inf ?_ ?_
  · rw [le_himp_iff]
    refine le_inf ?_ ?_
    · calc
        ((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (a ⊓ c) ≤ (a ⇔ b) ⊓ a :=
          inf_le_inf inf_le_left inf_le_left
        _ ≤ b := biHimp_inf_le_right a b
    · calc
        ((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (a ⊓ c) ≤ (c ⇔ d) ⊓ c :=
          inf_le_inf inf_le_right inf_le_right
        _ ≤ d := biHimp_inf_le_right c d
  · rw [le_himp_iff]
    refine le_inf ?_ ?_
    · calc
        ((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (b ⊓ d) ≤ (a ⇔ b) ⊓ b :=
          inf_le_inf inf_le_left inf_le_left
        _ ≤ a := biHimp_inf_le_left a b
    · calc
        ((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (b ⊓ d) ≤ (c ⇔ d) ⊓ d :=
          inf_le_inf inf_le_right inf_le_right
        _ ≤ c := biHimp_inf_le_left c d

theorem biHimp_sup_biHimp (a b c d : α) : (a ⇔ b) ⊓ (c ⇔ d) ≤ (a ⊔ c) ⇔ (b ⊔ d) := by
  refine le_inf ?_ ?_
  · rw [le_himp_iff, inf_sup_left]
    refine sup_le ?_ ?_
    · exact ((inf_le_inf_right a inf_le_left).trans (biHimp_inf_le_right a b)).trans le_sup_left
    · exact ((inf_le_inf_right c inf_le_right).trans (biHimp_inf_le_right c d)).trans le_sup_right
  · rw [le_himp_iff, inf_sup_left]
    refine sup_le ?_ ?_
    · exact ((inf_le_inf_right b inf_le_left).trans (biHimp_inf_le_left a b)).trans le_sup_left
    · exact ((inf_le_inf_right d inf_le_right).trans (biHimp_inf_le_left c d)).trans le_sup_right

theorem biHimp_himp_biHimp (a b c d : α) : (a ⇔ b) ⊓ (c ⇔ d) ≤ (a ⇨ c) ⇔ (b ⇨ d) := by
  refine le_inf ?_ ?_
  · rw [le_himp_iff, le_himp_iff]
    have h1 : (((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (a ⇨ c)) ⊓ b ≤ a := by
      calc
        (((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (a ⇨ c)) ⊓ b ≤ (a ⇔ b) ⊓ b :=
          inf_le_inf_right b (inf_le_left.trans inf_le_left)
        _ ≤ a := biHimp_inf_le_left a b
    have h2 : (((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (a ⇨ c)) ⊓ b ≤ c := by
      have ha : (((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (a ⇨ c)) ⊓ b ≤ (a ⇨ c) ⊓ a :=
        le_inf (inf_le_left.trans inf_le_right) h1
      exact ha.trans himp_inf_le
    calc
      (((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (a ⇨ c)) ⊓ b ≤ (c ⇔ d) ⊓ c :=
        le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) h2
      _ ≤ d := biHimp_inf_le_right c d
  · rw [le_himp_iff, le_himp_iff]
    have h1 : (((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (b ⇨ d)) ⊓ a ≤ b := by
      calc
        (((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (b ⇨ d)) ⊓ a ≤ (a ⇔ b) ⊓ a :=
          inf_le_inf_right a (inf_le_left.trans inf_le_left)
        _ ≤ b := biHimp_inf_le_right a b
    have h2 : (((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (b ⇨ d)) ⊓ a ≤ d := by
      have hb : (((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (b ⇨ d)) ⊓ a ≤ (b ⇨ d) ⊓ b :=
        le_inf (inf_le_left.trans inf_le_right) h1
      exact hb.trans himp_inf_le
    calc
      (((a ⇔ b) ⊓ (c ⇔ d)) ⊓ (b ⇨ d)) ⊓ a ≤ (c ⇔ d) ⊓ d :=
        le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) h2
      _ ≤ c := biHimp_inf_le_left c d

theorem biHimp_compl (a b : α) : (a ⇔ b) ≤ aᶜ ⇔ bᶜ :=
  nonExpansive_compl a b

/-! ### Strong Necessity `⊡a := a ⊓ □a` -/

/-- Strong necessity (boxed-dot): `⊡a := a ⊓ □a`. -/
def boxdot (a : α) : α := a ⊓ □a

scoped[Provability] prefix:75 "⊡" => Rati.Modal.ProvabilityAlgebra.boxdot

theorem boxdot_le_self (a : α) : ⊡a ≤ a := inf_le_left

theorem boxdot_le_box (a : α) : ⊡a ≤ □a := inf_le_right

theorem boxdot_top : ⊡(⊤ : α) = ⊤ := by
  simp [boxdot, box_top]

theorem boxdot_inf (a b : α) : ⊡(a ⊓ b) = ⊡a ⊓ ⊡b := by
  simp only [boxdot, box_inf]
  ac_rfl

theorem boxdot_mono : Monotone (boxdot (α := α)) :=
  fun _ _ hab => inf_le_inf hab (box_mono hab)

theorem box_le_box_boxdot (a : α) : □a ≤ □(⊡a) := by
  rw [boxdot, box_inf]
  exact le_inf le_rfl (box_box a)

theorem boxdot_le_box_boxdot (a : α) : ⊡a ≤ □(⊡a) :=
  (boxdot_le_box a).trans (box_le_box_boxdot a)

theorem box_le_boxdot_box (a : α) : □a ≤ ⊡(□a) :=
  le_inf le_rfl (box_box a)

theorem boxdot_box_eq (a : α) : ⊡(□a) = □a :=
  le_antisymm (boxdot_le_self _) (box_le_boxdot_box a)

theorem boxdot_idem (a : α) : ⊡(⊡a) = ⊡a :=
  le_antisymm (boxdot_le_self _) (le_inf le_rfl (boxdot_le_box_boxdot a))

theorem box_finset_inf {ι : Type*} (s : Finset ι) (f : ι → α) :
    □(s.inf f) = s.inf (fun i => □(f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [box_top]
  | insert a s ha ih => simp [box_inf, ih]

theorem boxdot_finset_inf {ι : Type*} (s : Finset ι) (f : ι → α) :
    ⊡(s.inf f) = s.inf (fun i => ⊡(f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boxdot_top]
  | insert a s ha ih => simp [boxdot_inf, ih]

/-! ### Deep 1-Variable `BoxdotLip` Fixed-Point Theorem -/

/-- A 1-variable map `h : α → α` is `BoxdotLip` if strong equivalence of inputs implies
equivalence of outputs: `⊡(x ⇔ y) ≤ h x ⇔ h y`. Unlike `NonExpansive`, this class is closed
under arbitrary compositions with `□` as well as all Heyting connectives. -/
def BoxdotLip (h : α → α) : Prop :=
  ∀ x y : α, ⊡(x ⇔ y) ≤ (h x ⇔ h y)

theorem boxdotLip_of_nonExpansive {h : α → α} (hh : NonExpansive h) : BoxdotLip h :=
  fun x y => (boxdot_le_self _).trans (hh x y)

theorem boxdotLip_of_modalized {h : α → α} (hh : Modalized h) : BoxdotLip h :=
  fun x y => (boxdot_le_box _).trans (hh x y)

theorem modalized_box_comp_boxdotLip {h : α → α} (hh : BoxdotLip h) :
    Modalized (fun x => □(h x)) := fun x y =>
  calc
    □(x ⇔ y) ≤ □(⊡(x ⇔ y)) := box_le_box_boxdot _
    _ ≤ □(h x ⇔ h y) := box_mono (hh x y)
    _ ≤ □(h x) ⇔ □(h y) := box_biHimp _ _

/-- **Deep 1-Variable Explicit Fixed-Point Theorem**: For ANY `BoxdotLip` map `h : α → α`
(allowing arbitrarily deeply nested `□` inside `h`), `x := □(h ⊤)` is the unique fixed point
of `y ↦ □(h y)`. -/
theorem box_comp_fix_boxdotLip {h : α → α} (hh : BoxdotLip h) :
    □(h (□(h ⊤))) = □(h ⊤) := by
  let x := □(h ⊤)
  have heq : x ≤ (h x ⇔ h ⊤) := by
    have hx : x ≤ ⊡(x ⇔ ⊤) := by
      rw [biHimp_top]
      exact box_le_boxdot_box (h ⊤)
    exact hx.trans (hh x ⊤)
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

/-- Uniqueness corollary for `y = □(h y)` with arbitrary `BoxdotLip h`. -/
theorem eq_box_top_of_eq_box_comp_boxdotLip {h : α → α} (hh : BoxdotLip h) {y : α}
    (hy : y = □(h y)) : y = □(h ⊤) :=
  modalized_unique_fix (modalized_box_comp_boxdotLip hh) hy.symm (box_comp_fix_boxdotLip hh)

/-! ### Tuple Equivalence & Multi-Variable Regularity -/

/-- Componentwise Heyting bi-implication on `ι → α`: `⋀_{i : ι} (x i ⇔ y i)`. -/
def tupEq {ι : Type*} [Fintype ι] (x y : ι → α) : α :=
  Finset.univ.inf (fun i => x i ⇔ y i)

theorem tupEq_le {ι : Type*} [Fintype ι] (x y : ι → α) (i : ι) :
    tupEq x y ≤ (x i ⇔ y i) :=
  Finset.inf_le (Finset.mem_univ i)

theorem le_tupEq_iff {ι : Type*} [Fintype ι] {a : α} {x y : ι → α} :
    a ≤ tupEq x y ↔ ∀ i, a ≤ (x i ⇔ y i) := by
  simp [tupEq, Finset.le_inf_iff]

theorem tupEq_comm {ι : Type*} [Fintype ι] (x y : ι → α) : tupEq x y = tupEq y x := by
  refine le_antisymm ?_ ?_
  · rw [le_tupEq_iff]; intro i; rw [biHimp_comm]; exact tupEq_le x y i
  · rw [le_tupEq_iff]; intro i; rw [biHimp_comm]; exact tupEq_le y x i

theorem tupEq_refl {ι : Type*} [Fintype ι] (x : ι → α) : tupEq x x = ⊤ := by
  rw [eq_top_iff, le_tupEq_iff]
  intro i
  rw [biHimp_refl]

theorem tupEq_eq_top_iff {ι : Type*} [Fintype ι] {x y : ι → α} :
    tupEq x y = ⊤ ↔ x = y := by
  constructor
  · intro h
    funext i
    apply biHimp_eq_top_iff.mp
    exact eq_top_iff.mpr (h ▸ tupEq_le x y i)
  · rintro rfl
    exact tupEq_refl x

theorem tupEq_trans {ι : Type*} [Fintype ι] (x y z : ι → α) :
    tupEq x y ⊓ tupEq y z ≤ tupEq x z := by
  rw [le_tupEq_iff]
  intro i
  exact (inf_le_inf (tupEq_le x y i) (tupEq_le y z i)).trans (biHimp_trans _ _ _)

theorem tupEq_finCons {n : ℕ} (a b : α) (u v : Fin n → α) :
    tupEq (Fin.cons a u) (Fin.cons b v) = (a ⇔ b) ⊓ tupEq u v := by
  refine le_antisymm ?_ ?_
  · refine le_inf ?_ ?_
    · simpa using tupEq_le (Fin.cons a u) (Fin.cons b v) 0
    · rw [le_tupEq_iff]
      intro i
      simpa using tupEq_le (Fin.cons a u) (Fin.cons b v) i.succ
  · rw [le_tupEq_iff]
    intro i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp only [Fin.cons_succ]
      exact inf_le_right.trans (tupEq_le u v j)

theorem tupEq_sumElim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x₁ y₁ : ι₁ → α) (x₂ y₂ : ι₂ → α) :
    tupEq (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) = tupEq x₁ y₁ ⊓ tupEq x₂ y₂ := by
  refine le_antisymm ?_ ?_
  · refine le_inf ?_ ?_
    · rw [le_tupEq_iff]; intro i; simpa using tupEq_le (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) (.inl i)
    · rw [le_tupEq_iff]; intro j; simpa using tupEq_le (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) (.inr j)
  · rw [le_tupEq_iff]
    intro s
    cases s with
    | inl i => simpa using inf_le_left.trans (tupEq_le x₁ y₁ i)
    | inr j => simpa using inf_le_right.trans (tupEq_le x₂ y₂ j)

theorem tupEq_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (x y : κ → α) :
    tupEq (x ∘ e) (y ∘ e) = tupEq x y := by
  refine le_antisymm ?_ ?_
  · rw [le_tupEq_iff]
    intro k
    simpa using tupEq_le (x ∘ e) (y ∘ e) (e.symm k)
  · rw [le_tupEq_iff]
    intro i
    exact tupEq_le x y (e i)

/-- A multi-variable scalar map `f : (ι → α) → α` is `BoxdotLipFun` if
`⊡(tupEq x y) ≤ f x ⇔ f y`. -/
def BoxdotLipFun {ι : Type*} [Fintype ι] (f : (ι → α) → α) : Prop :=
  ∀ x y : ι → α, ⊡(tupEq x y) ≤ (f x ⇔ f y)

/-- A multi-variable scalar map `f : (ι → α) → α` is `ModalizedFun` if
`□(tupEq x y) ≤ f x ⇔ f y`. -/
def ModalizedFun {ι : Type*} [Fintype ι] (f : (ι → α) → α) : Prop :=
  ∀ x y : ι → α, □(tupEq x y) ≤ (f x ⇔ f y)

/-- A multi-variable system `F : (ι → α) → (κ → α)` is `BoxdotLipSys` if
`⊡(tupEq x y) ≤ tupEq (F x) (F y)`. -/
def BoxdotLipSys {ι κ : Type*} [Fintype ι] [Fintype κ] (F : (ι → α) → (κ → α)) : Prop :=
  ∀ x y : ι → α, ⊡(tupEq x y) ≤ tupEq (F x) (F y)

/-- A multi-variable system `F : (ι → α) → (κ → α)` is `ModalizedSys` if
`□(tupEq x y) ≤ tupEq (F x) (F y)`. -/
def ModalizedSys {ι κ : Type*} [Fintype ι] [Fintype κ] (F : (ι → α) → (κ → α)) : Prop :=
  ∀ x y : ι → α, □(tupEq x y) ≤ tupEq (F x) (F y)

theorem boxdotLipSys_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {F : (ι → α) → (κ → α)} :
    BoxdotLipSys F ↔ ∀ k, BoxdotLipFun (fun x => F x k) := by
  constructor
  · intro h k x y; exact (h x y).trans (tupEq_le _ _ k)
  · intro h x y; rw [le_tupEq_iff]; intro k; exact h k x y

theorem modalizedSys_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {F : (ι → α) → (κ → α)} :
    ModalizedSys F ↔ ∀ k, ModalizedFun (fun x => F x k) := by
  constructor
  · intro h k x y; exact (h x y).trans (tupEq_le _ _ k)
  · intro h x y; rw [le_tupEq_iff]; intro k; exact h k x y

theorem boxdotLipFun_of_modalizedFun {ι : Type*} [Fintype ι] {f : (ι → α) → α}
    (hf : ModalizedFun f) : BoxdotLipFun f :=
  fun x y => (boxdot_le_box _).trans (hf x y)

theorem boxdotLipSys_of_modalizedSys {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : (ι → α) → (κ → α)} (hF : ModalizedSys F) : BoxdotLipSys F :=
  fun x y => (boxdot_le_box _).trans (hF x y)

theorem boxdotLipFun_const {ι : Type*} [Fintype ι] (c : α) :
    BoxdotLipFun (fun _ : ι → α => c) :=
  fun _ _ => by rw [biHimp_refl]; exact le_top

theorem boxdotLipFun_proj {ι : Type*} [Fintype ι] (i : ι) :
    BoxdotLipFun (fun x : ι → α => x i) :=
  fun x y => (boxdot_le_self _).trans (tupEq_le x y i)

theorem boxdotLipFun_compl {ι : Type*} [Fintype ι] {f : (ι → α) → α} (hf : BoxdotLipFun f) :
    BoxdotLipFun (fun x => (f x)ᶜ) :=
  fun x y => (hf x y).trans (biHimp_compl _ _)

theorem boxdotLipFun_inf {ι : Type*} [Fintype ι] {f g : (ι → α) → α}
    (hf : BoxdotLipFun f) (hg : BoxdotLipFun g) :
    BoxdotLipFun (fun x => f x ⊓ g x) :=
  fun x y => (le_inf (hf x y) (hg x y)).trans (biHimp_inf_biHimp _ _ _ _)

theorem boxdotLipFun_sup {ι : Type*} [Fintype ι] {f g : (ι → α) → α}
    (hf : BoxdotLipFun f) (hg : BoxdotLipFun g) :
    BoxdotLipFun (fun x => f x ⊔ g x) :=
  fun x y => (le_inf (hf x y) (hg x y)).trans (biHimp_sup_biHimp _ _ _ _)

theorem boxdotLipFun_himp {ι : Type*} [Fintype ι] {f g : (ι → α) → α}
    (hf : BoxdotLipFun f) (hg : BoxdotLipFun g) :
    BoxdotLipFun (fun x => f x ⇨ g x) :=
  fun x y => (le_inf (hf x y) (hg x y)).trans (biHimp_himp_biHimp _ _ _ _)

theorem modalizedFun_box {ι : Type*} [Fintype ι] {f : (ι → α) → α} (hf : BoxdotLipFun f) :
    ModalizedFun (fun x => □(f x)) := fun x y =>
  calc
    □(tupEq x y) ≤ □(⊡(tupEq x y)) := box_le_box_boxdot _
    _ ≤ □(f x ⇔ f y) := box_mono (hf x y)
    _ ≤ □(f x) ⇔ □(f y) := box_biHimp _ _

theorem boxdotLipFun_box {ι : Type*} [Fintype ι] {f : (ι → α) → α} (hf : BoxdotLipFun f) :
    BoxdotLipFun (fun x => □(f x)) :=
  boxdotLipFun_of_modalizedFun (modalizedFun_box hf)

theorem modalizedSys_box {ι κ : Type*} [Fintype ι] [Fintype κ] {H : (ι → α) → (κ → α)}
    (hH : BoxdotLipSys H) : ModalizedSys (fun x k => □(H x k)) :=
  modalizedSys_iff.mpr fun k => modalizedFun_box (boxdotLipSys_iff.mp hH k)

theorem boxdotLipSys_comp {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {G : (κ → α) → (μ → α)} {F : (ι → α) → (κ → α)}
    (hG : BoxdotLipSys G) (hF : BoxdotLipSys F) : BoxdotLipSys (G ∘ F) := by
  intro x y
  have h1 : ⊡(tupEq x y) ≤ ⊡(tupEq (F x) (F y)) := by
    refine le_inf (hF x y) ?_
    exact (boxdot_le_box_boxdot _).trans (box_mono (hF x y))
  exact h1.trans (hG (F x) (F y))

theorem modalizedSys_comp_boxdotLipSys {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {G : (κ → α) → (μ → α)} {F : (ι → α) → (κ → α)}
    (hG : ModalizedSys G) (hF : BoxdotLipSys F) : ModalizedSys (G ∘ F) := fun x y =>
  calc
    □(tupEq x y) ≤ □(⊡(tupEq x y)) := box_le_box_boxdot _
    _ ≤ □(tupEq (F x) (F y)) := box_mono (hF x y)
    _ ≤ tupEq (G (F x)) (G (F y)) := hG (F x) (F y)

theorem boxdotLipSys_comp_modalizedSys {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {G : (κ → α) → (μ → α)} {F : (ι → α) → (κ → α)}
    (hG : BoxdotLipSys G) (hF : ModalizedSys F) : ModalizedSys (G ∘ F) := by
  intro x y
  have h1 : □(tupEq x y) ≤ ⊡(tupEq (F x) (F y)) := by
    refine le_inf (hF x y) ?_
    exact (box_box _).trans (box_mono (hF x y))
  exact h1.trans (hG (F x) (F y))

/-! ### Multi-Variable Uniform & Simultaneous Bernardi Uniqueness -/

/-- **Uniform Multi-Variable Bernardi Uniqueness**: Inside any Heyting `ProvabilityAlgebra`,
for any modalized system `F : (ι → α) → (ι → α)` over a finite index type `ι`,
`⊡(x ⇔ F x) ⊓ ⊡(y ⇔ F y) ≤ (x ⇔ y)`. -/
theorem modalizedSys_uniform_unique {ι : Type*} [Fintype ι] {F : (ι → α) → (ι → α)}
    (hF : ModalizedSys F) (x y : ι → α) :
    ⊡(tupEq x (F x)) ⊓ ⊡(tupEq y (F y)) ≤ tupEq x y := by
  apply lob_le
  set b := ⊡(tupEq x (F x)) ⊓ ⊡(tupEq y (F y))
  have hb_box : b ≤ □b := by
    change ⊡(tupEq x (F x)) ⊓ ⊡(tupEq y (F y)) ≤ □(⊡(tupEq x (F x)) ⊓ ⊡(tupEq y (F y)))
    rw [box_inf]
    exact inf_le_inf (boxdot_le_box_boxdot _) (boxdot_le_box_boxdot _)
  have hbox_xy : b ⊓ □(b ⇨ tupEq x y) ≤ □(tupEq x y) := by
    calc
      b ⊓ □(b ⇨ tupEq x y) ≤ □b ⊓ □(b ⇨ tupEq x y) := inf_le_inf_right _ hb_box
      _ ≤ □b ⊓ (□b ⇨ □(tupEq x y)) := inf_le_inf_left _ (box_himp _ _)
      _ = (□b ⇨ □(tupEq x y)) ⊓ □b := inf_comm _ _
      _ ≤ □(tupEq x y) := himp_inf_le
  have hFxFy : b ⊓ □(b ⇨ tupEq x y) ≤ tupEq (F x) (F y) :=
    hbox_xy.trans (hF x y)
  have hxFx : b ⊓ □(b ⇨ tupEq x y) ≤ tupEq x (F x) :=
    inf_le_left.trans (inf_le_left.trans (boxdot_le_self _))
  have hFyy : b ⊓ □(b ⇨ tupEq x y) ≤ tupEq (F y) y := by
    rw [tupEq_comm (F y) y]
    exact inf_le_left.trans (inf_le_right.trans (boxdot_le_self _))
  exact (le_inf (le_inf hxFx hFxFy |>.trans (tupEq_trans _ _ _)) hFyy).trans (tupEq_trans _ _ _)

/-- **Simultaneous Multi-Variable Bernardi Uniqueness**: Any modalized system
`F : (ι → α) → (ι → α)` over a `Fintype ι` has at most one simultaneous fixed point. -/
theorem modalizedSys_unique_fix {ι : Type*} [Fintype ι] {F : (ι → α) → (ι → α)}
    (hF : ModalizedSys F) {x y : ι → α} (hx : F x = x) (hy : F y = y) : x = y := by
  have h : □(tupEq x y) ≤ tupEq x y := by
    simpa [hx, hy] using hF x y
  exact tupEq_eq_top_iff.mp (lob_rule h)

/-- **Parametric Fixed-Point Regularity**: If `F p x` is `BoxdotLip` in parameters `p` and
`Modalized` in variables `x`, then any fixed-point operator `fix p = F p (fix p)` is
automatically `BoxdotLipSys` in the parameters `p`. -/
theorem paramFix_boxdotLip {π ι : Type*} [Fintype π] [Fintype ι]
    {F : (π → α) → (ι → α) → (ι → α)}
    (hF : ∀ p q x y, ⊡(tupEq p q) ⊓ □(tupEq x y) ≤ tupEq (F p x) (F q y))
    {fix : (π → α) → (ι → α)} (hfix : ∀ p, F p (fix p) = fix p) :
    BoxdotLipSys fix := by
  intro p q
  apply lob_le
  have hbox_fix : ⊡(tupEq p q) ⊓ □(⊡(tupEq p q) ⇨ tupEq (fix p) (fix q)) ≤
      □(tupEq (fix p) (fix q)) := by
    calc
      ⊡(tupEq p q) ⊓ □(⊡(tupEq p q) ⇨ tupEq (fix p) (fix q))
          ≤ □(⊡(tupEq p q)) ⊓ (□(⊡(tupEq p q)) ⇨ □(tupEq (fix p) (fix q))) :=
            inf_le_inf (boxdot_le_box_boxdot _) (box_himp _ _)
      _ = (□(⊡(tupEq p q)) ⇨ □(tupEq (fix p) (fix q))) ⊓ □(⊡(tupEq p q)) := inf_comm _ _
      _ ≤ □(tupEq (fix p) (fix q)) := himp_inf_le
  have h := le_inf inf_le_left hbox_fix
  simpa [hfix p, hfix q] using h.trans (hF p q (fix p) (fix q))

/-- If `F p x i = □(H p x i)` where `H` is jointly `BoxdotLip` in `(p, x)`, then the fixed-point
operator `fix p` is in fact `ModalizedSys` in the parameters `p`. -/
theorem paramBoxedFix_modalized {π ι : Type*} [Fintype π] [Fintype ι]
    {H : (π → α) → (ι → α) → (ι → α)}
    (hH : BoxdotLipSys (fun s : (π ⊕ ι) → α => H (s ∘ Sum.inl) (s ∘ Sum.inr)))
    {fix : (π → α) → (ι → α)}
    (hfix : ∀ p i, fix p i = □(H p (fix p) i)) :
    ModalizedSys fix := by
  have hF : ∀ p q x y, ⊡(tupEq p q) ⊓ □(tupEq x y) ≤
      tupEq (fun i => □(H p x i)) (fun i => □(H q y i)) := by
    intro p q x y
    rw [le_tupEq_iff]
    intro i
    have h1 : ⊡(tupEq p q) ⊓ □(tupEq x y) ≤ □(⊡(tupEq (Sum.elim p x) (Sum.elim q y))) := by
      rw [tupEq_sumElim, boxdot_inf, box_inf]
      exact inf_le_inf (boxdot_le_box_boxdot _) (box_le_box_boxdot _)
    have h2 := h1.trans (box_mono ((hH (Sum.elim p x) (Sum.elim q y)).trans (tupEq_le _ _ i)))
    exact h2.trans (box_biHimp _ _)
  have hlip : BoxdotLipSys fix :=
    paramFix_boxdotLip hF (fun p => funext (fun i => (hfix p i).symm))
  intro p q
  rw [le_tupEq_iff]
  intro i
  rw [hfix p i, hfix q i]
  have hjoint : □(tupEq p q) ≤ □(⊡(tupEq (Sum.elim p (fix p)) (Sum.elim q (fix q)))) := by
    rw [tupEq_sumElim, boxdot_inf, box_inf]
    refine le_inf (box_le_box_boxdot _) ?_
    have hfp : □(tupEq p q) ≤ □(tupEq (fix p) (fix q)) :=
      (box_le_box_boxdot _).trans (box_mono (hlip p q))
    exact hfp.trans (box_le_box_boxdot _)
  exact (hjoint.trans (box_mono ((hH (Sum.elim p (fix p)) (Sum.elim q (fix q))).trans
    (tupEq_le _ _ i)))).trans (box_biHimp _ _)

/-! ### Multi-Variable Boxed-System Existence & Uniqueness (`u i = □(H u i)`) -/

/-- Explicit recursive solver for an `n`-variable boxed system `u i = □(H u i)` by
Sambin–De Jongh variable elimination. -/
def boxedSysFixFin : ∀ {n : ℕ}, ((Fin n → α) → (Fin n → α)) → (Fin n → α)
  | 0, _ => Fin.elim0
  | _ + 1, H =>
    let elim0 : (Fin _ → α) → α := fun v => □(H (Fin.cons ⊤ v) 0)
    let H' : (Fin _ → α) → (Fin _ → α) := fun v i => H (Fin.cons (elim0 v) v) i.succ
    let vStar := boxedSysFixFin H'
    Fin.cons (elim0 vStar) vStar

/-- **Multi-Variable Boxed-System Fixed-Point Theorem (`Fin n`)**:
For any `BoxdotLipSys H : (Fin n → α) → (Fin n → α)`, `boxedSysFixFin H` solves
`u i = □(H u i)` for all `i : Fin n`. -/
theorem boxedSysFixFin_eq : ∀ {n : ℕ} {H : (Fin n → α) → (Fin n → α)}
    (_hH : BoxdotLipSys H) (i : Fin n),
    boxedSysFixFin H i = □(H (boxedSysFixFin H) i)
  | 0, _, _, i => Fin.elim0 i
  | n + 1, H, hH, i => by
    let elim0 : (Fin n → α) → α := fun v => □(H (Fin.cons ⊤ v) 0)
    let H' : (Fin n → α) → (Fin n → α) := fun v j => H (Fin.cons (elim0 v) v) j.succ
    have hConsTop : BoxdotLipSys (fun v : Fin n → α => Fin.cons (⊤ : α) v) := by
      intro v w
      rw [tupEq_finCons, biHimp_refl, top_inf_eq]
      exact boxdot_le_self _
    have hElim0 : BoxdotLipFun elim0 := by
      have h0 : BoxdotLipFun (fun v => H (Fin.cons ⊤ v) 0) :=
        boxdotLipSys_iff.mp (boxdotLipSys_comp hH hConsTop) 0
      exact boxdotLipFun_box h0
    have hConsElim : BoxdotLipSys (fun v : Fin n → α => Fin.cons (elim0 v) v) := by
      intro v w
      rw [tupEq_finCons]
      exact le_inf (hElim0 v w) (boxdot_le_self _)
    have hH' : BoxdotLipSys H' := by
      rw [boxdotLipSys_iff]
      intro j
      exact boxdotLipSys_iff.mp (boxdotLipSys_comp hH hConsElim) j.succ
    have hIH := boxedSysFixFin_eq hH'
    refine Fin.cases ?_ ?_ i
    · -- Coordinate `0`: apply deep 1-variable `box_comp_fix_boxdotLip`!
      change elim0 (boxedSysFixFin H') =
        □(H (Fin.cons (elim0 (boxedSysFixFin H')) (boxedSysFixFin H')) 0)
      let h1 : α → α := fun x => H (Fin.cons x (boxedSysFixFin H')) 0
      have hh1 : BoxdotLip h1 := by
        intro x y
        have ht : tupEq (Fin.cons x (boxedSysFixFin H')) (Fin.cons y (boxedSysFixFin H')) =
            (x ⇔ y) := by
          rw [tupEq_finCons, tupEq_refl, inf_top_eq]
        have hstep :=
          (hH (Fin.cons x (boxedSysFixFin H')) (Fin.cons y (boxedSysFixFin H'))).trans
            (tupEq_le _ _ 0)
        simpa [ht, h1] using hstep
      exact (box_comp_fix_boxdotLip hh1).symm
    · -- Coordinate `j.succ`: directly from the induction hypothesis!
      intro j
      simpa [boxedSysFixFin, elim0, H'] using hIH j

/-- Uniqueness for `boxedSysFixFin`. -/
theorem boxedSysFixFin_unique {n : ℕ} {H : (Fin n → α) → (Fin n → α)}
    (hH : BoxdotLipSys H) {u : Fin n → α} (hu : ∀ i, u i = □(H u i)) :
    u = boxedSysFixFin H :=
  modalizedSys_unique_fix (modalizedSys_box hH)
    (funext fun i => (hu i).symm)
    (funext fun i => (boxedSysFixFin_eq hH i).symm)

/-- Explicit fixed-point solver for `u i = □(H u i)` over an arbitrary `Fintype ι`. -/
noncomputable def boxedSysFix {ι : Type*} [Fintype ι] (H : (ι → α) → (ι → α)) : ι → α :=
  let e := Fintype.equivFin ι
  boxedSysFixFin (fun u => H (u ∘ e) ∘ e.symm) ∘ e

/-- **Multi-Variable Boxed-System Fixed-Point Theorem (Arbitrary `Fintype ι`)**:
For any `BoxdotLipSys H : (ι → α) → (ι → α)`, `boxedSysFix H` solves `u i = □(H u i)`. -/
theorem boxedSysFix_eq {ι : Type*} [Fintype ι] {H : (ι → α) → (ι → α)}
    (hH : BoxdotLipSys H) (i : ι) :
    boxedSysFix H i = □(H (boxedSysFix H) i) := by
  let e := Fintype.equivFin ι
  let Hfin : (Fin (Fintype.card ι) → α) → (Fin (Fintype.card ι) → α) :=
    fun u => H (u ∘ e) ∘ e.symm
  have hHfin : BoxdotLipSys Hfin := by
    intro u v
    have h1 : tupEq (u ∘ e) (v ∘ e) = tupEq u v := tupEq_comp_equiv e u v
    have h2 : tupEq (H (u ∘ e) ∘ e.symm) (H (v ∘ e) ∘ e.symm) = tupEq (H (u ∘ e)) (H (v ∘ e)) :=
      tupEq_comp_equiv e.symm _ _
    simpa [Hfin, h1, h2] using hH (u ∘ e) (v ∘ e)
  have h := boxedSysFixFin_eq hHfin (e i)
  simpa [boxedSysFix, Hfin, e] using h

/-- Uniqueness for `boxedSysFix`. -/
theorem boxedSysFix_unique {ι : Type*} [Fintype ι] {H : (ι → α) → (ι → α)}
    (hH : BoxdotLipSys H) {u : ι → α} (hu : ∀ i, u i = □(H u i)) :
    u = boxedSysFix H :=
  modalizedSys_unique_fix (modalizedSys_box hH)
    (funext fun i => (hu i).symm)
    (funext fun i => (boxedSysFix_eq hH i).symm)

/-! ### Bekić's Lemma & General Factorized Systems -/

/-- **Bekić's Lemma for Boxed Systems**: Splitting a coupled system on `ι₁ ⊕ ι₂` into solving
`ι₂` parametrically in `ι₁` and then solving `ι₁` yields the exact same simultaneous fixed point. -/
theorem bekic_boxedSys {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {H₁ : (ι₁ → α) → (ι₂ → α) → (ι₁ → α)}
    {H₂ : (ι₁ → α) → (ι₂ → α) → (ι₂ → α)}
    (hH : BoxdotLipSys (fun s : (ι₁ ⊕ ι₂) → α =>
      Sum.elim (H₁ (s ∘ Sum.inl) (s ∘ Sum.inr)) (H₂ (s ∘ Sum.inl) (s ∘ Sum.inr)))) :
    let solve₂ : (ι₁ → α) → (ι₂ → α) := fun x => boxedSysFix (fun y => H₂ x y)
    let xStar : ι₁ → α := boxedSysFix (fun x => H₁ x (solve₂ x))
    let yStar : ι₂ → α := solve₂ xStar
    (∀ i, xStar i = □(H₁ xStar yStar i)) ∧ (∀ j, yStar j = □(H₂ xStar yStar j)) := by
  have hH₁ : BoxdotLipSys (fun s : (ι₁ ⊕ ι₂) → α => H₁ (s ∘ Sum.inl) (s ∘ Sum.inr)) := by
    rw [boxdotLipSys_iff]; intro i x y
    simpa using (hH x y).trans (tupEq_le _ _ (.inl i))
  have hH₂ : BoxdotLipSys (fun s : (ι₁ ⊕ ι₂) → α => H₂ (s ∘ Sum.inl) (s ∘ Sum.inr)) := by
    rw [boxdotLipSys_iff]; intro j x y
    simpa using (hH x y).trans (tupEq_le _ _ (.inr j))
  let solve₂ : (ι₁ → α) → (ι₂ → α) := fun x => boxedSysFix (fun y => H₂ x y)
  have hsolve₂_eq : ∀ x j, solve₂ x j = □(H₂ x (solve₂ x) j) := by
    intro x j
    have hSlice : BoxdotLipSys (fun y => H₂ x y) := by
      intro y₁ y₂
      have h := hH₂ (Sum.elim x y₁) (Sum.elim x y₂)
      simpa [tupEq_sumElim, tupEq_refl, top_inf_eq] using h
    exact boxedSysFix_eq hSlice j
  have hsolve₂_lip : BoxdotLipSys solve₂ :=
    boxdotLipSys_of_modalizedSys (paramBoxedFix_modalized hH₂ hsolve₂_eq)
  have hH₁_red : BoxdotLipSys (fun x => H₁ x (solve₂ x)) := by
    have hpair : BoxdotLipSys (fun x : ι₁ → α => Sum.elim x (solve₂ x)) := by
      intro x₁ x₂
      rw [tupEq_sumElim]
      exact le_inf (boxdot_le_self _) (hsolve₂_lip x₁ x₂)
    exact boxdotLipSys_comp hH₁ hpair
  let xStar : ι₁ → α := boxedSysFix (fun x => H₁ x (solve₂ x))
  let yStar : ι₂ → α := solve₂ xStar
  exact ⟨fun i => boxedSysFix_eq hH₁_red i, fun j => hsolve₂_eq xStar j⟩

/-- Explicit fixed-point solver for any **factorized modalized system**
`x = G (fun k => □(H x k))` over arbitrary `Fintype ι, κ`. -/
noncomputable def factorizedSysFix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : (κ → α) → (ι → α)) (H : (ι → α) → (κ → α)) : ι → α :=
  G (boxedSysFix (fun u => H (G u)))

/-- **General Factorized Multi-Variable Fixed-Point Theorem**:
If `G : (κ → α) → (ι → α)` and `H : (ι → α) → (κ → α)` are `BoxdotLipSys`, then
`xStar := factorizedSysFix G H` is the **unique** solution to `x = G (fun k => □(H x k))`. -/
theorem factorizedSysFix_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {G : (κ → α) → (ι → α)} {H : (ι → α) → (κ → α)}
    (hG : BoxdotLipSys G) (hH : BoxdotLipSys H) :
    factorizedSysFix G H = G (fun k => □(H (factorizedSysFix G H) k)) := by
  let uStar := boxedSysFix (fun u => H (G u))
  have hu : uStar = (fun k => □(H (G uStar) k)) :=
    funext fun k => boxedSysFix_eq (boxdotLipSys_comp hH hG) k
  change G uStar = G (fun k => □(H (G uStar) k))
  exact congrArg G hu

/-- Uniqueness for `factorizedSysFix`. -/
theorem factorizedSysFix_unique {ι κ : Type*} [Fintype ι] [Fintype κ]
    {G : (κ → α) → (ι → α)} {H : (ι → α) → (κ → α)}
    (hG : BoxdotLipSys G) (hH : BoxdotLipSys H)
    {x : ι → α} (hx : x = G (fun k => □(H x k))) :
    x = factorizedSysFix G H :=
  modalizedSys_unique_fix (boxdotLipSys_comp_modalizedSys hG (modalizedSys_box hH))
    hx.symm (factorizedSysFix_eq hG hH).symm

/-! ## Part 2: Syntactic Multi-Variable Sambin–De Jongh–Smoryński Theorem -/

/-- Deep-embedded modal formulas with constants in `α` and variables in `V`, representing
arbitrary terms in intuitionistic or classical Gödel–Löb provability logic (`iGL` / `GL`). -/
inductive ModalExpr (α : Type*) (V : Type*) : Type _
  | const : α → ModalExpr α V
  | var : V → ModalExpr α V
  | top : ModalExpr α V
  | bot : ModalExpr α V
  | compl : ModalExpr α V → ModalExpr α V
  | inf : ModalExpr α V → ModalExpr α V → ModalExpr α V
  | sup : ModalExpr α V → ModalExpr α V → ModalExpr α V
  | himp : ModalExpr α V → ModalExpr α V → ModalExpr α V
  | box : ModalExpr α V → ModalExpr α V

namespace ModalExpr

/-- Relativized provability `□[k] e := □(k ⇨ e)` as a syntactic macro. -/
def relBox {V : Type*} (k e : ModalExpr α V) : ModalExpr α V :=
  .box (.himp k e)

/-- Provability assuming consistency `□₁e := □((□⊥)ᶜ ⇨ e)` as a syntactic macro. -/
def boxCon {V : Type*} (e : ModalExpr α V) : ModalExpr α V :=
  relBox (.compl (.box .bot)) e

/-- Semantics of a `ModalExpr` in any `ProvabilityAlgebra α` under variable assignment `env`. -/
def eval {V : Type*} (env : V → α) : ModalExpr α V → α
  | .const c => c
  | .var v => env v
  | .top => ⊤
  | .bot => ⊥
  | .compl e => (eval env e)ᶜ
  | .inf e₁ e₂ => eval env e₁ ⊓ eval env e₂
  | .sup e₁ e₂ => eval env e₁ ⊔ eval env e₂
  | .himp e₁ e₂ => eval env e₁ ⇨ eval env e₂
  | .box e => □(eval env e)

@[simp] theorem eval_const {V : Type*} (env : V → α) (c : α) :
    (ModalExpr.const c).eval env = c := rfl
@[simp] theorem eval_var {V : Type*} (env : V → α) (v : V) :
    (ModalExpr.var (α := α) v).eval env = env v := rfl
@[simp] theorem eval_top {V : Type*} (env : V → α) :
    (ModalExpr.top (α := α) (V := V)).eval env = ⊤ := rfl
@[simp] theorem eval_bot {V : Type*} (env : V → α) :
    (ModalExpr.bot (α := α) (V := V)).eval env = ⊥ := rfl
@[simp] theorem eval_compl {V : Type*} (env : V → α) (e : ModalExpr α V) :
    (ModalExpr.compl e).eval env = (e.eval env)ᶜ := rfl
@[simp] theorem eval_inf {V : Type*} (env : V → α) (e₁ e₂ : ModalExpr α V) :
    (ModalExpr.inf e₁ e₂).eval env = e₁.eval env ⊓ e₂.eval env := rfl
@[simp] theorem eval_sup {V : Type*} (env : V → α) (e₁ e₂ : ModalExpr α V) :
    (ModalExpr.sup e₁ e₂).eval env = e₁.eval env ⊔ e₂.eval env := rfl
@[simp] theorem eval_himp {V : Type*} (env : V → α) (e₁ e₂ : ModalExpr α V) :
    (ModalExpr.himp e₁ e₂).eval env = e₁.eval env ⇨ e₂.eval env := rfl
@[simp] theorem eval_box {V : Type*} (env : V → α) (e : ModalExpr α V) :
    (ModalExpr.box e).eval env = □(e.eval env) := rfl
@[simp] theorem eval_relBox {V : Type*} (env : V → α) (k e : ModalExpr α V) :
    (ModalExpr.relBox k e).eval env = □[k.eval env] (e.eval env) := rfl
@[simp] theorem eval_boxCon {V : Type*} (env : V → α) (e : ModalExpr α V) :
    (ModalExpr.boxCon e).eval env = □₁(e.eval env) := rfl

/-- Variable renaming on `ModalExpr`. -/
def mapVar {V W : Type*} (f : V → W) : ModalExpr α V → ModalExpr α W
  | .const c => .const c
  | .var v => .var (f v)
  | .top => .top
  | .bot => .bot
  | .compl e => .compl (mapVar f e)
  | .inf e₁ e₂ => .inf (mapVar f e₁) (mapVar f e₂)
  | .sup e₁ e₂ => .sup (mapVar f e₁) (mapVar f e₂)
  | .himp e₁ e₂ => .himp (mapVar f e₁) (mapVar f e₂)
  | .box e => .box (mapVar f e)

/-- Simultaneous substitution on `ModalExpr`. -/
def subst {V W : Type*} (σ : V → ModalExpr α W) : ModalExpr α V → ModalExpr α W
  | .const c => .const c
  | .var v => σ v
  | .top => .top
  | .bot => .bot
  | .compl e => .compl (subst σ e)
  | .inf e₁ e₂ => .inf (subst σ e₁) (subst σ e₂)
  | .sup e₁ e₂ => .sup (subst σ e₁) (subst σ e₂)
  | .himp e₁ e₂ => .himp (subst σ e₁) (subst σ e₂)
  | .box e => .box (subst σ e)

theorem eval_mapVar {V W : Type*} (f : V → W) (env : W → α) (e : ModalExpr α V) :
    (e.mapVar f).eval env = e.eval (env ∘ f) := by
  induction e <;> simp [mapVar, *]

theorem eval_subst {V W : Type*} (σ : V → ModalExpr α W) (env : W → α) (e : ModalExpr α V) :
    (e.subst σ).eval env = e.eval (fun v => (σ v).eval env) := by
  induction e <;> simp [subst, *]

/-- Every `ModalExpr` over `π ⊕ ι` evaluates to a `BoxdotLipFun` in its `ι`-arguments for any
fixed assignment `envP : π → α` (requiring no `Fintype` assumption on the parameter type `π`). -/
theorem eval_boxdotLipRight {π ι : Type*} [Fintype ι]
    (e : ModalExpr α (π ⊕ ι)) (envP : π → α) :
    BoxdotLipFun (fun u : ι → α => e.eval (Sum.elim envP u)) := by
  induction e with
  | const c => exact boxdotLipFun_const c
  | var v =>
    cases v with
    | inl p => exact boxdotLipFun_const (envP p)
    | inr i => exact boxdotLipFun_proj i
  | top => exact boxdotLipFun_const ⊤
  | bot => exact boxdotLipFun_const ⊥
  | compl _ ih => exact boxdotLipFun_compl ih
  | inf _ _ ih₁ ih₂ => exact boxdotLipFun_inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact boxdotLipFun_sup ih₁ ih₂
  | himp _ _ ih₁ ih₂ => exact boxdotLipFun_himp ih₁ ih₂
  | box _ ih => exact boxdotLipFun_box ih

/-- Syntactic guardedness in the right (`ι`) variables: every occurrence of `Sum.inr i` lies
strictly beneath at least one `□`, while parameter variables `Sum.inl p` may appear freely
(both boxed and unboxed). -/
def GuardedRight {π ι : Type*} : ModalExpr α (π ⊕ ι) → Prop
  | .const _ => True
  | .var (.inl _) => True
  | .var (.inr _) => False
  | .top => True
  | .bot => True
  | .compl e => GuardedRight e
  | .inf e₁ e₂ => GuardedRight e₁ ∧ GuardedRight e₂
  | .sup e₁ e₂ => GuardedRight e₁ ∧ GuardedRight e₂
  | .himp e₁ e₂ => GuardedRight e₁ ∧ GuardedRight e₂
  | .box _ => True

/-- Every `GuardedRight` formula evaluates to a `ModalizedFun` in its `ι`-arguments. -/
theorem eval_modalizedRight_of_guarded {π ι : Type*} [Fintype ι]
    {e : ModalExpr α (π ⊕ ι)} (hg : GuardedRight e) (envP : π → α) :
    ModalizedFun (fun u : ι → α => e.eval (Sum.elim envP u)) := by
  induction e with
  | const c => intro _ _; simp [biHimp_refl]
  | var v =>
    cases v with
    | inl p => intro _ _; simp [biHimp_refl]
    | inr i => exact False.elim hg
  | top => intro _ _; simp [biHimp_refl]
  | bot => intro _ _; simp [biHimp_refl]
  | compl _ ih =>
    intro x y
    exact (ih hg x y).trans (biHimp_compl _ _)
  | inf _ _ ih₁ ih₂ =>
    intro x y
    exact (le_inf (ih₁ hg.1 x y) (ih₂ hg.2 x y)).trans (biHimp_inf_biHimp _ _ _ _)
  | sup _ _ ih₁ ih₂ =>
    intro x y
    exact (le_inf (ih₁ hg.1 x y) (ih₂ hg.2 x y)).trans (biHimp_sup_biHimp _ _ _ _)
  | himp _ _ ih₁ ih₂ =>
    intro x y
    exact (le_inf (ih₁ hg.1 x y) (ih₂ hg.2 x y)).trans (biHimp_himp_biHimp _ _ _ _)
  | box e' _ =>
    exact modalizedFun_box (eval_boxdotLipRight e' envP)

/-! ### Syntactic Boxed-System Elimination (`solveBoxedExprFin`) -/

/-- Purely syntactic, computable solver for any `n`-variable boxed system
`u i = □(H i [p, u])`. Outputs explicit formulas in the parameters `π` alone (eliminating all
`Fin n` variables). -/
def solveBoxedExprFin {π : Type*} :
    ∀ {n : ℕ}, (Fin n → ModalExpr α (π ⊕ Fin n)) → (Fin n → ModalExpr α π)
  | 0, _ => Fin.elim0
  | _ + 1, H =>
    let elim0 : ModalExpr α (π ⊕ Fin _) :=
      .box ((H 0).subst (Sum.elim (fun p => .var (.inl p))
        (Fin.cons .top (fun j => .var (.inr j)))))
    let H' : Fin _ → ModalExpr α (π ⊕ Fin _) := fun i =>
      (H i.succ).subst (Sum.elim (fun p => .var (.inl p))
        (Fin.cons elim0 (fun j => .var (.inr j))))
    let vSol : Fin _ → ModalExpr α π := solveBoxedExprFin H'
    let x0Sol : ModalExpr α π :=
      elim0.subst (Sum.elim (fun p => .var p) vSol)
    Fin.cons x0Sol vSol

/-- `solveBoxedExprFin` evaluates literally to the algebraic solver `boxedSysFixFin`. -/
theorem eval_solveBoxedExprFin_eq_boxedSysFixFin {π : Type*} :
    ∀ {n : ℕ} (H : Fin n → ModalExpr α (π ⊕ Fin n)) (envP : π → α) (i : Fin n),
      (solveBoxedExprFin H i).eval envP =
        boxedSysFixFin (fun u j => (H j).eval (Sum.elim envP u)) i
  | 0, _, _, i => Fin.elim0 i
  | n + 1, H, envP, i => by
    let elim0Expr : ModalExpr α (π ⊕ Fin n) :=
      .box ((H 0).subst (Sum.elim (fun p => .var (.inl p))
        (Fin.cons .top (fun j => .var (.inr j)))))
    let H' : Fin n → ModalExpr α (π ⊕ Fin n) := fun j =>
      (H j.succ).subst (Sum.elim (fun p => .var (.inl p))
        (Fin.cons elim0Expr (fun k => .var (.inr k))))
    have helim0 : ∀ v : Fin n → α,
        elim0Expr.eval (Sum.elim envP v) =
          □((H 0).eval (Sum.elim envP (Fin.cons ⊤ v))) := by
      intro v
      simp only [elim0Expr, eval_box, eval_subst]
      congr 2
      funext s
      cases s with
      | inl p => rfl
      | inr k => refine Fin.cases rfl (fun _ => rfl) k
    have hH' : (fun v j => (H' j).eval (Sum.elim envP v)) =
        (fun v j => (H j.succ).eval (Sum.elim envP
          (Fin.cons (□((H 0).eval (Sum.elim envP (Fin.cons ⊤ v)))) v))) := by
      funext v j
      simp only [H', eval_subst]
      congr 1
      funext s
      cases s with
      | inl p => rfl
      | inr k =>
        refine Fin.cases ?_ (fun _ => rfl) k
        exact helim0 v
    have hIH : ∀ j : Fin n, (solveBoxedExprFin H' j).eval envP =
        boxedSysFixFin (fun v k => (H k.succ).eval (Sum.elim envP
          (Fin.cons (□((H 0).eval (Sum.elim envP (Fin.cons ⊤ v)))) v))) j := by
      intro j
      rw [eval_solveBoxedExprFin_eq_boxedSysFixFin H' envP j, hH']
    refine Fin.cases ?_ ?_ i
    · change (elim0Expr.subst (Sum.elim (fun p => .var p) (solveBoxedExprFin H'))).eval envP =
        □((H 0).eval (Sum.elim envP (Fin.cons ⊤ (boxedSysFixFin _))))
      rw [eval_subst]
      have hsub :
          (fun s => (Sum.elim (fun p => .var (α := α) p) (solveBoxedExprFin H') s).eval envP) =
          Sum.elim envP (fun j => (solveBoxedExprFin H' j).eval envP) := by
        funext s; cases s <;> rfl
      rw [hsub, helim0]
      congr 2
      funext s
      cases s with
      | inl p => rfl
      | inr k => exact Fin.cases rfl (fun j => hIH j) k
    · intro j
      simpa [solveBoxedExprFin, boxedSysFixFin, elim0Expr, H'] using hIH j

/-- Soundness of syntactic boxed-system elimination: `solveBoxedExprFin H` evaluates to the
exact simultaneous fixed point of `u i = □(H i [p, u])` in every `ProvabilityAlgebra`. -/
theorem eval_solveBoxedExprFin {π : Type*} {n : ℕ}
    (H : Fin n → ModalExpr α (π ⊕ Fin n)) (envP : π → α) (i : Fin n) :
    (solveBoxedExprFin H i).eval envP =
      □((H i).eval (Sum.elim envP (fun j => (solveBoxedExprFin H j).eval envP))) := by
  have hH : BoxdotLipSys (fun (u : Fin n → α) (j : Fin n) => (H j).eval (Sum.elim envP u)) :=
    boxdotLipSys_iff.mpr fun j => eval_boxdotLipRight (H j) envP
  have hfix := boxedSysFixFin_eq hH i
  have heq : (fun j => (solveBoxedExprFin H j).eval envP) =
      boxedSysFixFin (fun u j => (H j).eval (Sum.elim envP u)) :=
    funext fun j => eval_solveBoxedExprFin_eq_boxedSysFixFin H envP j
  rw [eval_solveBoxedExprFin_eq_boxedSysFixFin H envP i, heq]
  exact hfix

/-! ### Maximal-Box Decomposition & Full Multi-Variable Sambin–De Jongh Theorem -/

/-- Index type of all maximal (outermost) `□`-subexpressions of a `ModalExpr`. -/
def BoxIdx {V : Type*} : ModalExpr α V → Type
  | .const _ => Empty
  | .var _ => Empty
  | .top => Empty
  | .bot => Empty
  | .compl e => BoxIdx e
  | .inf e₁ e₂ => BoxIdx e₁ ⊕ BoxIdx e₂
  | .sup e₁ e₂ => BoxIdx e₁ ⊕ BoxIdx e₂
  | .himp e₁ e₂ => BoxIdx e₁ ⊕ BoxIdx e₂
  | .box _ => Unit

/-- Every `ModalExpr` has finitely many maximal `□`-subexpressions. -/
instance instFintypeBoxIdx {V : Type*} : ∀ (e : ModalExpr α V), Fintype (BoxIdx e)
  | .const _ => inferInstanceAs (Fintype Empty)
  | .var _ => inferInstanceAs (Fintype Empty)
  | .top => inferInstanceAs (Fintype Empty)
  | .bot => inferInstanceAs (Fintype Empty)
  | .compl e => instFintypeBoxIdx e
  | .inf e₁ e₂ => @instFintypeSum _ _ (instFintypeBoxIdx e₁) (instFintypeBoxIdx e₂)
  | .sup e₁ e₂ => @instFintypeSum _ _ (instFintypeBoxIdx e₁) (instFintypeBoxIdx e₂)
  | .himp e₁ e₂ => @instFintypeSum _ _ (instFintypeBoxIdx e₁) (instFintypeBoxIdx e₂)
  | .box _ => inferInstanceAs (Fintype Unit)

/-- Extracts the formula inside each maximal `□`-subexpression of `e`. -/
def boxInner {V : Type*} : (e : ModalExpr α V) → BoxIdx e → ModalExpr α V
  | .const _, k => Empty.elim k
  | .var _, k => Empty.elim k
  | .top, k => Empty.elim k
  | .bot, k => Empty.elim k
  | .compl e, k => boxInner e k
  | .inf e₁ _, .inl k => boxInner e₁ k
  | .inf _ e₂, .inr k => boxInner e₂ k
  | .sup e₁ _, .inl k => boxInner e₁ k
  | .sup _ e₂, .inr k => boxInner e₂ k
  | .himp e₁ _, .inl k => boxInner e₁ k
  | .himp _ e₂, .inr k => boxInner e₂ k
  | .box inner, () => inner

/-- Pure-Heyting outer skeleton of a `GuardedRight` formula `e`, replacing each maximal `□`-node
with a fresh variable in `BoxIdx e`. -/
def skeleton {π ι : Type*} :
    (e : ModalExpr α (π ⊕ ι)) → GuardedRight e → ModalExpr α (π ⊕ BoxIdx e)
  | .const c, _ => .const c
  | .var (.inl p), _ => .var (.inl p)
  | .var (.inr _), h => False.elim h
  | .top, _ => .top
  | .bot, _ => .bot
  | .compl e, h => .compl (skeleton e h)
  | .inf e₁ e₂, h =>
      .inf ((skeleton e₁ h.1).mapVar (Sum.map id Sum.inl))
           ((skeleton e₂ h.2).mapVar (Sum.map id Sum.inr))
  | .sup e₁ e₂, h =>
      .sup ((skeleton e₁ h.1).mapVar (Sum.map id Sum.inl))
           ((skeleton e₂ h.2).mapVar (Sum.map id Sum.inr))
  | .himp e₁ e₂, h =>
      .himp ((skeleton e₁ h.1).mapVar (Sum.map id Sum.inl))
            ((skeleton e₂ h.2).mapVar (Sum.map id Sum.inr))
  | .box _, _ => .var (.inr ())

/-- Evaluating `skeleton e hg` at the boxed values of `boxInner e` recovers `e.eval` identically. -/
theorem eval_skeleton {π ι : Type*} (e : ModalExpr α (π ⊕ ι)) (hg : GuardedRight e)
    (envP : π → α) (envI : ι → α) :
    (skeleton e hg).eval
      (Sum.elim envP (fun k => □((boxInner e k).eval (Sum.elim envP envI)))) =
    e.eval (Sum.elim envP envI) := by
  induction e with
  | const _ => rfl
  | var v =>
    cases v with
    | inl _ => rfl
    | inr _ => exact False.elim hg
  | top => rfl
  | bot => rfl
  | compl _ ih =>
    simp only [skeleton, boxInner, eval_compl]
    exact congrArg (fun x : α => xᶜ) (ih hg)
  | inf e₁ e₂ ih₁ ih₂ =>
    simp only [skeleton, eval_inf, eval_mapVar]
    have h1 : (Sum.elim envP (fun k => □((boxInner (ModalExpr.inf e₁ e₂) k).eval
        (Sum.elim envP envI))) ∘ Sum.map id Sum.inl) =
        Sum.elim envP (fun k => □((boxInner e₁ k).eval (Sum.elim envP envI))) := by
      funext s; cases s <;> rfl
    have h2 : (Sum.elim envP (fun k => □((boxInner (ModalExpr.inf e₁ e₂) k).eval
        (Sum.elim envP envI))) ∘ Sum.map id Sum.inr) =
        Sum.elim envP (fun k => □((boxInner e₂ k).eval (Sum.elim envP envI))) := by
      funext s; cases s <;> rfl
    rw [h1, h2, ih₁ hg.1, ih₂ hg.2]
  | sup e₁ e₂ ih₁ ih₂ =>
    simp only [skeleton, eval_sup, eval_mapVar]
    have h1 : (Sum.elim envP (fun k => □((boxInner (ModalExpr.sup e₁ e₂) k).eval
        (Sum.elim envP envI))) ∘ Sum.map id Sum.inl) =
        Sum.elim envP (fun k => □((boxInner e₁ k).eval (Sum.elim envP envI))) := by
      funext s; cases s <;> rfl
    have h2 : (Sum.elim envP (fun k => □((boxInner (ModalExpr.sup e₁ e₂) k).eval
        (Sum.elim envP envI))) ∘ Sum.map id Sum.inr) =
        Sum.elim envP (fun k => □((boxInner e₂ k).eval (Sum.elim envP envI))) := by
      funext s; cases s <;> rfl
    rw [h1, h2, ih₁ hg.1, ih₂ hg.2]
  | himp e₁ e₂ ih₁ ih₂ =>
    simp only [skeleton, eval_himp, eval_mapVar]
    have h1 : (Sum.elim envP (fun k => □((boxInner (ModalExpr.himp e₁ e₂) k).eval
        (Sum.elim envP envI))) ∘ Sum.map id Sum.inl) =
        Sum.elim envP (fun k => □((boxInner e₁ k).eval (Sum.elim envP envI))) := by
      funext s; cases s <;> rfl
    have h2 : (Sum.elim envP (fun k => □((boxInner (ModalExpr.himp e₁ e₂) k).eval
        (Sum.elim envP envI))) ∘ Sum.map id Sum.inr) =
        Sum.elim envP (fun k => □((boxInner e₂ k).eval (Sum.elim envP envI))) := by
      funext s; cases s <;> rfl
    rw [h1, h2, ih₁ hg.1, ih₂ hg.2]
  | box _ _ => rfl

/-! ### Computable Box Indexing (`boxCount`, `boxIdxEquiv`, `finSigmaEquiv`) -/

/-- Exact number of maximal (outermost) `□`-subexpressions in a `ModalExpr`. -/
def boxCount {V : Type*} : ModalExpr α V → ℕ
  | .const _ => 0
  | .var _ => 0
  | .top => 0
  | .bot => 0
  | .compl e => boxCount e
  | .inf e₁ e₂ => boxCount e₁ + boxCount e₂
  | .sup e₁ e₂ => boxCount e₁ + boxCount e₂
  | .himp e₁ e₂ => boxCount e₁ + boxCount e₂
  | .box _ => 1

/-- Computable equivalence `Empty ≃ Fin 0` (avoids typeclass overhead during kernel reduction). -/
def emptyEquivFin0 : Empty ≃ Fin 0 where
  toFun := Empty.elim
  invFun := Fin.elim0
  left_inv x := Empty.elim x
  right_inv x := Fin.elim0 x

/-- Computable equivalence `Unit ≃ Fin 1`. -/
def unitEquivFin1 : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := Fin.ext (by omega)

/-- Fast kernel-reducible equivalence `Fin m ⊕ Fin n ≃ Fin (m + n)` (avoids `Fin.addCases`
overhead during `rfl` reduction). -/
def finAddEquiv (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin (m + n) where
  toFun
    | .inl ⟨i, hi⟩ => ⟨i, Nat.lt_add_right n hi⟩
    | .inr ⟨j, hj⟩ => ⟨m + j, Nat.add_lt_add_left hj m⟩
  invFun := fun ⟨k, hk⟩ =>
    if h : k < m then .inl ⟨k, h⟩ else .inr ⟨k - m, by omega⟩
  left_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr j =>
      have hnot : ¬ (m + j.val < m) := by omega
      simp [hnot]
  right_inv k := by
    by_cases h : k.val < m
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp
      omega

/-- Fast kernel-reducible `Fin.cons` replacement via direct `ℕ` pattern-matching. -/
def finConsFast {β : Type*} {n : ℕ} (a : β) (f : Fin n → β) : Fin (n + 1) → β
  | ⟨0, _⟩ => a
  | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem finConsFast_eq_cons {β : Type*} {n : ℕ} (a : β) (f : Fin n → β) :
    finConsFast a f = Fin.cons a f := by
  funext ⟨k, hk⟩
  cases k <;> rfl

/-- Computable equivalence `BoxIdx e ≃ Fin (boxCount e)` enumerating maximal `□`-subexpressions
left-to-right. -/
def boxIdxEquiv {V : Type*} : (e : ModalExpr α V) → BoxIdx e ≃ Fin (boxCount e)
  | .const _ => emptyEquivFin0
  | .var _ => emptyEquivFin0
  | .top => emptyEquivFin0
  | .bot => emptyEquivFin0
  | .compl e => boxIdxEquiv e
  | .inf e₁ e₂ =>
      (Equiv.sumCongr (boxIdxEquiv e₁) (boxIdxEquiv e₂)).trans (finAddEquiv _ _)
  | .sup e₁ e₂ =>
      (Equiv.sumCongr (boxIdxEquiv e₁) (boxIdxEquiv e₂)).trans (finAddEquiv _ _)
  | .himp e₁ e₂ =>
      (Equiv.sumCongr (boxIdxEquiv e₁) (boxIdxEquiv e₂)).trans (finAddEquiv _ _)
  | .box _ => unitEquivFin1

/-- Fast recursive sum of a `Fin n → ℕ` tuple (reduces directly in the kernel without
`Finset` / `Multiset` quotients). -/
def finSum : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, k => k 0 + finSum (fun j => k j.succ)

/-- Computable flattening equivalence `((i : Fin n) × Fin (k i)) ≃ Fin (finSum k)`. -/
def finSigmaEquiv : ∀ {n : ℕ} (k : Fin n → ℕ), ((i : Fin n) × Fin (k i)) ≃ Fin (finSum k)
  | 0, _ =>
    { toFun := fun ⟨i, _⟩ => Fin.elim0 i
      invFun := Fin.elim0
      left_inv := fun ⟨i, _⟩ => Fin.elim0 i
      right_inv := fun i => Fin.elim0 i }
  | _ + 1, k =>
    let headTail :
        ((i : Fin (_ + 1)) × Fin (k i)) ≃ Fin (k 0) ⊕ ((j : Fin _) × Fin (k j.succ)) :=
      { toFun := fun ⟨⟨i, hi⟩, a⟩ =>
          match i, hi, a with
          | 0, _, a => Sum.inl a
          | j + 1, hj, a => Sum.inr ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, a⟩
        invFun := Sum.elim (fun a => ⟨0, a⟩) (fun ⟨j, b⟩ => ⟨j.succ, b⟩)
        left_inv := fun ⟨⟨i, hi⟩, a⟩ => by
          cases i <;> rfl
        right_inv := fun s => by
          cases s with
          | inl _ => rfl
          | inr _ => rfl }
    headTail.trans
      ((Equiv.sumCongr (Equiv.refl _) (finSigmaEquiv (fun j => k j.succ))).trans
        (finAddEquiv _ _))

/-- Computable enumeration of all maximal `□`-subexpressions across a `Fin n`-indexed system. -/
def finBoxEquiv {π : Type*} {n : ℕ} (E : Fin n → ModalExpr α (π ⊕ Fin n)) :
    ((i : Fin n) × BoxIdx (E i)) ≃ Fin (finSum (fun i => boxCount (E i))) :=
  (Equiv.sigmaCongrRight fun i => boxIdxEquiv (E i)).trans
    (finSigmaEquiv (fun i => boxCount (E i)))

/-- Computable enumeration of maximal `□`-subexpressions for a single-variable (`Unit`-indexed)
equation. -/
def unitBoxEquiv {π : Type*} (e : ModalExpr α (π ⊕ Unit)) :
    ((_ : Unit) × BoxIdx e) ≃ Fin (boxCount e) :=
  { toFun := fun ⟨_, b⟩ => boxIdxEquiv e b
    invFun := fun k => ⟨(), (boxIdxEquiv e).symm k⟩
    left_inv := fun ⟨_, b⟩ => by simp
    right_inv := fun k => by simp }

/-! ### Generic Computable Sambin–De Jongh Core & `Fin`-Indexed Solver -/

/-- Generic computable Sambin–De Jongh driver parameterized by any boxed-system solver `solver`
and any box-enumeration equivalence `eqv : ((i : ι) × BoxIdx (E i)) ≃ Fin m`. -/
def sambinDeJonghCore {π ι : Type*} {m : ℕ}
    (solver : (Fin m → ModalExpr α (π ⊕ Fin m)) → (Fin m → ModalExpr α π))
    (E : ι → ModalExpr α (π ⊕ ι)) (hE : ∀ i, GuardedRight (E i))
    (eqv : ((i : ι) × BoxIdx (E i)) ≃ Fin m) :
    ι → ModalExpr α π :=
  let κ := (i : ι) × BoxIdx (E i)
  let G : ι → ModalExpr α (π ⊕ κ) := fun i =>
    (skeleton (E i) (hE i)).mapVar (Sum.map id (Sigma.mk i))
  let H : κ → ModalExpr α (π ⊕ κ) := fun k =>
    (boxInner (E k.1) k.2).subst (Sum.elim (fun p => .var (.inl p)) G)
  let Hfin : Fin m → ModalExpr α (π ⊕ Fin m) := fun j =>
    (H (eqv.symm j)).mapVar (Sum.map id eqv)
  let Ufin : Fin m → ModalExpr α π := solver Hfin
  let U : κ → ModalExpr α π := fun k => Ufin (eqv k)
  fun i => (G i).subst (Sum.elim (fun p => .var p) U)

/-- Soundness of `sambinDeJonghCore` for *any* sound boxed-system solver `solver` and *any*
box-enumeration equivalence `eqv`. -/
theorem eval_sambinDeJonghCore {π ι : Type*} {m : ℕ}
    (solver : (Fin m → ModalExpr α (π ⊕ Fin m)) → (Fin m → ModalExpr α π))
    (E : ι → ModalExpr α (π ⊕ ι)) (hE : ∀ i, GuardedRight (E i))
    (eqv : ((i : ι) × BoxIdx (E i)) ≃ Fin m)
    (envP : π → α)
    (hsolver : ∀ (Hfin : Fin m → ModalExpr α (π ⊕ Fin m)) (j : Fin m),
      (solver Hfin j).eval envP =
        □((Hfin j).eval (Sum.elim envP (fun k => (solver Hfin k).eval envP))))
    (i : ι) :
    (sambinDeJonghCore solver E hE eqv i).eval envP =
      (E i).eval (Sum.elim envP (fun j => (sambinDeJonghCore solver E hE eqv j).eval envP)) := by
  let κ := (i : ι) × BoxIdx (E i)
  let G : ι → ModalExpr α (π ⊕ κ) := fun i =>
    (skeleton (E i) (hE i)).mapVar (Sum.map id (Sigma.mk i))
  let H : κ → ModalExpr α (π ⊕ κ) := fun k =>
    (boxInner (E k.1) k.2).subst (Sum.elim (fun p => .var (.inl p)) G)
  let Hfin : Fin m → ModalExpr α (π ⊕ Fin m) := fun j =>
    (H (eqv.symm j)).mapVar (Sum.map id eqv)
  let Ufin : Fin m → ModalExpr α π := solver Hfin
  let U : κ → ModalExpr α π := fun k => Ufin (eqv k)
  let X : ι → α := fun j => (sambinDeJonghCore solver E hE eqv j).eval envP
  have hX_def : ∀ j, X j = (G j).eval (Sum.elim envP (fun k => (U k).eval envP)) := by
    intro j
    change ((G j).subst (Sum.elim (fun p => .var p) U)).eval envP = _
    rw [eval_subst]
    congr 1
    funext s; cases s <;> rfl
  have hU_eq : ∀ k : κ,
      (U k).eval envP = □((boxInner (E k.1) k.2).eval (Sum.elim envP X)) := by
    intro k
    have hfin := hsolver Hfin (eqv k)
    change (Ufin (eqv k)).eval envP = _
    rw [hfin]
    simp only [Hfin, eqv.symm_apply_apply, eval_mapVar]
    have hcomp : (Sum.elim envP (fun j => (Ufin j).eval envP) ∘ Sum.map id eqv) =
        Sum.elim envP (fun k' => (U k').eval envP) := by
      funext s; cases s <;> rfl
    rw [hcomp]
    simp only [H, eval_subst]
    congr 2
    funext s
    cases s with
    | inl p => rfl
    | inr j => exact (hX_def j).symm
  calc
    (sambinDeJonghCore solver E hE eqv i).eval envP = X i := rfl
    _ = (G i).eval (Sum.elim envP (fun k => (U k).eval envP)) := hX_def i
    _ = (skeleton (E i) (hE i)).eval
          (Sum.elim envP (fun b => (U ⟨i, b⟩).eval envP)) := by
      simp only [G, eval_mapVar]
      congr 1
      funext s; cases s <;> rfl
    _ = (skeleton (E i) (hE i)).eval
          (Sum.elim envP (fun b => □((boxInner (E i) b).eval (Sum.elim envP X)))) := by
      congr 1
      funext s
      cases s with
      | inl p => rfl
      | inr b => exact hU_eq ⟨i, b⟩
    _ = (E i).eval (Sum.elim envP X) := eval_skeleton (E i) (hE i) envP X

/-- Computable Sambin–De Jongh solver given an explicit box-enumeration equivalence `eqv`. -/
def sambinDeJonghWithEquiv {π ι : Type*} {m : ℕ}
    (E : ι → ModalExpr α (π ⊕ ι)) (hE : ∀ i, GuardedRight (E i))
    (eqv : ((i : ι) × BoxIdx (E i)) ≃ Fin m) :
    ι → ModalExpr α π :=
  sambinDeJonghCore solveBoxedExprFin E hE eqv

theorem eval_sambinDeJonghWithEquiv {π ι : Type*} {m : ℕ}
    (E : ι → ModalExpr α (π ⊕ ι)) (hE : ∀ i, GuardedRight (E i))
    (eqv : ((i : ι) × BoxIdx (E i)) ≃ Fin m) (envP : π → α) (i : ι) :
    (sambinDeJonghWithEquiv E hE eqv i).eval envP =
      (E i).eval (Sum.elim envP (fun j => (sambinDeJonghWithEquiv E hE eqv j).eval envP)) :=
  eval_sambinDeJonghCore solveBoxedExprFin E hE eqv envP
    (fun Hfin j => eval_solveBoxedExprFin Hfin envP j) i

theorem sambinDeJonghWithEquiv_unique {π ι : Type*} [Finite ι] {m : ℕ}
    (E : ι → ModalExpr α (π ⊕ ι)) (hE : ∀ i, GuardedRight (E i))
    (eqv : ((i : ι) × BoxIdx (E i)) ≃ Fin m) (envP : π → α) {y : ι → α}
    (hy : ∀ i, y i = (E i).eval (Sum.elim envP y)) :
    ∀ i, y i = (sambinDeJonghWithEquiv E hE eqv i).eval envP := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hmod : ModalizedSys (fun (x : ι → α) (i : ι) => (E i).eval (Sum.elim envP x)) :=
    modalizedSys_iff.mpr fun i => eval_modalizedRight_of_guarded (hE i) envP
  have huniq := modalizedSys_unique_fix hmod
    (funext fun i => (hy i).symm)
    (funext fun i => (eval_sambinDeJonghWithEquiv E hE eqv envP i).symm)
  intro i
  exact congrFun huniq i

/-- **Box-Order Independence**: Any two elimination orders `eqv₁, eqv₂` produce formulas that
evaluate identically in every Heyting `ProvabilityAlgebra`. -/
theorem eval_sambinDeJonghWithEquiv_indep {π ι : Type*} [Finite ι] {m₁ m₂ : ℕ}
    (E : ι → ModalExpr α (π ⊕ ι)) (hE : ∀ i, GuardedRight (E i))
    (eqv₁ : ((i : ι) × BoxIdx (E i)) ≃ Fin m₁)
    (eqv₂ : ((i : ι) × BoxIdx (E i)) ≃ Fin m₂)
    (envP : π → α) (i : ι) :
    (sambinDeJonghWithEquiv E hE eqv₁ i).eval envP =
      (sambinDeJonghWithEquiv E hE eqv₂ i).eval envP :=
  sambinDeJonghWithEquiv_unique E hE eqv₂ envP
    (fun j => eval_sambinDeJonghWithEquiv E hE eqv₁ envP j) i

/-- **Computable `Fin`-Indexed Multi-Variable Sambin–De Jongh–Smoryński Solver**:
Given any `n`-equation guarded system `E : Fin n → ModalExpr α (π ⊕ Fin n)`, constructively
computes explicit parameter-only fixed-point formulas `Fin n → ModalExpr α π` without
classical choice or `Fintype.equivFin`. -/
def sambinDeJonghFin {π : Type*} {n : ℕ}
    (E : Fin n → ModalExpr α (π ⊕ Fin n)) (hE : ∀ i, GuardedRight (E i)) :
    Fin n → ModalExpr α π :=
  sambinDeJonghWithEquiv E hE (finBoxEquiv E)

theorem eval_sambinDeJonghFin {π : Type*} {n : ℕ}
    (E : Fin n → ModalExpr α (π ⊕ Fin n)) (hE : ∀ i, GuardedRight (E i))
    (envP : π → α) (i : Fin n) :
    (sambinDeJonghFin E hE i).eval envP =
      (E i).eval (Sum.elim envP (fun j => (sambinDeJonghFin E hE j).eval envP)) :=
  eval_sambinDeJonghWithEquiv E hE (finBoxEquiv E) envP i

theorem sambinDeJonghFin_unique {π : Type*} {n : ℕ}
    (E : Fin n → ModalExpr α (π ⊕ Fin n)) (hE : ∀ i, GuardedRight (E i))
    (envP : π → α) {y : Fin n → α}
    (hy : ∀ i, y i = (E i).eval (Sum.elim envP y)) :
    ∀ i, y i = (sambinDeJonghFin E hE i).eval envP :=
  sambinDeJonghWithEquiv_unique E hE (finBoxEquiv E) envP hy

/-- **Explicit Formula Construction for Multi-Variable Sambin–De Jongh–Smoryński**
(over an arbitrary `Fintype ι`): delegates directly to `sambinDeJonghWithEquiv`. -/
noncomputable def sambinDeJonghMulti {π ι : Type*} [Fintype ι]
    (E : ι → ModalExpr α (π ⊕ ι)) (hE : ∀ i, GuardedRight (E i)) :
    ι → ModalExpr α π :=
  sambinDeJonghWithEquiv E hE (Fintype.equivFin ((i : ι) × BoxIdx (E i)))

/-- **Full Multi-Variable Sambin–De Jongh–Smoryński Existence Theorem** (over any Heyting
`ProvabilityAlgebra`, simultaneously proving both intuitionistic `iGL` and classical `GL`). -/
theorem eval_sambinDeJonghMulti {π ι : Type*} [Fintype ι]
    (E : ι → ModalExpr α (π ⊕ ι)) (hE : ∀ i, GuardedRight (E i))
    (envP : π → α) (i : ι) :
    (sambinDeJonghMulti E hE i).eval envP =
      (E i).eval (Sum.elim envP (fun j => (sambinDeJonghMulti E hE j).eval envP)) :=
  eval_sambinDeJonghWithEquiv E hE (Fintype.equivFin ((i : ι) × BoxIdx (E i))) envP i

/-- **Uniqueness for Multi-Variable Sambin–De Jongh–Smoryński**. -/
theorem sambinDeJonghMulti_unique {π ι : Type*} [Fintype ι]
    (E : ι → ModalExpr α (π ⊕ ι)) (hE : ∀ i, GuardedRight (E i))
    (envP : π → α) {y : ι → α}
    (hy : ∀ i, y i = (E i).eval (Sum.elim envP y)) :
    ∀ i, y i = (sambinDeJonghMulti E hE i).eval envP :=
  sambinDeJonghWithEquiv_unique E hE (Fintype.equivFin ((i : ι) × BoxIdx (E i))) envP hy

/-- **Computable Single-Variable Arbitrary-Nesting Sambin–De Jongh Theorem**:
Any formula `e : ModalExpr α (π ⊕ Unit)` guarded in `Unit` (with arbitrarily many nested or
parallel `□`-occurrences!) has a **computably constructed** parameter-only formula
`sambinDeJonghSingle e he` evaluating to its unique fixed point in every `ProvabilityAlgebra`. -/
def sambinDeJonghSingle {π : Type*}
    (e : ModalExpr α (π ⊕ Unit)) (he : GuardedRight e) : ModalExpr α π :=
  sambinDeJonghWithEquiv (fun _ : Unit => e) (fun _ => he) (unitBoxEquiv e) ()

theorem eval_sambinDeJonghSingle {π : Type*}
    (e : ModalExpr α (π ⊕ Unit)) (he : GuardedRight e) (envP : π → α) :
    (sambinDeJonghSingle e he).eval envP =
      e.eval (Sum.elim envP (fun _ => (sambinDeJonghSingle e he).eval envP)) :=
  eval_sambinDeJonghWithEquiv (fun _ : Unit => e) (fun _ => he) (unitBoxEquiv e) envP ()

theorem sambinDeJonghSingle_unique {π : Type*}
    (e : ModalExpr α (π ⊕ Unit)) (he : GuardedRight e) (envP : π → α) {y : α}
    (hy : y = e.eval (Sum.elim envP (fun _ => y))) :
    y = (sambinDeJonghSingle e he).eval envP :=
  sambinDeJonghWithEquiv_unique (fun _ : Unit => e) (fun _ => he) (unitBoxEquiv e) envP
    (y := fun _ => y) (fun _ => hy) ()

end ModalExpr

/-! ### Multi-Box Non-Trivial Benchmark: `x = (□x)ᶜ ⊓ □(xᶜ)` -/

/-- A 2-box fixed-point equation `x = (□x)ᶜ ⊓ □(xᶜ)` whose unique fixed point is NOT `F(⊤)`
(`⊥`), nor `F(⊥)` (`(□⊥)ᶜ`), but `(□⊥)ᶜ ⊓ □((□⊥)ᶜᶜ)` — proving genuine 2-box elimination! -/
theorem twoBox_benchmark_unique :
    ∃! x : α, x = (□x)ᶜ ⊓ □(xᶜ) := by
  let e : ModalExpr α (Empty ⊕ Unit) :=
    .inf (.compl (.box (.var (.inr ())))) (.box (.compl (.var (.inr ()))))
  have he : ModalExpr.GuardedRight e := ⟨trivial, trivial⟩
  refine ⟨(ModalExpr.sambinDeJonghSingle e he).eval Empty.elim, ?_, ?_⟩
  · simpa [e] using ModalExpr.eval_sambinDeJonghSingle e he Empty.elim
  · intro y hy
    exact ModalExpr.sambinDeJonghSingle_unique e he Empty.elim (by simpa [e] using hy)

/-- Closed-form solution of `x = (□x)ᶜ ⊓ □(xᶜ)` in any Heyting `ProvabilityAlgebra`:
`x = (□⊥)ᶜ ⊓ □((□⊥)ᶜᶜ)` (which simplifies to `{1}` in `NatKripke`!). -/
theorem twoBox_benchmark_closedForm {x : α} (hx : x = (□x)ᶜ ⊓ □(xᶜ)) :
    x = (□⊥)ᶜ ⊓ □((□⊥)ᶜᶜ) := by
  have h1 : □x = □⊥ := by
    have hfix : □x = □((□x)ᶜ ⊓ □(xᶜ)) := congrArg box hx
    have h2 : □(xᶜ) = □((□x)ᶜᶜ) := by
      have hcomp : □(xᶜ) = □(((□x)ᶜ ⊓ □(xᶜ))ᶜ) := congrArg (fun z => □(zᶜ)) hx
      have hlip : BoxdotLip (fun u : α => ((□x)ᶜ ⊓ u)ᶜ) :=
        boxdotLip_of_nonExpansive (nonExpansive_comp nonExpansive_compl
          (nonExpansive_inf (nonExpansive_const _) nonExpansive_id))
      simpa using eq_box_top_of_eq_box_comp_boxdotLip hlip hcomp
    rw [h2] at hfix
    have hlip1 : BoxdotLip (fun u : α => uᶜ ⊓ □(uᶜᶜ)) := by
      intro a b
      have hc : ⊡(a ⇔ b) ≤ aᶜ ⇔ bᶜ := (boxdot_le_self _).trans (biHimp_compl _ _)
      have hcc : ⊡(a ⇔ b) ≤ □(aᶜᶜ) ⇔ □(bᶜᶜ) :=
        calc
          ⊡(a ⇔ b) ≤ □(a ⇔ b) := boxdot_le_box _
          _ ≤ □(aᶜᶜ ⇔ bᶜᶜ) := box_mono ((biHimp_compl a b).trans (biHimp_compl _ _))
          _ ≤ □(aᶜᶜ) ⇔ □(bᶜᶜ) := box_biHimp _ _
      exact (le_inf hc hcc).trans (biHimp_inf_biHimp _ _ _ _)
    simpa [compl_top, bot_inf_eq] using eq_box_top_of_eq_box_comp_boxdotLip hlip1 hfix
  have h2 : □(xᶜ) = □((□⊥)ᶜᶜ) := by
    have hcomp : □(xᶜ) = □(((□⊥)ᶜ ⊓ □(xᶜ))ᶜ) := by
      rw [← h1]; exact congrArg (fun z => □(zᶜ)) hx
    have hlip : BoxdotLip (fun u : α => ((□⊥)ᶜ ⊓ u)ᶜ) :=
      boxdotLip_of_nonExpansive (nonExpansive_comp nonExpansive_compl
        (nonExpansive_inf (nonExpansive_const _) nonExpansive_id))
    simpa using eq_box_top_of_eq_box_comp_boxdotLip hlip hcomp
  rw [hx, h1, h2]

end Rati.Modal.ProvabilityAlgebra

