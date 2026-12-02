/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.IntensionalBoundedLob
import Rati.Modal.Semantics

/-!
# Lindenbaum–Tarski Quotient Bridge (`Intensional → ProvabilityAlgebra`)

This module bridges the **unquotiented intensional resource-bounded world**
(`Rati.Modal.IntensionalBoundedLob`) and the **quotiented algebraic provability world**
(`Rati.Modal.ProvabilityAlgebra`, `Rati.Modal.Semantics`).

## Main definitions & results

1. **Unbounded Union `ProvU` & Lindenbaum–Tarski Quotient (`Lindenbaum Form`)**:
   * For any `IntensionalBoundedSystem Form`, `ProvU φ := ∃ k, Prov k φ` is the unbounded
     provability predicate, and `provEquiv φ ψ := ProvU (φ ⟶ ψ) ∧ ProvU (ψ ⟶ φ)` is a `Setoid`.
   * The quotient `Lindenbaum Form := Quotient (provSetoid Form)` is canonically a `PartialOrder`.
2. **Heyting & Provability Algebra Recovery (`HeytingHilbertSystem`, `GLHilbertSystem`)**:
   * Extending `IntensionalBoundedSystem` with intuitionistic connectives (`and`, `or`)
     yields `HeytingAlgebra (Lindenbaum Form)`.
   * Adding an unbounded provability modality `ubox` satisfying necessitation, K, and Löb yields a
     full `ProvabilityAlgebra (Lindenbaum Form)`—making every theorem in `ProvabilityAlgebra`,
     `FixedPoint`, and `MultiFixedPoint` immediately applicable to the syntactic quotient.
   * When bounded provability implies unbounded provability (`□⟨k⟩ φ ⟶ □φ`), the quotient embeds
     bounded boxes monotonically beneath the algebraic box (`⟦□⟨k⟩ φ⟧ ≤ □⟦φ⟧`).
3. **Concrete Full Unquotiented Hilbert System (`FullSynForm`, `FullSynProof`)**:
   * Instantiates `IntensionalBoundedSystem`, `HeytingHilbertSystem`, and `GLHilbertSystem`.
   * Proves universal soundness (`FullSynProof.sound`) in **every** `ProvabilityAlgebra α`,
     consistency (`FullSynProof.consistent`), and the **Universal Property** of the Lindenbaum
     algebra: every valuation `v : ℕ → α` factors through a `ProvabilityHom` (`lindenbaumEvalHom`).
4. **Quotient Collapse Theorem (`quotient_collapses_proof_cost`)**:
   * Proves rigorously that before quotienting, `.top` has proof cost `1` while the tautology
     `.imp (.atom 0) (.atom 0)` has **exact minimum proof cost `5`**,
     yet in `Lindenbaum FullSynForm` they collapse to the exact same element
     (`⟦.top⟧ = ⟦.imp (.atom 0) (.atom 0)⟧` and `□⟦.top⟧ = □⟦.imp (.atom 0) (.atom 0)⟧ = ⊤`).
-/

namespace Rati.Modal.QuotientBridge

open Rati.Modal
open Rati.Modal.ProvabilityAlgebra
open Rati.Modal.Intensional
open Rati.Modal.Intensional.IntensionalBoundedSystem
open Rati.Modal.Semantics
open scoped Provability
open scoped IntensionalLob

/-! ### 1. Unbounded Union `ProvU` and Provable-Equivalence `Setoid` -/

/-- Unbounded provability in any `IntensionalBoundedSystem`: provable at *some* finite cost. -/
def ProvU {Form : Type*} [IntensionalBoundedSystem Form] (φ : Form) : Prop :=
  ∃ k : ℕ, Prov k φ

namespace ProvU

variable {Form : Type*} [IntensionalBoundedSystem Form]

theorem of_prov {k : ℕ} {φ : Form} (h : Prov k φ) : ProvU φ := ⟨k, h⟩

theorem mp {φ ψ : Form} (h1 : ProvU (φ ⟶ ψ)) (h2 : ProvU φ) : ProvU ψ := by
  rcases h1 with ⟨k₁, h1⟩
  rcases h2 with ⟨k₂, h2⟩
  exact ⟨_, prov_mp h1 h2⟩

theorem kAx (φ ψ : Form) : ProvU (φ ⟶ (ψ ⟶ φ)) :=
  ⟨_, prov_kAx φ ψ⟩

theorem sAx (φ ψ χ : Form) :
    ProvU ((φ ⟶ (ψ ⟶ χ)) ⟶ ((φ ⟶ ψ) ⟶ (φ ⟶ χ))) :=
  ⟨_, prov_sAx φ ψ χ⟩

theorem id (φ : Form) : ProvU (φ ⟶ φ) :=
  ⟨_, prov_id φ⟩

theorem comp {φ ψ χ : Form} (h1 : ProvU (φ ⟶ ψ)) (h2 : ProvU (ψ ⟶ χ)) :
    ProvU (φ ⟶ χ) := by
  rcases h1 with ⟨k₁, h1⟩
  rcases h2 with ⟨k₂, h2⟩
  exact ⟨_, prov_comp h2 h1⟩

/-- B-combinator in `ProvU`: `(ψ ⟶ χ) ⟶ ((φ ⟶ ψ) ⟶ (φ ⟶ χ))`. -/
theorem bAx (φ ψ χ : Form) :
    ProvU ((ψ ⟶ χ) ⟶ ((φ ⟶ ψ) ⟶ (φ ⟶ χ))) :=
  comp (kAx (ψ ⟶ χ) φ) (sAx φ ψ χ)

/-- Post-composition lifting: from `ψ ⟶ χ`, derive `(φ ⟶ ψ) ⟶ (φ ⟶ χ)`. -/
theorem imp_right (φ : Form) {ψ χ : Form} (h : ProvU (ψ ⟶ χ)) :
    ProvU ((φ ⟶ ψ) ⟶ (φ ⟶ χ)) :=
  mp (bAx φ ψ χ) h

/-- Pre-composition lifting: from `φ' ⟶ φ`, derive `(φ ⟶ ψ) ⟶ (φ' ⟶ ψ)`. -/
theorem imp_left {φ' φ : Form} (ψ : Form) (h : ProvU (φ' ⟶ φ)) :
    ProvU ((φ ⟶ ψ) ⟶ (φ' ⟶ ψ)) := by
  have h1 : ProvU ((φ ⟶ ψ) ⟶ (φ' ⟶ (φ ⟶ ψ))) := kAx (φ ⟶ ψ) φ'
  have h2 : ProvU ((φ ⟶ ψ) ⟶ (φ' ⟶ φ)) := mp (kAx (φ' ⟶ φ) (φ ⟶ ψ)) h
  have h3 : ProvU (((φ ⟶ ψ) ⟶ (φ' ⟶ (φ ⟶ ψ))) ⟶
      (((φ ⟶ ψ) ⟶ (φ' ⟶ φ)) ⟶ ((φ ⟶ ψ) ⟶ (φ' ⟶ ψ)))) := by
    have hs := sAx φ' φ ψ
    have hstep := imp_right (φ ⟶ ψ) hs
    exact comp hstep (sAx (φ ⟶ ψ) (φ' ⟶ φ) (φ' ⟶ ψ))
  exact mp (mp h3 h1) h2

/-- Contravariant/covariant congruence of `⟶` under `ProvU`. -/
theorem imp_mono {φ₁ φ₂ ψ₁ ψ₂ : Form}
    (hφ : ProvU (φ₂ ⟶ φ₁)) (hψ : ProvU (ψ₁ ⟶ ψ₂)) :
    ProvU ((φ₁ ⟶ ψ₁) ⟶ (φ₂ ⟶ ψ₂)) :=
  comp (imp_left ψ₁ hφ) (imp_right φ₂ hψ)

end ProvU

/-- Provable equivalence in an `IntensionalBoundedSystem`. -/
def provEquiv {Form : Type*} [IntensionalBoundedSystem Form] (φ ψ : Form) : Prop :=
  ProvU (φ ⟶ ψ) ∧ ProvU (ψ ⟶ φ)

/-- The Lindenbaum–Tarski `Setoid` of provably equivalent formulas. -/
def provSetoid (Form : Type*) [IntensionalBoundedSystem Form] : Setoid Form where
  r := provEquiv
  iseqv :=
    { refl := fun φ => ⟨ProvU.id φ, ProvU.id φ⟩
      symm := fun ⟨h1, h2⟩ => ⟨h2, h1⟩
      trans := fun ⟨h12, h21⟩ ⟨h23, h32⟩ => ⟨ProvU.comp h12 h23, ProvU.comp h32 h21⟩ }

/-- The **Lindenbaum–Tarski Quotient** of an unquotiented `IntensionalBoundedSystem`. -/
abbrev Lindenbaum (Form : Type*) [IntensionalBoundedSystem Form] : Type _ :=
  Quotient (provSetoid Form)

namespace Lindenbaum

variable {Form : Type*} [IntensionalBoundedSystem Form]

/-- Quotient class of a syntactic formula `φ`. -/
def mk (φ : Form) : Lindenbaum Form := Quotient.mk (provSetoid Form) φ

theorem mk_eq_mk_iff {φ ψ : Form} :
    mk φ = mk ψ ↔ ProvU (φ ⟶ ψ) ∧ ProvU (ψ ⟶ φ) :=
  Quotient.eq (r := provSetoid Form)

/-- Canonical entailment preorder/partial order on `Lindenbaum Form`:
`mk φ ≤ mk ψ ↔ ProvU (φ ⟶ ψ)`. -/
def le (a b : Lindenbaum Form) : Prop :=
  Quotient.liftOn₂ a b (fun φ ψ => ProvU (φ ⟶ ψ)) (by
    intro φ₁ ψ₁ φ₂ ψ₂ ⟨h12, h21⟩ ⟨k12, k21⟩
    exact propext ⟨fun h => ProvU.comp h21 (ProvU.comp h k12),
      fun h => ProvU.comp h12 (ProvU.comp h k21)⟩)

instance : PartialOrder (Lindenbaum Form) where
  le := Lindenbaum.le
  le_refl a := Quotient.inductionOn a fun φ => ProvU.id φ
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h1 h2 => ProvU.comp h1 h2
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h1 h2 =>
    Quotient.sound ⟨h1, h2⟩

theorem mk_le_mk_iff {φ ψ : Form} : mk φ ≤ mk ψ ↔ ProvU (φ ⟶ ψ) := Iff.rfl

end Lindenbaum

/-! ### 2. Intuitionistic Heyting & GL Hilbert Systems → `ProvabilityAlgebra` -/

/-- An `IntensionalBoundedSystem` equipped with intuitionistic conjunction and disjunction whose
unbounded provability predicate `ProvU` satisfies the standard Heyting Hilbert axioms. -/
class HeytingHilbertSystem (Form : Type*) extends IntensionalBoundedSystem Form where
  /-- Syntactic conjunction `φ ∧ ψ`. -/
  and : Form → Form → Form
  /-- Syntactic disjunction `φ ∨ ψ`. -/
  or : Form → Form → Form
  /-- `⊢ ⊤`. -/
  provU_top : ProvU (Form := Form) top
  /-- `⊢ ⊥ ⟶ φ`. -/
  provU_bot_elim : ∀ φ : Form, ProvU (bot ⟶ φ)
  /-- `⊢ (φ ∧ ψ) ⟶ φ`. -/
  provU_and_left : ∀ φ ψ : Form, ProvU (and φ ψ ⟶ φ)
  /-- `⊢ (φ ∧ ψ) ⟶ ψ`. -/
  provU_and_right : ∀ φ ψ : Form, ProvU (and φ ψ ⟶ ψ)
  /-- `⊢ φ ⟶ (ψ ⟶ (φ ∧ ψ))`. -/
  provU_and_intro : ∀ φ ψ : Form, ProvU (φ ⟶ (ψ ⟶ and φ ψ))
  /-- `⊢ φ ⟶ (φ ∨ ψ)`. -/
  provU_or_left : ∀ φ ψ : Form, ProvU (φ ⟶ or φ ψ)
  /-- `⊢ ψ ⟶ (φ ∨ ψ)`. -/
  provU_or_right : ∀ φ ψ : Form, ProvU (ψ ⟶ or φ ψ)
  /-- `⊢ (φ ⟶ χ) ⟶ ((ψ ⟶ χ) ⟶ ((φ ∨ ψ) ⟶ χ))`. -/
  provU_or_elim : ∀ φ ψ χ : Form,
    ProvU ((φ ⟶ χ) ⟶ ((ψ ⟶ χ) ⟶ (or φ ψ ⟶ χ)))

namespace HeytingHilbertSystem

variable {Form : Type*} [HeytingHilbertSystem Form]

theorem provU_to_top (φ : Form) : ProvU (φ ⟶ top) :=
  ProvU.mp (ProvU.kAx top φ) provU_top

/-- Currying equivalence in `ProvU`: `⊢ (φ ∧ ψ) ⟶ χ` iff `⊢ φ ⟶ (ψ ⟶ χ)`. -/
theorem provU_curry {φ ψ χ : Form} :
    ProvU (and φ ψ ⟶ χ) ↔ ProvU (φ ⟶ (ψ ⟶ χ)) := by
  constructor
  · intro h
    exact ProvU.comp (provU_and_intro φ ψ) (ProvU.imp_right ψ h)
  · intro h
    have h1 : ProvU (and φ ψ ⟶ (ψ ⟶ χ)) := ProvU.comp (provU_and_left φ ψ) h
    exact ProvU.mp (ProvU.mp (ProvU.sAx (and φ ψ) ψ χ) h1) (provU_and_right φ ψ)

theorem provU_le_and {φ ψ χ : Form} (h1 : ProvU (φ ⟶ ψ)) (h2 : ProvU (φ ⟶ χ)) :
    ProvU (φ ⟶ and ψ χ) := by
  have hstep : ProvU (φ ⟶ (χ ⟶ and ψ χ)) := ProvU.comp h1 (provU_and_intro ψ χ)
  exact ProvU.mp (ProvU.mp (ProvU.sAx φ χ (and ψ χ)) hstep) h2

theorem provU_or_le {φ ψ χ : Form} (h1 : ProvU (φ ⟶ χ)) (h2 : ProvU (ψ ⟶ χ)) :
    ProvU (or φ ψ ⟶ χ) :=
  ProvU.mp (ProvU.mp (provU_or_elim φ ψ χ) h1) h2

theorem provU_and_mono {φ₁ φ₂ ψ₁ ψ₂ : Form}
    (hφ : ProvU (φ₁ ⟶ φ₂)) (hψ : ProvU (ψ₁ ⟶ ψ₂)) :
    ProvU (and φ₁ ψ₁ ⟶ and φ₂ ψ₂) :=
  provU_le_and (ProvU.comp (provU_and_left φ₁ ψ₁) hφ) (ProvU.comp (provU_and_right φ₁ ψ₁) hψ)

theorem provU_or_mono {φ₁ φ₂ ψ₁ ψ₂ : Form}
    (hφ : ProvU (φ₁ ⟶ φ₂)) (hψ : ProvU (ψ₁ ⟶ ψ₂)) :
    ProvU (or φ₁ ψ₁ ⟶ or φ₂ ψ₂) :=
  provU_or_le (ProvU.comp hφ (provU_or_left φ₂ ψ₂)) (ProvU.comp hψ (provU_or_right φ₂ ψ₂))

end HeytingHilbertSystem

namespace Lindenbaum

section Heyting

variable {Form : Type*} [HeytingHilbertSystem Form]

open HeytingHilbertSystem

/-- Quotient conjunction on `Lindenbaum Form`. -/
def qInf (a b : Lindenbaum Form) : Lindenbaum Form :=
  Quotient.liftOn₂ a b (fun φ ψ => mk (and φ ψ)) (by
    intro φ₁ ψ₁ φ₂ ψ₂ ⟨h12, h21⟩ ⟨k12, k21⟩
    exact Quotient.sound ⟨provU_and_mono h12 k12, provU_and_mono h21 k21⟩)

/-- Quotient disjunction on `Lindenbaum Form`. -/
def qSup (a b : Lindenbaum Form) : Lindenbaum Form :=
  Quotient.liftOn₂ a b (fun φ ψ => mk (or φ ψ)) (by
    intro φ₁ ψ₁ φ₂ ψ₂ ⟨h12, h21⟩ ⟨k12, k21⟩
    exact Quotient.sound ⟨provU_or_mono h12 k12, provU_or_mono h21 k21⟩)

/-- Quotient implication on `Lindenbaum Form`. -/
def qHimp (a b : Lindenbaum Form) : Lindenbaum Form :=
  Quotient.liftOn₂ a b (fun φ ψ => mk (φ ⟶ ψ)) (by
    intro φ₁ ψ₁ φ₂ ψ₂ ⟨h12, h21⟩ ⟨k12, k21⟩
    exact Quotient.sound ⟨ProvU.imp_mono h21 k12, ProvU.imp_mono h12 k21⟩)

/-- **Lindenbaum–Tarski Theorem (Heyting level)**:
The quotient of any `HeytingHilbertSystem` by unbounded provable equivalence is a
`HeytingAlgebra`! -/
instance : HeytingAlgebra (Lindenbaum Form) where
  le := Lindenbaum.le
  le_refl := le_refl
  le_trans := @le_trans (Lindenbaum Form) _
  le_antisymm := @le_antisymm (Lindenbaum Form) _
  sup := qSup
  le_sup_left a b := Quotient.inductionOn₂ a b fun φ ψ => provU_or_left φ ψ
  le_sup_right a b := Quotient.inductionOn₂ a b fun φ ψ => provU_or_right φ ψ
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ h1 h2 => provU_or_le h1 h2
  inf := qInf
  inf_le_left a b := Quotient.inductionOn₂ a b fun φ ψ => provU_and_left φ ψ
  inf_le_right a b := Quotient.inductionOn₂ a b fun φ ψ => provU_and_right φ ψ
  le_inf a b c := Quotient.inductionOn₃ a b c fun _ _ _ h1 h2 => provU_le_and h1 h2
  top := mk top
  le_top a := Quotient.inductionOn a fun φ => provU_to_top φ
  bot := mk bot
  bot_le a := Quotient.inductionOn a fun φ => provU_bot_elim φ
  himp := qHimp
  le_himp_iff a b c := Quotient.inductionOn₃ a b c fun _ _ _ => provU_curry.symm
  compl a := qHimp a (mk bot)
  himp_bot _ := rfl

theorem mk_top_eq_top : (mk (Form := Form) top) = ⊤ := rfl
theorem mk_bot_eq_bot : (mk (Form := Form) bot) = ⊥ := rfl
theorem mk_and (φ ψ : Form) : mk (and φ ψ) = mk φ ⊓ mk ψ := rfl
theorem mk_or (φ ψ : Form) : mk (or φ ψ) = mk φ ⊔ mk ψ := rfl
theorem mk_imp (φ ψ : Form) : mk (φ ⟶ ψ) = mk φ ⇨ mk ψ := rfl

/-- Provable formulas collapse to `⊤` in the Lindenbaum–Tarski quotient. -/
theorem mk_eq_top_iff {φ : Form} : mk φ = ⊤ ↔ ProvU φ := by
  rw [eq_top_iff]
  change ProvU (top ⟶ φ) ↔ ProvU φ
  exact ⟨fun h => ProvU.mp h provU_top, fun h => ProvU.mp (ProvU.kAx φ top) h⟩

end Heyting

end Lindenbaum

/-- A `HeytingHilbertSystem` equipped with an unbounded provability modality `ubox` satisfying
Necessitation, Distribution (K), and Löb's axiom in `ProvU`. -/
class GLHilbertSystem (Form : Type*) extends HeytingHilbertSystem Form where
  /-- Syntactic unbounded provability modality `□φ`. -/
  ubox : Form → Form
  /-- Unbounded necessitation: `⊢ φ ⇒ ⊢ □φ`. -/
  provU_ubox_nec : ∀ {φ : Form}, ProvU φ → ProvU (ubox φ)
  /-- Unbounded Axiom K: `⊢ □(φ ⟶ ψ) ⟶ (□φ ⟶ □ψ)`. -/
  provU_ubox_k : ∀ φ ψ : Form, ProvU (ubox (φ ⟶ ψ) ⟶ (ubox φ ⟶ ubox ψ))
  /-- Unbounded Löb's Axiom: `⊢ □(□φ ⟶ φ) ⟶ □φ`. -/
  provU_ubox_lob : ∀ φ : Form, ProvU (ubox (ubox φ ⟶ φ) ⟶ ubox φ)

namespace GLHilbertSystem

variable {Form : Type*} [GLHilbertSystem Form]

theorem provU_ubox_mono {φ ψ : Form} (h : ProvU (φ ⟶ ψ)) :
    ProvU (ubox φ ⟶ ubox ψ) :=
  ProvU.mp (provU_ubox_k φ ψ) (provU_ubox_nec h)

theorem provU_ubox_and_intro (φ ψ : Form) :
    ProvU (HeytingHilbertSystem.and (ubox φ) (ubox ψ) ⟶ ubox (HeytingHilbertSystem.and φ ψ)) := by
  have h1 : ProvU (ubox φ ⟶ ubox (ψ ⟶ HeytingHilbertSystem.and φ ψ)) :=
    provU_ubox_mono (HeytingHilbertSystem.provU_and_intro φ ψ)
  have h2 : ProvU (ubox φ ⟶ (ubox ψ ⟶ ubox (HeytingHilbertSystem.and φ ψ))) :=
    ProvU.comp h1 (provU_ubox_k ψ (HeytingHilbertSystem.and φ ψ))
  exact HeytingHilbertSystem.provU_curry.mpr h2

end GLHilbertSystem

namespace Lindenbaum

section GL

variable {Form : Type*} [GLHilbertSystem Form]

open HeytingHilbertSystem GLHilbertSystem

/-- Quotient unbounded provability box on `Lindenbaum Form`. -/
def qBox (a : Lindenbaum Form) : Lindenbaum Form :=
  Quotient.liftOn a (fun φ => mk (ubox φ)) (by
    intro φ ψ ⟨h12, h21⟩
    exact Quotient.sound ⟨provU_ubox_mono h12, provU_ubox_mono h21⟩)

/-- **Lindenbaum–Tarski Theorem (Provability Algebra / `iGL` level)**:
The quotient of any `GLHilbertSystem` by unbounded provable equivalence is a full
`ProvabilityAlgebra`! Consequently, all algebraic theorems (`godel_second_incompleteness`,
`lob`, `sambinDeJonghFin`, `multiTargetBot_all_achieve_target`, etc.) immediately apply to
`Lindenbaum Form`. -/
instance : ProvabilityAlgebra (Lindenbaum Form) where
  box := qBox
  box_top := by
    rw [eq_top_iff]
    exact ProvU.mp (ProvU.kAx (ubox top) top) (provU_ubox_nec provU_top)
  box_inf a b := Quotient.inductionOn₂ a b fun φ ψ => by
    apply le_antisymm
    · exact le_inf (provU_ubox_mono (provU_and_left φ ψ))
        (provU_ubox_mono (provU_and_right φ ψ))
    · exact provU_ubox_and_intro φ ψ
  box_lob a := Quotient.inductionOn a fun φ => provU_ubox_lob φ

theorem mk_ubox (φ : Form) : mk (ubox φ) = □(mk φ) := rfl

/-- **Bounded-to-Unbounded Bridge**: Whenever a system proves `□⟨k⟩ φ ⟶ □φ`, the bounded box
embeds below the quotient `ProvabilityAlgebra` box `□⟦φ⟧`. -/
theorem mk_box_le_ubox (k : ℕ) (φ : Form) (h : ProvU (□⟨k⟩ φ ⟶ ubox φ)) :
    mk (□⟨k⟩ φ) ≤ □(mk φ) := h

/-- Any formula provable at *any* finite budget `k` becomes `⊤` (with `□⟦φ⟧ = ⊤`) in the
Lindenbaum–Tarski quotient. -/
theorem mk_of_prov_eq_top {k : ℕ} {φ : Form} (h : Prov k φ) :
    mk φ = ⊤ ∧ □(mk φ) = ⊤ := by
  have htop : mk φ = ⊤ := mk_eq_top_iff.mpr (ProvU.of_prov h)
  exact ⟨htop, by rw [htop, box_top]⟩

end GL

end Lindenbaum

/-! ### 3. Concrete Full Unquotiented Hilbert System (`FullSynForm`, `FullSynProof`) -/

/-- Concrete unquotiented propositional + bounded/unbounded provability syntax. -/
inductive FullSynForm : Type
  | atom : ℕ → FullSynForm
  | top  : FullSynForm
  | bot  : FullSynForm
  | imp  : FullSynForm → FullSynForm → FullSynForm
  | and  : FullSynForm → FullSynForm → FullSynForm
  | or   : FullSynForm → FullSynForm → FullSynForm
  | box  : ℕ → FullSynForm → FullSynForm
  | ubox : FullSynForm → FullSynForm
deriving DecidableEq, Repr

/-- Concrete resource-graded Hilbert proof system for `FullSynForm` extending `SynProof` with
intuitionistic conjunction/disjunction and unbounded GL provability (`ubox`). -/
inductive FullSynProof : ℕ → FullSynForm → Prop
  | topAx : FullSynProof 1 .top
  | botElim (φ : FullSynForm) : FullSynProof 1 (.imp .bot φ)
  | kAx (φ ψ : FullSynForm) : FullSynProof 1 (.imp φ (.imp ψ φ))
  | sAx (φ ψ χ : FullSynForm) :
      FullSynProof 1 (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | andLeft (φ ψ : FullSynForm) : FullSynProof 1 (.imp (.and φ ψ) φ)
  | andRight (φ ψ : FullSynForm) : FullSynProof 1 (.imp (.and φ ψ) ψ)
  | andIntro (φ ψ : FullSynForm) : FullSynProof 1 (.imp φ (.imp ψ (.and φ ψ)))
  | orLeft (φ ψ : FullSynForm) : FullSynProof 1 (.imp φ (.or φ ψ))
  | orRight (φ ψ : FullSynForm) : FullSynProof 1 (.imp ψ (.or φ ψ))
  | orElim (φ ψ χ : FullSynForm) :
      FullSynProof 1 (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  | boxMono {m n : ℕ} (φ : FullSynForm) (h : m ≤ n) :
      FullSynProof 1 (.imp (.box m φ) (.box n φ))
  | boxMp (m n : ℕ) (φ ψ : FullSynForm) :
      FullSynProof 1 (.imp (.box m (.imp φ ψ)) (.imp (.box n φ) (.box (m + n + 1) ψ)))
  | boxFour (k : ℕ) (φ : FullSynForm) :
      FullSynProof 1 (.imp (.box k φ) (.box (k + 1) (.box k φ)))
  | uboxK (φ ψ : FullSynForm) :
      FullSynProof 1 (.imp (.ubox (.imp φ ψ)) (.imp (.ubox φ) (.ubox ψ)))
  | uboxLob (φ : FullSynForm) :
      FullSynProof 1 (.imp (.ubox (.imp (.ubox φ) φ)) (.ubox φ))
  | boxToUbox (k : ℕ) (φ : FullSynForm) :
      FullSynProof 1 (.imp (.box k φ) (.ubox φ))
  | mp {k₁ k₂ : ℕ} {φ ψ : FullSynForm} :
      FullSynProof k₁ (.imp φ ψ) → FullSynProof k₂ φ → FullSynProof (k₁ + k₂ + 1) ψ
  | nec {k : ℕ} {φ : FullSynForm} :
      FullSynProof k φ → FullSynProof (k + 1) (.box k φ)
  | uboxNec {k : ℕ} {φ : FullSynForm} :
      FullSynProof k φ → FullSynProof (k + 1) (.ubox φ)
  | mono {k₁ k₂ : ℕ} {φ : FullSynForm} :
      k₁ ≤ k₂ → FullSynProof k₁ φ → FullSynProof k₂ φ

instance : IntensionalBoundedSystem FullSynForm where
  imp := FullSynForm.imp
  top := FullSynForm.top
  bot := FullSynForm.bot
  box := FullSynForm.box
  Prov := FullSynProof
  mpCost := 1
  verif k := k + 1
  kAxCost := 1
  sAxCost := 1
  monoCost _ _ := 1
  boxMpCost _ _ := 1
  boxFourCost _ := 1
  prov_mono h hp := FullSynProof.mono h hp
  prov_mp h1 h2 := FullSynProof.mp h1 h2
  prov_kAx := FullSynProof.kAx
  prov_sAx := FullSynProof.sAx
  prov_nec h := FullSynProof.nec h
  prov_box_mono φ h := FullSynProof.boxMono φ h
  prov_box_mp := FullSynProof.boxMp
  prov_box_four := FullSynProof.boxFour

instance : HeytingHilbertSystem FullSynForm where
  and := FullSynForm.and
  or := FullSynForm.or
  provU_top := ⟨1, FullSynProof.topAx⟩
  provU_bot_elim φ := ⟨1, FullSynProof.botElim φ⟩
  provU_and_left φ ψ := ⟨1, FullSynProof.andLeft φ ψ⟩
  provU_and_right φ ψ := ⟨1, FullSynProof.andRight φ ψ⟩
  provU_and_intro φ ψ := ⟨1, FullSynProof.andIntro φ ψ⟩
  provU_or_left φ ψ := ⟨1, FullSynProof.orLeft φ ψ⟩
  provU_or_right φ ψ := ⟨1, FullSynProof.orRight φ ψ⟩
  provU_or_elim φ ψ χ := ⟨1, FullSynProof.orElim φ ψ χ⟩

instance : GLHilbertSystem FullSynForm where
  ubox := FullSynForm.ubox
  provU_ubox_nec := fun ⟨k, h⟩ => ⟨k + 1, FullSynProof.uboxNec h⟩
  provU_ubox_k φ ψ := ⟨1, FullSynProof.uboxK φ ψ⟩
  provU_ubox_lob φ := ⟨1, FullSynProof.uboxLob φ⟩

/-! ### 4. Universal Soundness, Consistency, and the Universal Property of `Lindenbaum` -/

/-- Interpret `FullSynForm` into **any** `ProvabilityAlgebra α` given an atom valuation `v`.
Both bounded `box k` and unbounded `ubox` interpret as the algebraic box `□`. -/
def FullSynForm.evalAlg {α : Type*} [ProvabilityAlgebra α] (v : ℕ → α) : FullSynForm → α
  | .atom i => v i
  | .top => ⊤
  | .bot => ⊥
  | .imp φ ψ => φ.evalAlg v ⇨ ψ.evalAlg v
  | .and φ ψ => φ.evalAlg v ⊓ ψ.evalAlg v
  | .or φ ψ => φ.evalAlg v ⊔ ψ.evalAlg v
  | .box _ φ => □(φ.evalAlg v)
  | .ubox φ => □(φ.evalAlg v)

/-- **Universal Algebraic Soundness**: Every formula provable in `FullSynProof` at any cost
evaluates to `⊤` in **every** `ProvabilityAlgebra α` under every valuation `v`! -/
theorem FullSynProof.sound {α : Type*} [ProvabilityAlgebra α] (v : ℕ → α)
    {k : ℕ} {φ : FullSynForm} (hp : FullSynProof k φ) :
    φ.evalAlg v = ⊤ := by
  induction hp with
  | topAx => rfl
  | botElim φ =>
    simp [FullSynForm.evalAlg]
  | kAx φ ψ =>
    simp only [FullSynForm.evalAlg, eq_top_iff, le_himp_iff, top_inf_eq]
    exact inf_le_left
  | sAx φ ψ χ =>
    simp only [FullSynForm.evalAlg, eq_top_iff, le_himp_iff, top_inf_eq]
    have h1 : (φ.evalAlg v ⇨ (ψ.evalAlg v ⇨ χ.evalAlg v)) ⊓
        (φ.evalAlg v ⇨ ψ.evalAlg v) ⊓ φ.evalAlg v ≤ ψ.evalAlg v ⇨ χ.evalAlg v := by
      calc (φ.evalAlg v ⇨ (ψ.evalAlg v ⇨ χ.evalAlg v)) ⊓
            (φ.evalAlg v ⇨ ψ.evalAlg v) ⊓ φ.evalAlg v
          ≤ (φ.evalAlg v ⇨ (ψ.evalAlg v ⇨ χ.evalAlg v)) ⊓ φ.evalAlg v :=
            inf_le_inf_right _ inf_le_left
        _ ≤ ψ.evalAlg v ⇨ χ.evalAlg v := himp_inf_le
    have h2 : (φ.evalAlg v ⇨ (ψ.evalAlg v ⇨ χ.evalAlg v)) ⊓
        (φ.evalAlg v ⇨ ψ.evalAlg v) ⊓ φ.evalAlg v ≤ ψ.evalAlg v := by
      calc (φ.evalAlg v ⇨ (ψ.evalAlg v ⇨ χ.evalAlg v)) ⊓
            (φ.evalAlg v ⇨ ψ.evalAlg v) ⊓ φ.evalAlg v
          ≤ (φ.evalAlg v ⇨ ψ.evalAlg v) ⊓ φ.evalAlg v :=
            inf_le_inf_right _ inf_le_right
        _ ≤ ψ.evalAlg v := himp_inf_le
    exact (le_inf h1 h2).trans himp_inf_le
  | andLeft φ ψ =>
    simp only [FullSynForm.evalAlg, eq_top_iff, le_himp_iff, top_inf_eq]
    exact inf_le_left
  | andRight φ ψ =>
    simp only [FullSynForm.evalAlg, eq_top_iff, le_himp_iff, top_inf_eq]
    exact inf_le_right
  | andIntro φ ψ =>
    simp only [FullSynForm.evalAlg, eq_top_iff, le_himp_iff, top_inf_eq]
    exact le_rfl
  | orLeft φ ψ =>
    simp only [FullSynForm.evalAlg, eq_top_iff, le_himp_iff, top_inf_eq]
    exact le_sup_left
  | orRight φ ψ =>
    simp only [FullSynForm.evalAlg, eq_top_iff, le_himp_iff, top_inf_eq]
    exact le_sup_right
  | orElim φ ψ χ =>
    simp only [FullSynForm.evalAlg, eq_top_iff, le_himp_iff, top_inf_eq]
    rw [inf_sup_left]
    refine sup_le ?_ ?_
    · calc (φ.evalAlg v ⇨ χ.evalAlg v) ⊓ (ψ.evalAlg v ⇨ χ.evalAlg v) ⊓ φ.evalAlg v
          ≤ (φ.evalAlg v ⇨ χ.evalAlg v) ⊓ φ.evalAlg v := inf_le_inf_right _ inf_le_left
        _ ≤ χ.evalAlg v := himp_inf_le
    · calc (φ.evalAlg v ⇨ χ.evalAlg v) ⊓ (ψ.evalAlg v ⇨ χ.evalAlg v) ⊓ ψ.evalAlg v
          ≤ (ψ.evalAlg v ⇨ χ.evalAlg v) ⊓ ψ.evalAlg v := inf_le_inf_right _ inf_le_right
        _ ≤ χ.evalAlg v := himp_inf_le
  | boxMono φ _ =>
    simp [FullSynForm.evalAlg]
  | boxMp _ _ φ ψ =>
    simp only [FullSynForm.evalAlg, eq_top_iff, le_himp_iff, top_inf_eq]
    exact le_himp_iff.mp (box_himp (φ.evalAlg v) (ψ.evalAlg v))
  | boxFour _ φ =>
    simp only [FullSynForm.evalAlg, eq_top_iff, le_himp_iff, top_inf_eq]
    exact box_box (φ.evalAlg v)
  | uboxK φ ψ =>
    simp only [FullSynForm.evalAlg, eq_top_iff, le_himp_iff, top_inf_eq]
    exact le_himp_iff.mp (box_himp (φ.evalAlg v) (ψ.evalAlg v))
  | uboxLob φ =>
    simp only [FullSynForm.evalAlg, eq_top_iff, le_himp_iff, top_inf_eq]
    exact box_lob (φ.evalAlg v)
  | boxToUbox _ φ =>
    simp [FullSynForm.evalAlg]
  | mp _ _ ih1 ih2 =>
    simp only [FullSynForm.evalAlg] at ih1
    rw [ih2, top_himp] at ih1
    exact ih1
  | nec _ ih =>
    simp only [FullSynForm.evalAlg]
    rw [ih, box_top]
  | uboxNec _ ih =>
    simp only [FullSynForm.evalAlg]
    rw [ih, box_top]
  | mono _ _ ih => exact ih

/-- `FullSynProof` is consistent: `⊥` is unprovable at every cost `k`. -/
theorem FullSynProof.consistent (k : ℕ) : ¬ FullSynProof k .bot := by
  intro hp
  have h := FullSynProof.sound (α := NatKripke) (fun _ => ⊥) hp
  change (⊥ : NatKripke) = ⊤ at h
  have h0 : (0 : ℕ) ∈ (⊥ : NatKripke).toSet := by
    rw [h]; trivial
  exact h0

/-- No bare propositional atom is provable in `FullSynProof` at any cost. -/
theorem FullSynProof.not_atom (k i : ℕ) : ¬ FullSynProof k (.atom i) := by
  intro hp
  have h := FullSynProof.sound (α := NatKripke) (fun _ => ⊥) hp
  change (⊥ : NatKripke) = ⊤ at h
  have h0 : (0 : ℕ) ∈ (⊥ : NatKripke).toSet := by
    rw [h]; trivial
  exact h0

/-- **Universal Property of the Lindenbaum–Tarski Provability Algebra**:
Every valuation `v : ℕ → α` into any `ProvabilityAlgebra α` extends canonically to a
`ProvabilityHom (Lindenbaum FullSynForm) α`! -/
def lindenbaumEvalHom {α : Type*} [ProvabilityAlgebra α] (v : ℕ → α) :
    ProvabilityHom (Lindenbaum FullSynForm) α where
  toFun a := Quotient.liftOn a (fun φ => φ.evalAlg v) (by
    intro φ ψ ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩
    have s1 := FullSynProof.sound v h1
    have s2 := FullSynProof.sound v h2
    change φ.evalAlg v ⇨ ψ.evalAlg v = ⊤ at s1
    change ψ.evalAlg v ⇨ φ.evalAlg v = ⊤ at s2
    exact le_antisymm (himp_eq_top_iff.mp s1) (himp_eq_top_iff.mp s2))
  map_top := rfl
  map_bot := rfl
  map_inf a b := Quotient.inductionOn₂ a b fun _ _ => rfl
  map_sup a b := Quotient.inductionOn₂ a b fun _ _ => rfl
  map_himp a b := Quotient.inductionOn₂ a b fun _ _ => rfl
  map_compl a := Quotient.inductionOn a fun φ => himp_bot (φ.evalAlg v)
  map_box a := Quotient.inductionOn a fun _ => rfl

@[simp]
theorem lindenbaumEvalHom_mk {α : Type*} [ProvabilityAlgebra α] (v : ℕ → α) (φ : FullSynForm) :
    lindenbaumEvalHom v (Lindenbaum.mk φ) = φ.evalAlg v := rfl

/-! ### 5. Exact Minimum Proof Cost & The Quotient Collapse Theorem -/

/-- Every proof in `FullSynProof` has cost at least `1`. -/
theorem FullSynProof.pos {k : ℕ} {φ : FullSynForm} (hp : FullSynProof k φ) : 1 ≤ k := by
  induction hp with
  | mp _ _ _ _ => omega
  | nec _ _ => omega
  | uboxNec _ _ => omega
  | mono h _ ih => omega
  | _ => exact le_rfl

/-- No conjunction `φ ∧ ψ` has a `FullSynProof` of cost `≤ 2` (since no axiom has top-level `and`,
`nec`/`uboxNec` introduce boxes, and `mp` has cost `≥ 3`). -/
theorem FullSynProof.not_and_le_two {k : ℕ} {φ ψ : FullSynForm} (hk : k ≤ 2) :
    ¬ FullSynProof k (.and φ ψ) := by
  intro hp
  generalize hform : FullSynForm.and φ ψ = f at hp
  induction hp generalizing φ ψ with
  | mp h1 h2 _ _ =>
    have p1 := h1.pos
    have p2 := h2.pos
    omega
  | mono h _ ih => exact ih (h.trans hk) hform
  | _ => cases hform

/-- Structural classification of cost `≤ 2` proofs of `A ⟶ (atom i ⟶ atom i)`. -/
theorem FullSynProof.imp_atom_imp_self_le_two {k i : ℕ} {A : FullSynForm}
    (hk : k ≤ 2) (hp : FullSynProof k (.imp A (.imp (.atom i) (.atom i)))) :
    A = .atom i ∨ A = .bot ∨
      (∃ ψ, A = .and (.imp (.atom i) (.atom i)) ψ) ∨
      (∃ φ, A = .and φ (.imp (.atom i) (.atom i))) := by
  generalize hform : FullSynForm.imp A (.imp (.atom i) (.atom i)) = f at hp
  induction hp generalizing A i with
  | botElim _ =>
    cases hform
    exact Or.inr (Or.inl rfl)
  | kAx _ _ =>
    cases hform
    exact Or.inl rfl
  | andLeft _ ψ =>
    cases hform
    exact Or.inr (Or.inr (Or.inl ⟨ψ, rfl⟩))
  | andRight φ _ =>
    cases hform
    exact Or.inr (Or.inr (Or.inr ⟨φ, rfl⟩))
  | mp h1 h2 _ _ =>
    have p1 := h1.pos
    have p2 := h2.pos
    omega
  | mono h _ ih => exact ih (h.trans hk) hform
  | _ => cases hform

/-- **Sharp Intensional Lower Bound in `FullSynProof`**:
`atom i ⟶ atom i` has NO proof of cost `< 5`, even with full intuitionistic connectives and
unbounded Löb axioms present! -/
theorem FullSynProof.not_atom_imp_self_lt_five {k i : ℕ} (hk : k < 5) :
    ¬ FullSynProof k (.imp (.atom i) (.atom i)) := by
  intro hp
  generalize hform : FullSynForm.imp (.atom i) (.atom i) = f at hp
  induction hp generalizing i with
  | @mp k₁ k₂ A _ h1 h2 _ _ =>
    subst hform
    have p1 := h1.pos
    have p2 := h2.pos
    have hk1 : k₁ ≤ 2 := by omega
    have hk2 : k₂ ≤ 2 := by omega
    rcases FullSynProof.imp_atom_imp_self_le_two hk1 h1 with
      rfl | rfl | ⟨ψ, rfl⟩ | ⟨φ, rfl⟩
    · exact FullSynProof.not_atom k₂ i h2
    · exact FullSynProof.consistent k₂ h2
    · exact FullSynProof.not_and_le_two hk2 h2
    · exact FullSynProof.not_and_le_two hk2 h2
  | mono h _ ih =>
    exact ih (Nat.lt_of_le_of_lt h hk) hform
  | _ => cases hform

/-- `atom i ⟶ atom i` has an exact cost-`5` proof via `S K K`. -/
theorem FullSynProof.atom_imp_self_five (i : ℕ) :
    FullSynProof 5 (.imp (.atom i) (.atom i)) :=
  prov_id (FullSynForm.atom i)

/-- **The Quotient Collapse Theorem**:
Demonstrates side-by-side the exact mathematical trade-off between unquotiented intensional
provability and the Lindenbaum–Tarski `ProvabilityAlgebra` quotient:

1. **Before quotienting (`FullSynProof`)**: `.top` is provable at cost `1`, whereas the
   logically equivalent tautology `atom 0 ⟶ atom 0` has **exact minimum proof cost `5`**
   (unprovable at every budget `k < 5`).
2. **After quotienting (`Lindenbaum FullSynForm`)**: the two formulas collapse to the exact same
   element `⟦.top⟧ = ⟦.imp (.atom 0) (.atom 0)⟧ = ⊤`, and their provability boxes likewise collapse
   `□⟦.top⟧ = □⟦.imp (.atom 0) (.atom 0)⟧ = ⊤`! -/
theorem quotient_collapses_proof_cost :
    FullSynProof 1 .top ∧
    FullSynProof 5 (.imp (.atom 0) (.atom 0)) ∧
    (∀ k < 5, ¬ FullSynProof k (.imp (.atom 0) (.atom 0))) ∧
    Lindenbaum.mk FullSynForm.top = Lindenbaum.mk (.imp (.atom 0) (.atom 0)) ∧
    □(Lindenbaum.mk FullSynForm.top) = □(Lindenbaum.mk (.imp (.atom 0) (.atom 0))) := by
  have heq : Lindenbaum.mk FullSynForm.top =
      Lindenbaum.mk (FullSynForm.imp (.atom 0) (.atom 0)) := by
    have h1 : Lindenbaum.mk FullSynForm.top = ⊤ := rfl
    have h2 : Lindenbaum.mk (FullSynForm.imp (.atom 0) (.atom 0)) = ⊤ :=
      Lindenbaum.mk_eq_top_iff.mpr ⟨5, FullSynProof.atom_imp_self_five 0⟩
    rw [h1, h2]
  exact ⟨FullSynProof.topAx,
    FullSynProof.atom_imp_self_five 0,
    fun _ hk => FullSynProof.not_atom_imp_self_lt_five hk,
    heq,
    congrArg ProvabilityAlgebra.box heq⟩

end Rati.Modal.QuotientBridge
