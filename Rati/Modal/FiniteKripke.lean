/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.BoolosNormalForm

/-!
# Computable Finite Kripke Frames & Automatic `GL` Countermodel Refutations

Any finite irreflexive transitive directed graph (`FinKripkeFrame n`) is automatically
converse-well-founded (`WellFounded (fun y x => F.rel x y = true)`), hence canonically generates
a **computable finite `ProvabilityAlgebra`** (`FinKripkeProp F`) with `DecidableEq`!

Unlike `FinCofin` (which decides closed/letterless `GL` formulas), `FinKripkeProp F` supports
**arbitrary free propositional variables** and enables one-line `decide` countermodel refutations
of non-theorems in `GL` and modal agent theory.

## Main definitions & results

1. **Computable Finite Irreflexive Transitive Frames (`FinKripkeFrame n`)**:
   * `FinKripkeFrame.wf`: Automatic converse-well-foundedness proved by strict decrease of
     out-degree (`outDeg y < outDeg x` whenever `F.rel x y = true`).
   * `FinKripkeFrame.toKripkeFrame`: Embedding into general `KripkeFrame (Fin n)`.
2. **Computable Finite Provability Algebra (`FinKripkeProp F`)**:
   * `DecidableEq`, `HeytingAlgebra`, and `ProvabilityAlgebra (FinKripkeProp F)` with computable
     box `(□p).val x := Finset.univ.all (fun y => !F.rel x y || p.val y)`.
   * Canonical `ProvabilityHom` isomorphism `FinKripkeProp.toKripkeProp`.
3. **Finite Chain Frames (`chainFrame n`)**:
   * Exact depth characterization: `boxPow (α := FinKripkeProp (chainFrame n)) k = ⊤ ↔ n ≤ k`.
4. **Automatic `decide` Countermodel Refutations for Open `GL` Formulas**:
   * `gl_not_reflexive`: `¬ ∀ α p, □p ≤ p` (1-world frame, `decide`).
   * `gl_not_serial`: `¬ ∀ α, □⊥ = ⊥` (1-world frame, `decide`).
   * `gl_not_box_box_le_box`: `¬ ∀ α p, □(□p) ≤ □p` (2-world chain, `decide`).
   * `gl_not_weak_lob`: `¬ ∀ α p q, □(□p ⇨ q) ≤ □q` (3-world chain, `decide`).
   * `gl_not_box_sup_distrib`: `¬ ∀ α p q, □(p ⊔ q) ≤ □p ⊔ □q` (3-world fork, `decide`).
   * `gl_not_peirce_box`: `¬ ∀ α p, (□p ⇨ p) ≤ p` (2-world chain, `decide`).
-/

namespace Rati.Modal.FiniteKripke

open Rati.Modal
open Rati.Modal.ProvabilityAlgebra
open Rati.Modal.Semantics
open Rati.Modal.Boolos
open scoped Provability

/-! ### 1. Finite Irreflexive Transitive Frames (`FinKripkeFrame n`) -/

/-- A computable finite irreflexive transitive Kripke frame on `Fin n`. -/
structure FinKripkeFrame (n : ℕ) where
  /-- Decidable accessibility relation `x R y`. -/
  rel : Fin n → Fin n → Bool
  /-- Irreflexivity: no world sees itself (`¬ x R x`). -/
  irrefl : ∀ x : Fin n, rel x x = false
  /-- Transitivity: `x R y → y R z → x R z`. -/
  trans : ∀ x y z : Fin n, rel x y = true → rel y z = true → rel x z = true

namespace FinKripkeFrame

variable {n : ℕ} (F : FinKripkeFrame n)

/-- Out-neighborhood of world `x`: `{y | x R y}`. -/
def outSet (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun y => F.rel x y = true)

/-- Out-degree of world `x`. -/
def outDeg (x : Fin n) : ℕ :=
  (F.outSet x).card

/-- Every accessibility step `x R y` strictly decreases out-degree (`outDeg y < outDeg x`). -/
theorem outDeg_lt_of_rel {x y : Fin n} (hxy : F.rel x y = true) :
    F.outDeg y < F.outDeg x := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact F.trans x y z hxy hz
  · intro heq
    have hy_in_x : y ∈ F.outSet x := by
      simp [outSet, hxy]
    rw [← heq] at hy_in_x
    simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy_in_x
    rw [F.irrefl y] at hy_in_x
    cases hy_in_x

/-- **Automatic Converse-Well-Foundedness**:
Every finite irreflexive transitive frame is converse-well-founded! -/
theorem wf : WellFounded (fun y x : Fin n => F.rel x y = true) := by
  refine Subrelation.wf (r := InvImage (· < ·) F.outDeg) ?_ (InvImage.wf F.outDeg wellFounded_lt)
  intro y x hxy
  exact F.outDeg_lt_of_rel hxy

/-- Every `FinKripkeFrame n` induces a `KripkeFrame (Fin n)` with converse relation
`R u w ↔ F.rel w u = true`. -/
instance toKripkeFrame : KripkeFrame (Fin n) (fun u w => F.rel w u = true) where
  trans hxy hyz := F.trans _ _ _ hyz hxy
  wf := F.wf

end FinKripkeFrame

/-! ### 2. Computable Finite `ProvabilityAlgebra` (`FinKripkeProp F`) -/

/-- Computable proposition on a finite Kripke frame `F : FinKripkeFrame n`. -/
structure FinKripkeProp {n : ℕ} (F : FinKripkeFrame n) where
  /-- Truth value at each world `x : Fin n`. -/
  val : Fin n → Bool
deriving DecidableEq

namespace FinKripkeProp

variable {n : ℕ} {F : FinKripkeFrame n}

@[ext]
theorem ext {p q : FinKripkeProp F} (h : ∀ x : Fin n, p.val x = q.val x) : p = q := by
  cases p; cases q; congr; exact funext h

/-- Computable provability box on `FinKripkeProp F`: `x ⊨ □p ↔ ∀ y, x R y → y ⊨ p`. -/
def fkBox (p : FinKripkeProp F) : FinKripkeProp F :=
  ⟨fun x => decide (∀ y : Fin n, F.rel x y = true → p.val y = true)⟩

theorem fkBox_val_eq_true (p : FinKripkeProp F) (x : Fin n) :
    (fkBox p).val x = true ↔ ∀ y : Fin n, F.rel x y = true → p.val y = true := by
  simp [fkBox]

/-- Computable `HeytingAlgebra` (in fact Boolean algebra) on `FinKripkeProp F`. -/
instance : HeytingAlgebra (FinKripkeProp F) where
  le p q := ∀ x : Fin n, p.val x = true → q.val x = true
  le_refl _ _ h := h
  le_trans _ _ _ h1 h2 x hx := h2 x (h1 x hx)
  le_antisymm p q h1 h2 := ext fun x => by
    cases hp : p.val x <;> cases hq : q.val x
    · rfl
    · have := h2 x hq; rw [hp] at this; cases this
    · have := h1 x hp; rw [hq] at this; cases this
    · rfl
  sup p q := ⟨fun x => p.val x || q.val x⟩
  le_sup_left p q x hx := by simp [hx]
  le_sup_right p q x hx := by simp [hx]
  sup_le p q r h1 h2 x hx := by
    simp only [Bool.or_eq_true] at hx
    rcases hx with hp | hq
    · exact h1 x hp
    · exact h2 x hq
  inf p q := ⟨fun x => p.val x && q.val x⟩
  inf_le_left p q x hx := by
    simp only [Bool.and_eq_true] at hx
    exact hx.1
  inf_le_right p q x hx := by
    simp only [Bool.and_eq_true] at hx
    exact hx.2
  le_inf p q r h1 h2 x hx := by
    simp [h1 x hx, h2 x hx]
  top := ⟨fun _ => true⟩
  le_top _ _ _ := rfl
  bot := ⟨fun _ => false⟩
  bot_le _ _ h := by cases h
  himp p q := ⟨fun x => !p.val x || q.val x⟩
  le_himp_iff p q r := by
    change (∀ x, p.val x = true → (!q.val x || r.val x) = true) ↔
      (∀ x, (p.val x && q.val x) = true → r.val x = true)
    constructor
    · intro h x hx
      simp only [Bool.and_eq_true] at hx
      simpa [hx.2] using h x hx.1
    · intro h x hp
      cases hq : q.val x
      · simp
      · simp [h x (by simp [hp, hq])]
  compl p := ⟨fun x => !p.val x⟩
  himp_bot p := ext fun x => by
    change (!p.val x || false) = !p.val x
    simp

theorem compl_sup (p : FinKripkeProp F) : p ⊔ pᶜ = ⊤ :=
  ext fun x => by
    change (p.val x || !p.val x) = true
    cases p.val x <;> rfl

/-- **Computable `ProvabilityAlgebra` on `FinKripkeProp F`**! -/
instance : ProvabilityAlgebra (FinKripkeProp F) where
  box := fkBox
  box_top := ext fun x => by
    change decide (∀ y : Fin n, F.rel x y = true → true = true) = true
    simp
  box_inf p q := ext fun x => by
    apply Bool.eq_iff_iff.mpr
    change (fkBox ⟨fun y => p.val y && q.val y⟩).val x = true ↔
      ((fkBox p).val x && (fkBox q).val x) = true
    simp only [fkBox_val_eq_true, Bool.and_eq_true]
    exact ⟨fun h => ⟨fun y hy => (h y hy).1, fun y hy => (h y hy).2⟩,
      fun ⟨hp, hq⟩ y hy => ⟨hp y hy, hq y hy⟩⟩
  box_lob p := by
    intro x hx
    rw [fkBox_val_eq_true]
    change (fkBox ⟨fun y => !(fkBox p).val y || p.val y⟩).val x = true at hx
    rw [fkBox_val_eq_true] at hx
    intro y hxy
    induction y using F.wf.induction with
    | h y ih =>
      have hy := hx y hxy
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hy
      rcases hy with hbox_false | hp_true
      · exfalso
        have hbox_true : (fkBox p).val y = true := by
          rw [fkBox_val_eq_true]
          intro z hyz
          exact ih z hyz (F.trans x y z hxy hyz)
        rw [hbox_true] at hbox_false
        cases hbox_false
      · exact hp_true

/-- Canonical `ProvabilityHom` embedding `FinKripkeProp F` into `KripkeProp`. -/
def toKripkeProp :
    ProvabilityHom (FinKripkeProp F) (KripkeProp (Fin n) (fun u w => F.rel w u = true)) where
  toFun p := ⟨{x : Fin n | p.val x = true}⟩
  map_top := by ext x; simp [Top.top]
  map_bot := by ext x; simp [Bot.bot]
  map_inf p q := by
    ext x
    change (p.val x && q.val x) = true ↔ p.val x = true ∧ q.val x = true
    simp
  map_sup p q := by
    ext x
    change (p.val x || q.val x) = true ↔ p.val x = true ∨ q.val x = true
    simp
  map_himp p q := by
    ext x
    change (!p.val x || q.val x) = true ↔
      x ∈ ({x : Fin n | p.val x = true}ᶜ ∪ {x : Fin n | q.val x = true})
    cases hp : p.val x <;> cases hq : q.val x <;> simp [hp, hq]
  map_compl p := by
    ext x
    change (!p.val x) = true ↔ ¬ (p.val x = true)
    cases p.val x <;> decide
  map_box p := by
    ext x
    exact fkBox_val_eq_true p x

end FinKripkeProp

/-! ### 3. Concrete Finite Frames (`chainFrame n`, `forkFrame`) & Exact Rank Depth -/

/-- The `n`-world strict linear chain frame `0 ← 1 ← ... ← (n - 1)` (`x R y ↔ y < x`). -/
def chainFrame (n : ℕ) : FinKripkeFrame n where
  rel x y := decide (y.val < x.val)
  irrefl x := by simp
  trans x y z hxy hyz := by
    simp only [decide_eq_true_eq] at hxy hyz ⊢
    exact hyz.trans hxy

/-- Exact value of `□^[k] ⊥` on `chainFrame n`: world `x` satisfies `□^[k] ⊥` iff `x.val < k`. -/
theorem chainFrame_boxPow_val (n : ℕ) :
    ∀ (k : ℕ) (x : Fin n),
      (boxPow (α := FinKripkeProp (chainFrame n)) k).val x = decide (x.val < k)
  | 0, x => by simp [Bot.bot]
  | k + 1, x => by
    rw [boxPow_succ]
    apply Bool.eq_iff_iff.mpr
    change (FinKripkeProp.fkBox (boxPow (α := FinKripkeProp (chainFrame n)) k)).val x = true ↔
      decide (x.val < k + 1) = true
    rw [FinKripkeProp.fkBox_val_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      by_contra hge
      have hlt : k < n := by omega
      have hk := h ⟨k, hlt⟩ (by change decide (k < x.val) = true; simp; omega)
      rw [chainFrame_boxPow_val n k ⟨k, hlt⟩] at hk
      simp at hk
    · intro hx y hy
      simp only [chainFrame, decide_eq_true_eq] at hy
      rw [chainFrame_boxPow_val n k y, decide_eq_true_eq]
      omega

/-- Exact rank height of `chainFrame n`: `□^[k] ⊥ = ⊤` iff `n ≤ k`! -/
theorem chainFrame_boxPow_eq_top_iff (n k : ℕ) :
    boxPow (α := FinKripkeProp (chainFrame n)) k = ⊤ ↔ n ≤ k := by
  constructor
  · intro h
    by_contra hlt
    have hk : k < n := Nat.lt_of_not_ge hlt
    have hx := congrArg (fun p : FinKripkeProp (chainFrame n) => p.val ⟨k, hk⟩) h
    rw [chainFrame_boxPow_val n k ⟨k, hk⟩] at hx
    change decide (k < k) = true at hx
    simp at hx
  · intro hle
    ext x
    rw [chainFrame_boxPow_val n k x]
    change decide (x.val < k) = true
    simp [lt_of_lt_of_le x.isLt hle]

/-- 3-world fork frame (`0` sees both leaves `1` and `2`, while `1` and `2` are dead ends). -/
def forkFrame : FinKripkeFrame 3 where
  rel x y := decide (x.val = 0 ∧ (y.val = 1 ∨ y.val = 2))
  irrefl x := by simp; omega
  trans x y z hxy hyz := by
    simp only [decide_eq_true_eq] at hxy hyz ⊢
    omega

/-! ### 4. Automatic `decide` Countermodel Refutations for Open `GL` Formulas -/

/-- **Refutation of Reflexivity (Axiom T: `□p ≤ p`) in `GL`** on the 1-world frame, by `decide`! -/
theorem gl_not_reflexive :
    ¬ (∀ (α : Type) [ProvabilityAlgebra α] (p : α), □p ≤ p) := by
  intro hall
  have h := hall (FinKripkeProp (chainFrame 1)) ⟨fun _ => false⟩
  have h0 := h 0 (by decide)
  cases h0

/-- **Refutation of Seriality (Axiom D: `□⊥ = ⊥`) in `GL`** on the 1-world frame, by `decide`! -/
theorem gl_not_serial :
    ¬ (∀ (α : Type) [ProvabilityAlgebra α], □(⊥ : α) = ⊥) := by
  intro hall
  have h := hall (FinKripkeProp (chainFrame 1))
  exact absurd h (by decide)

/-- **Refutation of `□(□p) ≤ □p`** on the 2-world chain, by `decide`! -/
theorem gl_not_box_box_le_box :
    ¬ (∀ (α : Type) [ProvabilityAlgebra α] (p : α), □(□p) ≤ □p) := by
  intro hall
  let p : FinKripkeProp (chainFrame 2) := ⟨fun x => decide (x.val = 1)⟩
  have h := hall (FinKripkeProp (chainFrame 2)) p
  have h1 : (□(□p)).val 1 = true := by decide
  have h2 : (□p).val 1 = false := by decide
  have := h 1 h1
  rw [h2] at this
  cases this

/-- **Refutation of Weak Löb (`□(□p ⇨ q) ≤ □q`)** on the 3-world chain, by `decide`! -/
theorem gl_not_weak_lob :
    ¬ (∀ (α : Type) [ProvabilityAlgebra α] (p q : α), □(□p ⇨ q) ≤ □q) := by
  intro hall
  let p : FinKripkeProp (chainFrame 3) := ⟨fun _ => false⟩
  let q : FinKripkeProp (chainFrame 3) := ⟨fun x => decide (x.val = 0)⟩
  have h := hall (FinKripkeProp (chainFrame 3)) p q
  have h1 : (□(□p ⇨ q)).val 2 = true := by decide
  have h2 : (□q).val 2 = false := by decide
  have := h 2 h1
  rw [h2] at this
  cases this

/-- **Refutation of Box-Disjunction Distribution (`□(p ⊔ q) ≤ □p ⊔ □q`)** on the 3-world fork
frame, by `decide`! -/
theorem gl_not_box_sup_distrib :
    ¬ (∀ (α : Type) [ProvabilityAlgebra α] (p q : α), □(p ⊔ q) ≤ □p ⊔ □q) := by
  intro hall
  let p : FinKripkeProp forkFrame := ⟨fun x => decide (x.val = 1)⟩
  let q : FinKripkeProp forkFrame := ⟨fun x => decide (x.val = 2)⟩
  have h := hall (FinKripkeProp forkFrame) p q
  have h1 : (□(p ⊔ q)).val 0 = true := by decide
  have h2 : (□p ⊔ □q).val 0 = false := by decide
  have := h 0 h1
  rw [h2] at this
  cases this

/-- **Refutation of Unboxed Löb (`(□p ⇨ p) ≤ p`)** on the 2-world chain, by `decide`! -/
theorem gl_not_unboxed_lob :
    ¬ (∀ (α : Type) [ProvabilityAlgebra α] (p : α), (□p ⇨ p) ≤ p) := by
  intro hall
  let p : FinKripkeProp (chainFrame 2) := ⟨fun _ => false⟩
  have h := hall (FinKripkeProp (chainFrame 2)) p
  have h1 : (□p ⇨ p).val 1 = true := by decide
  have h2 : p.val 1 = false := by decide
  have := h 1 h1
  rw [h2] at this
  cases this

end Rati.Modal.FiniteKripke
