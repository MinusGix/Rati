/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Data.Finset.Max
import Mathlib.Order.Heyting.Basic
import Rati.Modal.ComputableFixedPoint

/-!
# Kripke Semantics, Non-Boolean `iGL`, Consistency Hierarchy, & Decidable Letterless `GL`

This module develops the model theory and algebraic structure of `Rati.Modal.ProvabilityAlgebra`:

1. **General Converse-Well-Founded Classical Kripke Frames (`KripkeFrame`, `KripkeProp`)**:
   * Any transitive, converse-well-founded relation `R : W → W → Prop` induces a
     `ProvabilityAlgebra` on `Set W` with `w ∈ □a ↔ ∀ u, R u w → u ∈ a` (generalizing
     `NatKripke = (ℕ, (<))` to arbitrary trees, DAGs, ordinals, and product frames).
2. **Provability Homomorphisms (`ProvabilityHom`)**:
   * Structure-preserving maps between `ProvabilityAlgebra`s preserving `ModalExpr.eval`,
     `ModalExpr.evalPure`, `boxLevel`, and unique multi-variable Sambin–De Jongh fixed points.
3. **Heyting-Valued Sequences (`NatSeq H`) & Concrete Non-Boolean `iGL` Separation (`Sierp`)**:
   * For *any* `HeytingAlgebra H`, `ℕ → H` with `(□a) n := (Finset.range n).inf a` is a
     `ProvabilityAlgebra`!
   * Instantiating at the 3-element Heyting chain `Sierp` (`bot < mid < top`) gives a concrete,
     computable **non-Boolean `iGL` model** proving `iGL ≠ GL` strictly:
     `sierpSeq_not_boolean`, `sierpSeq_box_dne_ne`, and `sierpSeq_box_dne_box_ne`
     (`□((□a)ᶜᶜ) ≠ □(□a)` — witnessing why `twoBox_benchmark_closedForm` cannot collapse
     double negation without classical LEM).
4. **Consistency Hierarchy (`boxLevel`) Theorems**:
   * `boxLevel_provabilityAlgebra`, `boxLevel_mono_level`, `natKripke_box_iterate_bot`,
     `natKripke_boxLevel_bot`, and strict separation `natKripke_boxLevel_strictMono`
     (`boxLevel m ⊥ < boxLevel n ⊥` for all `m < n` in `NatKripke`).
5. **Computable `FinCofin` (Boolos's Free 0-Generator Magari Algebra & Decidable Letterless `GL`)**:
   * Exact canonical representation of finite and cofinite subsets of `ℕ` with `DecidableEq`,
     computable `ProvabilityAlgebra FinCofin`, injective `ProvabilityHom FinCofin NatKripke`,
     and decidable equivalence `evalPure_natKripke_eq_iff_finCofin`—letting Lean's kernel decide
     classical GL equality of arbitrary closed modal formulas by `decide`!
-/

namespace Rati.Modal.Semantics

open Rati.Modal
open Rati.Modal.ProvabilityAlgebra
open scoped Provability

/-! ### 1. General Converse-Well-Founded Classical Kripke Frames -/

/-- A converse-well-founded transitive Kripke frame `(W, R)`, where `R u w` means `u` is
accessible from `w` (`w` sees `u`). Every such frame induces a classical `ProvabilityAlgebra`
on `Set W`. -/
class KripkeFrame (W : Type*) (R : W → W → Prop) : Prop where
  trans : ∀ {x y z : W}, R x y → R y z → R x z
  wf : WellFounded R

/-- Propositions (subsets of worlds) over a Kripke frame `(W, R)`. -/
structure KripkeProp (W : Type*) (R : W → W → Prop) where
  toSet : Set W

namespace KripkeProp

variable {W : Type*} {R : W → W → Prop}

@[ext]
theorem ext {a b : KripkeProp W R} (h : a.toSet = b.toSet) : a = b := by
  cases a; cases b; congr

instance : HeytingAlgebra (KripkeProp W R) where
  le a b := a.toSet ⊆ b.toSet
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := ext (Set.Subset.antisymm h1 h2)
  sup a b := ⟨a.toSet ∪ b.toSet⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf a b := ⟨a.toSet ∩ b.toSet⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  top := ⟨Set.univ⟩
  le_top _ := Set.subset_univ _
  bot := ⟨∅⟩
  bot_le _ := Set.empty_subset _
  himp a b := ⟨a.toSetᶜ ∪ b.toSet⟩
  le_himp_iff a b c := by
    change a.toSet ⊆ b.toSetᶜ ∪ c.toSet ↔ a.toSet ∩ b.toSet ⊆ c.toSet
    constructor
    · rintro h x ⟨hxa, hxb⟩
      rcases h hxa with hnb | hxc
      · exact False.elim (hnb hxb)
      · exact hxc
    · intro h x hxa
      by_cases hxb : x ∈ b.toSet
      · exact Or.inr (h ⟨hxa, hxb⟩)
      · exact Or.inl hxb
  compl a := ⟨a.toSetᶜ⟩
  himp_bot a := ext (Set.union_empty a.toSetᶜ)

/-- **General Kripke Frame Soundness for GL**: Any transitive, converse-well-founded frame
`(W, R)` gives a `ProvabilityAlgebra` on `KripkeProp W R` with `w ∈ □a ↔ ∀ u, R u w → u ∈ a`. -/
instance [KripkeFrame W R] : ProvabilityAlgebra (KripkeProp W R) where
  box a := ⟨{w | ∀ u, R u w → u ∈ a.toSet}⟩
  box_top := by
    ext w
    simp [Top.top]
  box_inf a b := by
    ext w
    change (∀ u, R u w → u ∈ a.toSet ∩ b.toSet) ↔
      (∀ u, R u w → u ∈ a.toSet) ∧ (∀ u, R u w → u ∈ b.toSet)
    exact ⟨fun h => ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩,
      fun ⟨ha, hb⟩ u hu => ⟨ha u hu, hb u hu⟩⟩
  box_lob a := by
    intro w hw u huw
    refine (KripkeFrame.wf (W := W) (R := R)).induction
      (C := fun u => R u w → u ∈ a.toSet) u ?_ huw
    intro x ih hxw
    rcases hw x hxw with hnot | hmem
    · exfalso
      apply hnot
      intro y hyx
      exact ih y hyx (KripkeFrame.trans hyx hxw)
    · exact hmem

/-- `NatKripke` is the specialization of `KripkeFrame` to `(ℕ, (<))`. -/
instance : KripkeFrame ℕ (· < ·) where
  trans := Nat.lt_trans
  wf := Nat.lt_wfRel.wf

/-- Every finite height-ordered frame `(Fin n, (<))` is a `KripkeFrame`. -/
instance (n : ℕ) : KripkeFrame (Fin n) (· < ·) where
  trans := lt_trans
  wf := InvImage.wf Fin.val Nat.lt_wfRel.wf

end KripkeProp

/-! ### 2. Provability Homomorphisms (`ProvabilityHom`) -/

/-- A homomorphism between two `ProvabilityAlgebra`s preserving all Heyting operations and `□`. -/
structure ProvabilityHom (α β : Type*) [ProvabilityAlgebra α] [ProvabilityAlgebra β] where
  toFun : α → β
  map_top : toFun ⊤ = ⊤
  map_bot : toFun ⊥ = ⊥
  map_inf (a b : α) : toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_sup (a b : α) : toFun (a ⊔ b) = toFun a ⊔ toFun b
  map_himp (a b : α) : toFun (a ⇨ b) = toFun a ⇨ toFun b
  map_compl (a : α) : toFun aᶜ = (toFun a)ᶜ
  map_box (a : α) : toFun (□a) = □(toFun a)

namespace ProvabilityHom

variable {α β : Type*} [ProvabilityAlgebra α] [ProvabilityAlgebra β]

instance : CoeFun (ProvabilityHom α β) (fun _ => α → β) := ⟨ProvabilityHom.toFun⟩

theorem map_relBox (f : ProvabilityHom α β) (k a : α) :
    f (□[k] a) = □[f k] (f a) := by
  simp only [relBox, f.map_box, f.map_himp]

theorem map_boxCon (f : ProvabilityHom α β) (a : α) :
    f (□₁a) = □₁(f a) := by
  simp only [boxCon, f.map_relBox, f.map_compl, f.map_box, f.map_bot]

theorem map_boxLevel (f : ProvabilityHom α β) :
    ∀ (n : ℕ) (a : α), f (boxLevel n a) = boxLevel n (f a)
  | 0, a => f.map_box a
  | n + 1, a => by
    simp only [boxLevel, f.map_relBox, f.map_compl, map_boxLevel f n ⊥, f.map_bot]

/-- Every `ProvabilityHom` commutes with `ModalExpr.eval` (mapping constants along `f`). -/
theorem map_eval {V : Type*} (f : ProvabilityHom α β) (env : V → α) (e : ModalExpr α V) :
    f (e.eval env) = (e.mapConst f).eval (fun v => f (env v)) := by
  induction e with
  | const c => rfl
  | var v => rfl
  | top => exact f.map_top
  | bot => exact f.map_bot
  | compl _ ih => rw [ModalExpr.eval_compl, f.map_compl, ih]; rfl
  | inf _ _ ih₁ ih₂ => rw [ModalExpr.eval_inf, f.map_inf, ih₁, ih₂]; rfl
  | sup _ _ ih₁ ih₂ => rw [ModalExpr.eval_sup, f.map_sup, ih₁, ih₂]; rfl
  | himp _ _ ih₁ ih₂ => rw [ModalExpr.eval_himp, f.map_himp, ih₁, ih₂]; rfl
  | box _ ih => rw [ModalExpr.eval_box, f.map_box, ih]; rfl

/-- Every `ProvabilityHom` commutes with `ModalExpr.evalPure` on constant-free formulas! -/
theorem map_evalPure {V : Type*} (f : ProvabilityHom α β) (env : V → α) (e : ModalExpr Empty V) :
    f (ModalExpr.evalPure env e) = ModalExpr.evalPure (fun v => f (env v)) e := by
  induction e with
  | const c => exact Empty.elim c
  | var v => rfl
  | top => exact f.map_top
  | bot => exact f.map_bot
  | compl _ ih => rw [ModalExpr.evalPure_compl, f.map_compl, ih]; rfl
  | inf _ _ ih₁ ih₂ => rw [ModalExpr.evalPure_inf, f.map_inf, ih₁, ih₂]; rfl
  | sup _ _ ih₁ ih₂ => rw [ModalExpr.evalPure_sup, f.map_sup, ih₁, ih₂]; rfl
  | himp _ _ ih₁ ih₂ => rw [ModalExpr.evalPure_himp, f.map_himp, ih₁, ih₂]; rfl
  | box _ ih => rw [ModalExpr.evalPure_box, f.map_box, ih]; rfl

/-- **Fixed-Point Preservation**: Any `ProvabilityHom` sends the unique simultaneous
Sambin–De Jongh fixed point of a pure guarded system in `α` to its unique fixed point in `β`. -/
theorem map_sambinDeJonghFinOpt {π : Type*} {n : ℕ} (f : ProvabilityHom α β)
    (E : Fin n → ModalExpr Empty (π ⊕ Fin n)) (hE : ∀ i, ModalExpr.GuardedRight (E i))
    (envP : π → α) (i : Fin n) :
    f (ModalExpr.evalPure envP (ModalExpr.sambinDeJonghFinOpt E hE i)) =
      ModalExpr.evalPure (fun p => f (envP p)) (ModalExpr.sambinDeJonghFinOpt E hE i) :=
  f.map_evalPure envP (ModalExpr.sambinDeJonghFinOpt E hE i)

end ProvabilityHom

/-! ### 3. Heyting-Valued Sequences (`NatSeq H`) & Concrete Non-Boolean `iGL` Model -/

/-- The `ProvabilityAlgebra` of `ℕ`-indexed sequences valued in an *arbitrary* `HeytingAlgebra H`,
with `(□a) n := (Finset.range n).inf a`. When `H` is non-Boolean, `NatSeq H` is a concrete
strictly intuitionistic (`iGL`, non-`GL`) provability algebra! -/
structure NatSeq (H : Type*) where
  val : ℕ → H

namespace NatSeq

variable {H : Type*} [HeytingAlgebra H]

omit [HeytingAlgebra H] in
@[ext]
theorem ext {a b : NatSeq H} (h : ∀ n, a.val n = b.val n) : a = b := by
  cases a; cases b; congr; exact funext h

instance : HeytingAlgebra (NatSeq H) where
  le a b := ∀ n, a.val n ≤ b.val n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 n := (h1 n).trans (h2 n)
  le_antisymm _ _ h1 h2 := ext fun n => le_antisymm (h1 n) (h2 n)
  sup a b := ⟨fun n => a.val n ⊔ b.val n⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 n := sup_le (h1 n) (h2 n)
  inf a b := ⟨fun n => a.val n ⊓ b.val n⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 n := le_inf (h1 n) (h2 n)
  top := ⟨fun _ => ⊤⟩
  le_top _ _ := le_top
  bot := ⟨fun _ => ⊥⟩
  bot_le _ _ := bot_le
  himp a b := ⟨fun n => a.val n ⇨ b.val n⟩
  le_himp_iff a b c := by
    change (∀ n, a.val n ≤ b.val n ⇨ c.val n) ↔ (∀ n, a.val n ⊓ b.val n ≤ c.val n)
    exact forall_congr' fun n => le_himp_iff
  compl a := ⟨fun n => (a.val n)ᶜ⟩
  himp_bot a := ext fun n => himp_bot (a.val n)

/-- **Universal Heyting Lifting to `iGL`**: For *every* `HeytingAlgebra H`, `NatSeq H` with
`(□a) n := (Finset.range n).inf a.val` is a `ProvabilityAlgebra`! -/
instance : ProvabilityAlgebra (NatSeq H) where
  box a := ⟨fun n => (Finset.range n).inf a.val⟩
  box_top := ext fun n => by
    change (Finset.range n).inf (fun _ => (⊤ : H)) = ⊤
    rw [eq_top_iff, Finset.le_inf_iff]
    intro _ _; exact le_rfl
  box_inf a b := ext fun n => by
    change (Finset.range n).inf (fun m => a.val m ⊓ b.val m) =
      (Finset.range n).inf a.val ⊓ (Finset.range n).inf b.val
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.inf_insert, Finset.inf_insert, Finset.inf_insert, ih]
      ac_rfl
  box_lob a := by
    intro n
    change (Finset.range n).inf (fun m => (Finset.range m).inf a.val ⇨ a.val m) ≤
      (Finset.range n).inf a.val
    rw [Finset.le_inf_iff]
    intro m hm
    have hmn : m < n := Finset.mem_range.mp hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hbox : (Finset.range n).inf (fun k => (Finset.range k).inf a.val ⇨ a.val k) ≤
          (Finset.range m).inf a.val := by
        rw [Finset.le_inf_iff]
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        exact ih j hjm (Finset.mem_range.mpr (hjm.trans hmn)) (hjm.trans hmn)
      have hstep : (Finset.range n).inf (fun k => (Finset.range k).inf a.val ⇨ a.val k) ≤
          (Finset.range m).inf a.val ⇨ a.val m :=
        Finset.inf_le (Finset.mem_range.mpr hmn)
      exact (le_inf hstep hbox).trans himp_inf_le

end NatSeq

/-- The 3-element Heyting chain (`bot < mid < top`), our minimal non-Boolean `HeytingAlgebra`. -/
inductive Sierp : Type
  | bot
  | mid
  | top
deriving DecidableEq, Repr

namespace Sierp

def toNat : Sierp → ℕ
  | .bot => 0
  | .mid => 1
  | .top => 2

theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  cases a <;> cases b <;> first | rfl | simp [toNat] at h

def sup : Sierp → Sierp → Sierp
  | .bot, b => b
  | a, .bot => a
  | .top, _ => .top
  | _, .top => .top
  | .mid, .mid => .mid

def inf : Sierp → Sierp → Sierp
  | .top, b => b
  | a, .top => a
  | .bot, _ => .bot
  | _, .bot => .bot
  | .mid, .mid => .mid

def himp : Sierp → Sierp → Sierp
  | .bot, _ => .top
  | .mid, .bot => .bot
  | .mid, _ => .top
  | .top, b => b

def compl : Sierp → Sierp
  | .bot => .top
  | .mid => .bot
  | .top => .bot

instance : HeytingAlgebra Sierp where
  le a b := a.toNat ≤ b.toNat
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := toNat_injective (le_antisymm h1 h2)
  sup := Sierp.sup
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  inf := Sierp.inf
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide
  top := .top
  le_top a := by cases a <;> decide
  bot := .bot
  bot_le a := by cases a <;> decide
  himp := Sierp.himp
  le_himp_iff a b c := by cases a <;> cases b <;> cases c <;> decide
  compl := Sierp.compl
  himp_bot a := by cases a <;> rfl

end Sierp

/-- **Concrete Non-Boolean `iGL` Model**: `NatSeq Sierp` is a `ProvabilityAlgebra` that
strictly violates the Law of Excluded Middle (`x ⊔ xᶜ ≠ ⊤`)! -/
theorem sierpSeq_not_boolean :
    ∃ x : NatSeq Sierp, x ⊔ xᶜ ≠ ⊤ := by
  refine ⟨⟨fun _ => .mid⟩, fun h => ?_⟩
  have h0 := congrArg (fun s : NatSeq Sierp => s.val 0) h
  change (Sierp.mid ⊔ Sierp.midᶜ) = Sierp.top at h0
  revert h0
  decide

/-- **Strict `iGL ≠ GL` Separation on Boxed Formulas**:
In `NatSeq Sierp`, there exists `a` such that:
1. `(□a)ᶜᶜ ≠ □a`, AND
2. `□((□a)ᶜᶜ) ≠ □(□a)` (specifically `□((□a)ᶜᶜ) = ⊤` while `□(□a) ≠ ⊤`)!
This concretely witnesses that double negation cannot be eliminated beneath `□` in `iGL`
(e.g., in `twoBox_benchmark_closedForm`). -/
theorem sierpSeq_box_dne_ne :
    ∃ a : NatSeq Sierp, (□a)ᶜᶜ ≠ □a ∧ □((□a)ᶜᶜ) ≠ □(□a) := by
  let a : NatSeq Sierp := ⟨fun _ => .mid⟩
  have hbox_val : ∀ n, (□a).val n = if n = 0 then .top else .mid := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      change (Finset.range (n + 1)).inf (fun _ => Sierp.mid) = Sierp.mid
      refine le_antisymm ?_ ?_
      · exact Finset.inf_le (Finset.mem_range.mpr (Nat.succ_pos n))
      · rw [Finset.le_inf_iff]; intro _ _; exact le_rfl
  have hbox_dne : (□a)ᶜᶜ = ⊤ := by
    ext n
    change (((□a).val n)ᶜ)ᶜ = Sierp.top
    rw [hbox_val n]
    split_ifs <;> decide
  refine ⟨a, ?_, ?_⟩
  · intro h
    rw [hbox_dne] at h
    have h1 := congrArg (fun s : NatSeq Sierp => s.val 1) h
    rw [hbox_val 1] at h1
    change Sierp.top = Sierp.mid at h1
    exact absurd h1 (by decide)
  · intro h
    rw [hbox_dne, box_top] at h
    have h2 := congrArg (fun s : NatSeq Sierp => s.val 2) h
    have hle : (□(□a)).val 2 ≤ (□a).val 1 :=
      Finset.inf_le (f := (□a).val) (Finset.mem_range.mpr (by decide : 1 < 2))
    rw [← h2, hbox_val 1] at hle
    change Sierp.top ≤ Sierp.mid at hle
    exact absurd hle (by decide)

/-! ### 4. Consistency Hierarchy (`boxLevel`) Theorems -/

/-- Every level `boxLevel n` of the Gödel consistency hierarchy defines a `ProvabilityAlgebra`. -/
@[instance_reducible]
def boxLevelAlgebra {α : Type*} [ProvabilityAlgebra α] : ℕ → ProvabilityAlgebra α
  | 0 => inferInstance
  | n + 1 => relativize (boxLevel n (⊥ : α))ᶜ

theorem boxLevel_eq_box {α : Type*} [ProvabilityAlgebra α] (n : ℕ) (a : α) :
    @ProvabilityAlgebra.box α (boxLevelAlgebra n) a = boxLevel n a := by
  cases n <;> rfl

theorem boxLevel_top {α : Type*} [ProvabilityAlgebra α] (n : ℕ) :
    boxLevel n (⊤ : α) = ⊤ := by
  cases n with
  | zero => exact box_top
  | succ n => exact relBox_top _

theorem boxLevel_inf {α : Type*} [ProvabilityAlgebra α] (n : ℕ) (a b : α) :
    boxLevel n (a ⊓ b) = boxLevel n a ⊓ boxLevel n b := by
  cases n with
  | zero => exact box_inf a b
  | succ n => exact relBox_inf _ a b

theorem boxLevel_mono {α : Type*} [ProvabilityAlgebra α] (n : ℕ) :
    Monotone (boxLevel (α := α) n) := by
  cases n with
  | zero => exact box_mono
  | succ n => exact relBox_mono _

/-- **Level Monotonicity of the Consistency Hierarchy**:
`boxLevel n a ≤ boxLevel (n + 1) a` holds in *every* Heyting `ProvabilityAlgebra`! -/
theorem boxLevel_le_succ {α : Type*} [ProvabilityAlgebra α] :
    ∀ (n : ℕ) (a : α), boxLevel n a ≤ boxLevel (n + 1) a
  | 0, a => box_le_relBox _ a
  | n + 1, a => by
    have hbot : boxLevel n (⊥ : α) ≤ boxLevel (n + 1) (⊥ : α) :=
      boxLevel_le_succ n ⊥
    have hcompl : (boxLevel (n + 1) (⊥ : α))ᶜ ≤ (boxLevel n (⊥ : α))ᶜ :=
      compl_le_compl hbot
    exact box_mono (himp_le_himp_right hcompl)

theorem boxLevel_mono_level {α : Type*} [ProvabilityAlgebra α] {m n : ℕ} (hmn : m ≤ n) (a : α) :
    boxLevel m a ≤ boxLevel n a := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (boxLevel_le_succ _ a)

/-- In `NatKripke`, iterated provability of `⊥` is exact: `(□^[n + 1] ⊥).toSet = {k | k ≤ n}`. -/
theorem natKripke_box_iterate_bot :
    ∀ n : ℕ, (ProvabilityAlgebra.box^[n + 1] (⊥ : NatKripke)).toSet = {k | k ≤ n}
  | 0 => by
    ext k
    change (∀ m < k, m ∈ (∅ : Set ℕ)) ↔ k ≤ 0
    constructor
    · intro h
      by_contra hk
      exact h 0 (by omega)
    · intro hk m hm
      omega
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    ext k
    change (∀ m < k, m ∈ (ProvabilityAlgebra.box^[n + 1] (⊥ : NatKripke)).toSet) ↔ k ≤ n + 1
    rw [natKripke_box_iterate_bot n]
    constructor
    · intro h
      by_contra hk
      have hlt : n + 1 < k := by omega
      have := h (n + 1) hlt
      change n + 1 ≤ n at this
      omega
    · intro hk m hm
      change m ≤ n
      omega

/-- In `NatKripke`, every level of the Gödel consistency hierarchy satisfies
`(boxLevel n ⊥).toSet = {k | k ≤ n}`! -/
theorem natKripke_boxLevel_bot :
    ∀ n : ℕ, (boxLevel n (⊥ : NatKripke)).toSet = {k | k ≤ n}
  | 0 => natKripke_box_iterate_bot 0
  | n + 1 => by
    ext k
    change (∀ m < k, m ∈ (((boxLevel n (⊥ : NatKripke)).toSetᶜ)ᶜ ∪ (∅ : Set ℕ))) ↔ k ≤ n + 1
    rw [natKripke_boxLevel_bot n]
    simp only [Set.union_empty, Set.mem_compl_iff, not_not, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra hk
      have := h (n + 1) (by omega)
      omega
    · intro hk m hm
      omega

/-- **Strict Separation of the Gödel Consistency Hierarchy in `NatKripke`**:
For all `m < n`, `boxLevel m ⊥ < boxLevel n ⊥` strictly! -/
theorem natKripke_boxLevel_strictMono :
    StrictMono (fun n : ℕ => boxLevel n (⊥ : NatKripke)) := by
  intro m n hmn
  refine lt_of_le_of_ne (boxLevel_mono_level (Nat.le_of_lt hmn) ⊥) ?_
  intro heq
  have hset := congrArg NatKripke.toSet heq
  rw [natKripke_boxLevel_bot m, natKripke_boxLevel_bot n] at hset
  have hmem : n ∈ ({k : ℕ | k ≤ n} : Set ℕ) := show n ≤ n from le_rfl
  rw [← hset] at hmem
  change n ≤ m at hmem
  omega

/-! ### 5. Computable `FinCofin` (Free 0-Generator Magari Algebra & Decidable Letterless `GL`) -/

/-- Canonical computable representation of finite and cofinite subsets of `ℕ`:
- `⟨false, pts⟩` represents the finite set `(pts : Set ℕ)`.
- `⟨true, pts⟩` represents the cofinite set `(pts : Set ℕ)ᶜ`.
Because `ℕ` is infinite, `toSet` is injective—so equality is literally structural `DecidableEq`! -/
structure FinCofin where
  cofin : Bool
  pts : Finset ℕ
deriving DecidableEq

namespace FinCofin

/-- Underlying subset of `ℕ`. -/
def toSet (s : FinCofin) : Set ℕ :=
  if s.cofin then (s.pts : Set ℕ)ᶜ else (s.pts : Set ℕ)

/-- Computable membership test `n ∈ s.toSet`. -/
def memBool (n : ℕ) (s : FinCofin) : Bool :=
  if s.cofin then !(n ∈ s.pts) else (n ∈ s.pts)

theorem memBool_iff (n : ℕ) (s : FinCofin) :
    s.memBool n = true ↔ n ∈ s.toSet := by
  cases hc : s.cofin <;> simp [memBool, toSet, hc]

/-- A finite set cannot equal a cofinite set in `ℕ`, so `FinCofin.toSet` is injective! -/
theorem toSet_injective : Function.Injective toSet := by
  rintro ⟨ac, ap⟩ ⟨bc, bp⟩ h
  cases ac <;> cases bc
  · simp only [toSet, Bool.false_eq_true, ↓reduceIte] at h
    exact congrArg (FinCofin.mk false) (Finset.coe_injective h)
  · exfalso
    simp only [toSet, Bool.false_eq_true, ↓reduceIte] at h
    have huniv : ((ap ∪ bp : Finset ℕ) : Set ℕ) = Set.univ := by
      ext n
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.mem_univ, iff_true]
      by_cases hnb : n ∈ bp
      · exact Or.inr hnb
      · left
        have : n ∈ (bp : Set ℕ)ᶜ := hnb
        rw [← h] at this
        exact this
    have hfin : (Set.univ : Set ℕ).Finite := by
      rw [← huniv]; exact Finset.finite_toSet _
    exact Set.infinite_univ hfin
  · exfalso
    simp only [toSet, Bool.false_eq_true, ↓reduceIte] at h
    have huniv : ((ap ∪ bp : Finset ℕ) : Set ℕ) = Set.univ := by
      ext n
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.mem_univ, iff_true]
      by_cases hna : n ∈ ap
      · exact Or.inl hna
      · right
        have : n ∈ (ap : Set ℕ)ᶜ := hna
        rw [h] at this
        exact this
    have hfin : (Set.univ : Set ℕ).Finite := by
      rw [← huniv]; exact Finset.finite_toSet _
    exact Set.infinite_univ hfin
  · simp only [toSet, ↓reduceIte] at h
    exact congrArg (FinCofin.mk true) (Finset.coe_injective (compl_injective h))

/-- Computable complement on `FinCofin`. -/
def fcCompl (s : FinCofin) : FinCofin := ⟨!s.cofin, s.pts⟩

/-- Computable intersection on `FinCofin`. -/
def fcInf (a b : FinCofin) : FinCofin :=
  match a.cofin, b.cofin with
  | false, false => ⟨false, a.pts ∩ b.pts⟩
  | false, true  => ⟨false, a.pts \ b.pts⟩
  | true,  false => ⟨false, b.pts \ a.pts⟩
  | true,  true  => ⟨true,  a.pts ∪ b.pts⟩

/-- Computable union on `FinCofin`. -/
def fcSup (a b : FinCofin) : FinCofin :=
  fcCompl (fcInf (fcCompl a) (fcCompl b))

/-- Computable implication on `FinCofin`. -/
def fcHimp (a b : FinCofin) : FinCofin :=
  fcSup (fcCompl a) b

private theorem firstMissing_nonempty (s : Finset ℕ) :
    (Finset.range (s.card + 1) \ s).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
  have hcard := Finset.card_le_card hemp
  rw [Finset.card_range] at hcard
  omega

/-- Computable least natural number not in a finite set `s : Finset ℕ` (guaranteed to exist in
`Finset.range (s.card + 1)` by pigeonhole). -/
def firstMissing (s : Finset ℕ) : ℕ :=
  (Finset.range (s.card + 1) \ s).min' (firstMissing_nonempty s)

theorem firstMissing_notMem (s : Finset ℕ) : firstMissing s ∉ s :=
  (Finset.mem_sdiff.mp (Finset.min'_mem _ (firstMissing_nonempty s))).2

theorem mem_of_lt_firstMissing {s : Finset ℕ} {m : ℕ} (hm : m < firstMissing s) : m ∈ s := by
  by_contra hnot
  have hlt_card : firstMissing s < s.card + 1 :=
    Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.min'_mem _ (firstMissing_nonempty s))).1
  have hm_diff : m ∈ Finset.range (s.card + 1) \ s :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hm.trans hlt_card), hnot⟩
  have hle : firstMissing s ≤ m := Finset.min'_le _ m hm_diff
  omega

/-- Computable provability box `□` on `FinCofin`:
- `□Set.univ = Set.univ`,
- for every proper subset `s ≠ Set.univ`, `□s = Finset.range (k + 1)` where `k` is the smallest
  natural number missing from `s`! -/
def fcBox (s : FinCofin) : FinCofin :=
  if s.cofin then
    if hne : s.pts.Nonempty then
      ⟨false, Finset.range (s.pts.min' hne + 1)⟩
    else
      ⟨true, ∅⟩
  else
    ⟨false, Finset.range (firstMissing s.pts + 1)⟩

theorem toSet_fcCompl (s : FinCofin) : (fcCompl s).toSet = s.toSetᶜ := by
  cases hc : s.cofin <;> simp [fcCompl, toSet, hc]

theorem toSet_fcInf (a b : FinCofin) : (fcInf a b).toSet = a.toSet ∩ b.toSet := by
  cases ha : a.cofin <;> cases hb : b.cofin
  · simp [fcInf, toSet, ha, hb]
  · simp [fcInf, toSet, ha, hb, Set.sdiff_eq]
  · simp [fcInf, toSet, ha, hb, Set.sdiff_eq, Set.inter_comm]
  · simp [fcInf, toSet, ha, hb]

theorem toSet_fcSup (a b : FinCofin) : (fcSup a b).toSet = a.toSet ∪ b.toSet := by
  simp [fcSup, toSet_fcCompl, toSet_fcInf]

theorem toSet_fcHimp (a b : FinCofin) : (fcHimp a b).toSet = a.toSetᶜ ∪ b.toSet := by
  simp [fcHimp, toSet_fcSup, toSet_fcCompl]

theorem toSet_fcBox (s : FinCofin) :
    (fcBox s).toSet = {n | ∀ m < n, m ∈ s.toSet} := by
  cases hc : s.cofin
  · simp only [fcBox, hc, Bool.false_eq_true, ↓reduceIte, toSet, Finset.coe_range]
    ext n
    simp only [Set.mem_Iio, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · intro hn m hmn
      exact mem_of_lt_firstMissing (by omega)
    · intro hall
      by_contra hge
      exact firstMissing_notMem s.pts (hall (firstMissing s.pts) (by omega))
  · simp only [fcBox, hc, ↓reduceIte]
    split_ifs with hne
    · simp only [toSet, hc, Bool.false_eq_true, ↓reduceIte, Finset.coe_range]
      ext n
      simp only [Set.mem_Iio, Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe]
      constructor
      · intro hn m hmn hm_mem
        have hle := Finset.min'_le s.pts m hm_mem
        omega
      · intro hall
        by_contra hge
        exact hall (s.pts.min' hne) (by omega) (Finset.min'_mem s.pts hne)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [toSet, hc, hne]

/-- `FinCofin` is a computable `HeytingAlgebra` (in fact a Boolean algebra!). -/
instance : HeytingAlgebra FinCofin where
  le a b := a.toSet ⊆ b.toSet
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := toSet_injective (Set.Subset.antisymm h1 h2)
  sup := fcSup
  le_sup_left a b := by rw [toSet_fcSup]; exact Set.subset_union_left
  le_sup_right a b := by rw [toSet_fcSup]; exact Set.subset_union_right
  sup_le a b c h1 h2 := by rw [toSet_fcSup]; exact Set.union_subset h1 h2
  inf := fcInf
  inf_le_left a b := by rw [toSet_fcInf]; exact Set.inter_subset_left
  inf_le_right a b := by rw [toSet_fcInf]; exact Set.inter_subset_right
  le_inf a b c h1 h2 := by rw [toSet_fcInf]; exact Set.subset_inter h1 h2
  top := ⟨true, ∅⟩
  le_top a := by
    simp [toSet]
  bot := ⟨false, ∅⟩
  bot_le a := by
    simp [toSet]
  himp := fcHimp
  le_himp_iff a b c := by
    change a.toSet ⊆ (fcHimp b c).toSet ↔ (fcInf a b).toSet ⊆ c.toSet
    rw [toSet_fcHimp, toSet_fcInf]
    constructor
    · rintro h x ⟨hxa, hxb⟩
      rcases h hxa with hnb | hxc
      · exact False.elim (hnb hxb)
      · exact hxc
    · intro h x hxa
      by_cases hxb : x ∈ b.toSet
      · exact Or.inr (h ⟨hxa, hxb⟩)
      · exact Or.inl hxb
  compl := fcCompl
  himp_bot a := toSet_injective (by
    rw [toSet_fcHimp, toSet_fcCompl]
    simp [toSet])

/-- **Computable `ProvabilityAlgebra` on `FinCofin`** (Free 0-Generator Magari Algebra!). -/
instance : ProvabilityAlgebra FinCofin where
  box := fcBox
  box_top := toSet_injective (by
    change (fcBox ⟨true, ∅⟩).toSet = (⟨true, ∅⟩ : FinCofin).toSet
    rw [toSet_fcBox]
    simp [toSet])
  box_inf a b := toSet_injective (by
    change (fcBox (fcInf a b)).toSet = (fcInf (fcBox a) (fcBox b)).toSet
    rw [toSet_fcBox, toSet_fcInf, toSet_fcInf, toSet_fcBox, toSet_fcBox]
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h => ⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2⟩,
      fun ⟨ha, hb⟩ m hm => ⟨ha m hm, hb m hm⟩⟩)
  box_lob a := by
    change (fcBox (fcHimp (fcBox a) a)).toSet ⊆ (fcBox a).toSet
    rw [toSet_fcBox, toSet_fcHimp, toSet_fcBox]
    intro n hn m hmn
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases hn m hmn with hnot | hmem
      · exfalso
        apply hnot
        intro k hkm
        exact ih k hkm (hkm.trans hmn)
      · exact hmem

/-- Canonical embedding `FinCofin ↪ NatKripke` as an injective `ProvabilityHom`. -/
def toNatKripke : ProvabilityHom FinCofin NatKripke where
  toFun s := ⟨s.toSet⟩
  map_top := by ext n; simp [toSet, Top.top]
  map_bot := by ext n; simp [toSet, Bot.bot]
  map_inf a b := by ext n; exact iff_of_eq (congrArg (fun S => n ∈ S) (toSet_fcInf a b))
  map_sup a b := by ext n; exact iff_of_eq (congrArg (fun S => n ∈ S) (toSet_fcSup a b))
  map_himp a b := by ext n; exact iff_of_eq (congrArg (fun S => n ∈ S) (toSet_fcHimp a b))
  map_compl a := by ext n; exact iff_of_eq (congrArg (fun S => n ∈ S) (toSet_fcCompl a))
  map_box a := by ext n; exact iff_of_eq (congrArg (fun S => n ∈ S) (toSet_fcBox a))

theorem toNatKripke_injective : Function.Injective toNatKripke := by
  intro a b h
  exact toSet_injective (congrArg NatKripke.toSet h)

/-- **Decidability of Letterless Classical `GL` in `NatKripke`**:
Two closed modal formulas `e₁, e₂ : ModalExpr Empty Empty` evaluate to the same proposition in
`NatKripke` **if and only if** they evaluate to the same canonical `FinCofin` element—which is
100% **computably decidable** (`DecidableEq FinCofin`)! -/
theorem evalPure_natKripke_eq_iff_finCofin (e₁ e₂ : ModalExpr Empty Empty) :
    ModalExpr.evalPure (α := NatKripke) Empty.elim e₁ =
      ModalExpr.evalPure (α := NatKripke) Empty.elim e₂ ↔
    ModalExpr.evalPure (α := FinCofin) Empty.elim e₁ =
      ModalExpr.evalPure (α := FinCofin) Empty.elim e₂ := by
  have h1 := toNatKripke.map_evalPure Empty.elim e₁
  have h2 := toNatKripke.map_evalPure Empty.elim e₂
  have hfun : (fun v : Empty => toNatKripke (Empty.elim v)) = Empty.elim := by
    funext v; exact Empty.elim v
  rw [hfun] at h1 h2
  rw [← h1, ← h2]
  exact ⟨fun h => toNatKripke_injective h, congrArg toNatKripke⟩

/-- Concrete `decide` verification: the compiled 2-box fixed point evaluates to literally
`⟨false, {1}⟩` in `FinCofin` by pure computation! -/
theorem twoBox_finCofin_decide :
    ModalExpr.evalPure (α := FinCofin) Empty.elim
      (ModalExpr.sambinDeJonghSingleOpt twoBoxExpr ⟨trivial, trivial⟩) = ⟨false, {1}⟩ := by
  rw [twoBox_compiled_rfl]
  decide

/-- Concrete `decide` verification: `PrudentBot` vs `MasochistBot` compiles to `□(□⊥) = {0, 1}`
in `FinCofin` by pure computation! -/
theorem prudentVsMasochist_finCofin_decide :
    ModalExpr.evalPure (α := FinCofin) Empty.elim
      (ModalExpr.sambinDeJonghFinOpt prudentVsMasochistExpr prudentVsMasochist_guarded 0) =
      ⟨false, {0, 1}⟩ := by
  rw [prudentVsMasochist_compiled_rfl.1]
  decide

end FinCofin

end Rati.Modal.Semantics
