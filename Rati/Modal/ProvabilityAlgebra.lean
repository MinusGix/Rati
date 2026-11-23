/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Provability Algebras (Intuitionistic & Classical GL)

This module defines an abstract algebraic formulation of Gödel–Löb provability logic
(`ProvabilityAlgebra`) over any `HeytingAlgebra`. Because it requires only a `HeytingAlgebra`
rather than a `BooleanAlgebra`, every theorem automatically applies both to classical provability
algebras (Magari algebras) and to intuitionistic / pointfree settings (frames and locales).

## Main definitions

* `Rati.Modal.ProvabilityAlgebra`: A `HeytingAlgebra` equipped with a provability operator `□`
  satisfying necessitation (`box_top`), meet-preservation (`box_inf`), and Löb's axiom (`box_lob`).
* `Rati.Modal.ProvabilityAlgebra.relBox`: Relativized provability `□[k] a := □(k ⇨ a)`,
  corresponding to adding an axiom `k` to the underlying theory.
* `Rati.Modal.ProvabilityAlgebra.boxCon`: Provability assuming consistency,
  `□₁a := □((□⊥)ᶜ ⇨ a)`.
* `Rati.Modal.StandardModel`: A sound truth evaluation reflecting provability
  (`eval (□a) ↔ a = ⊤`).
* `Rati.Modal.NatKripke`: A concrete nontrivial `ProvabilityAlgebra` on `Set ℕ` with
  `n ∈ □s ↔ ∀ m < n, m ∈ s`, together with a `StandardModel` built from `Filter.hyperfilter ℕ`.
-/

namespace Rati.Modal

/-- An algebraic model of Gödel–Löb provability logic (iGL / GL) over a Heyting algebra. -/
class ProvabilityAlgebra (α : Type*) extends HeytingAlgebra α where
  /-- The provability operator `□`. -/
  box : α → α
  /-- Necessitation: `⊤` is provable. -/
  box_top : box ⊤ = ⊤
  /-- Provability distributes over conjunction. -/
  box_inf (a b : α) : box (a ⊓ b) = box a ⊓ box b
  /-- Löb's axiom: `□(□a ⇨ a) ≤ □a`. -/
  box_lob (a : α) : box (box a ⇨ a) ≤ box a

namespace ProvabilityAlgebra

/-- Relativized provability `□[k] a := □(k ⇨ a)`, representing provability in the base theory
extended with axiom `k`. -/
def relBox {α : Type*} [Rati.Modal.ProvabilityAlgebra α] (k a : α) : α :=
  box (k ⇨ a)

/-- Provability assuming consistency of the base theory (`PA + Con(PA)`):
`□₁a := □((□⊥)ᶜ ⇨ a)`. -/
def boxCon {α : Type*} [Rati.Modal.ProvabilityAlgebra α] (a : α) : α :=
  relBox (box (⊥ : α))ᶜ a

scoped[Provability] prefix:75 "□" => Rati.Modal.ProvabilityAlgebra.box
scoped[Provability] notation:75 "□[" k "] " a:75 => Rati.Modal.ProvabilityAlgebra.relBox k a
scoped[Provability] prefix:75 "□₁" => Rati.Modal.ProvabilityAlgebra.boxCon

open scoped Provability

variable {α : Type*} [Rati.Modal.ProvabilityAlgebra α]

/-- Provability is monotone. -/
theorem box_mono : Monotone (box (α := α)) := by
  intro a b hab
  have h : □a = □a ⊓ □b := by
    rw [← box_inf, inf_eq_left.mpr hab]
  exact h.le.trans inf_le_right

/-- Distribution axiom K: `□(a ⇨ b) ≤ □a ⇨ □b`. -/
theorem box_himp (a b : α) : □(a ⇨ b) ≤ □a ⇨ □b := by
  rw [le_himp_iff, ← box_inf]
  exact box_mono himp_inf_le

/-- Transitivity axiom 4 (`□a ≤ □(□a)`), derived from K and Löb in any Heyting algebra. -/
theorem box_box (a : α) : □a ≤ □(□a) := by
  let b := a ⊓ □a
  have h1 : a ≤ □b ⇨ b := by
    rw [le_himp_iff]
    change a ⊓ □(a ⊓ □a) ≤ a ⊓ □a
    rw [box_inf]
    exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
  calc
    □a ≤ □(□b ⇨ b) := box_mono h1
    _ ≤ □b := box_lob b
    _ = □a ⊓ □(□a) := box_inf a (□a)
    _ ≤ □(□a) := inf_le_right

/-- Exact Löb equality: `□(□a ⇨ a) = □a`. -/
theorem box_lob_eq (a : α) : □(□a ⇨ a) = □a := by
  refine le_antisymm (box_lob a) (box_mono ?_)
  rw [le_himp_iff]
  exact inf_le_left

/-- Löb's rule: if `□a ≤ a`, then `a = ⊤`. -/
theorem lob_rule {a : α} (h : □a ≤ a) : a = ⊤ := by
  have h1 : (⊤ : α) ≤ □a ⇨ a := le_himp_iff.mpr (inf_le_right.trans h)
  have h2 : (⊤ : α) ≤ □a := by
    calc
      (⊤ : α) = □⊤ := box_top.symm
      _ ≤ □(□a ⇨ a) := box_mono h1
      _ ≤ □a := box_lob a
  exact eq_top_iff.mpr (h2.trans h)

/-- Conditional Löb's rule: if `b ⊓ □(b ⇨ a) ≤ a`, then `b ≤ a`. -/
theorem lob_le {a b : α} (h : b ⊓ □(b ⇨ a) ≤ a) : b ≤ a := by
  have h1 : □(b ⇨ a) ≤ b ⇨ a := by
    rw [le_himp_iff, inf_comm]
    exact h
  have h2 : b ⇨ a = ⊤ := lob_rule h1
  exact himp_eq_top_iff.mp h2

/-- Gödel's Second Incompleteness Theorem: `□(□⊥)ᶜ = □⊥`. -/
theorem godel_second_incompleteness : □(□(⊥ : α))ᶜ = □⊥ := by
  refine le_antisymm ?_ (box_mono bot_le)
  rw [← himp_bot]
  exact box_lob ⊥

/-- Iterated provability of `⊥` is monotone in the nesting depth. -/
theorem box_bot_le_box_box_bot : □(⊥ : α) ≤ □(□(⊥ : α)) :=
  box_box ⊥

/-- Any stronger inconsistency guard is still subsumed by `□⊥`: `□(□(□⊥))ᶜ = □⊥`. -/
theorem box_compl_box_box_bot : □(□(□(⊥ : α)))ᶜ = □⊥ := by
  refine le_antisymm ?_ (box_mono bot_le)
  calc
    □(□(□(⊥ : α)))ᶜ ≤ □(□(⊥ : α))ᶜ := box_mono (compl_le_compl box_bot_le_box_box_bot)
    _ = □⊥ := godel_second_incompleteness

/-! ### Relativized Provability & Consistency Hierarchy -/

theorem box_le_relBox (k a : α) : □a ≤ □[k] a :=
  box_mono (le_himp_iff.mpr inf_le_left)

theorem relBox_top (k : α) : □[k] (⊤ : α) = ⊤ := by
  simp [relBox, box_top]

theorem relBox_inf (k a b : α) : □[k] (a ⊓ b) = □[k] a ⊓ □[k] b := by
  simp [relBox, himp_inf_distrib, box_inf]

private theorem himp_himp_swap (x y z : α) : x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z) := by
  refine le_antisymm ?_ ?_
  · rw [le_himp_iff, le_himp_iff, inf_assoc, inf_comm y x, ← inf_assoc]
    exact (inf_le_inf_right y himp_inf_le).trans himp_inf_le
  · rw [le_himp_iff, le_himp_iff, inf_assoc, inf_comm x y, ← inf_assoc]
    exact (inf_le_inf_right x himp_inf_le).trans himp_inf_le

/-- Relativized provability `□[k]` satisfies Löb's axiom for every `k`. -/
theorem relBox_lob (k a : α) : □[k] (□[k] a ⇨ a) ≤ □[k] a := by
  unfold relBox
  rw [himp_himp_swap]
  exact box_lob (k ⇨ a)

/-- Adding an arbitrary axiom `k` produces a new `ProvabilityAlgebra` structure on `α`. -/
@[instance_reducible]
def relativize (k : α) : Rati.Modal.ProvabilityAlgebra α where
  toHeytingAlgebra := inferInstance
  box := relBox k
  box_top := relBox_top k
  box_inf := relBox_inf k
  box_lob := relBox_lob k

theorem relBox_mono (k : α) : Monotone (relBox k) :=
  @box_mono α (relativize k)

theorem relBox_lob_rule {k a : α} (h : □[k] a ≤ a) : a = ⊤ :=
  @lob_rule α (relativize k) a h

theorem box_le_boxCon (a : α) : □a ≤ □₁a :=
  box_le_relBox _ a

theorem boxCon_top : □₁(⊤ : α) = ⊤ :=
  relBox_top _

theorem boxCon_inf (a b : α) : □₁(a ⊓ b) = □₁a ⊓ □₁b :=
  relBox_inf _ a b

theorem boxCon_mono : Monotone (boxCon (α := α)) :=
  relBox_mono (□(⊥ : α))ᶜ

/-- `PA + Con(PA)` proves `Con(PA)`. -/
theorem boxCon_con : □₁(□(⊥ : α))ᶜ = ⊤ := by
  simp [boxCon, relBox, box_top]

/-- `□(□⊥) ≤ □₁⊥` holds in every Heyting provability algebra. -/
theorem box_box_bot_le_boxCon_bot : □(□(⊥ : α)) ≤ □₁(⊥ : α) := by
  apply box_mono
  rw [le_himp_iff]
  exact inf_compl_eq_bot.le

/-- The Gödel consistency hierarchy:
`boxLevel 0 = □`, `boxLevel (n + 1) = □[(boxLevel n ⊥)ᶜ]`. -/
def boxLevel : ℕ → α → α
  | 0 => box
  | n + 1 => fun a => □[(boxLevel n ⊥)ᶜ] a

theorem boxLevel_zero : boxLevel (α := α) 0 = box := rfl

theorem boxLevel_one : boxLevel (α := α) 1 = boxCon := by
  funext a
  rfl

end ProvabilityAlgebra

/-! ### Standard Models (Sound Truth Evaluations) -/

open scoped Provability

/-- A standard truth model for a `ProvabilityAlgebra` `α`: a Heyting-preserving truth predicate
that reflects provability (`eval (□a) ↔ a = ⊤`). -/
structure StandardModel (α : Type*) [ProvabilityAlgebra α] where
  /-- Ground truth evaluation of propositions in `α`. -/
  eval : α → Prop
  eval_top : eval ⊤
  eval_bot : ¬ eval ⊥
  eval_inf (a b : α) : eval (a ⊓ b) ↔ eval a ∧ eval b
  eval_sup (a b : α) : eval (a ⊔ b) ↔ eval a ∨ eval b
  eval_himp (a b : α) : eval (a ⇨ b) ↔ (eval a → eval b)
  /-- Reflection: `□a` is true in the standard model iff `a` is provable (`a = ⊤`). -/
  eval_box (a : α) : eval (□a) ↔ a = ⊤

namespace StandardModel

variable {α : Type*} [ProvabilityAlgebra α]

theorem eval_compl (M : StandardModel α) (a : α) : M.eval aᶜ ↔ ¬ M.eval a := by
  rw [← himp_bot, M.eval_himp]
  exact ⟨fun h ha => M.eval_bot (h ha), fun h ha => False.elim (h ha)⟩

/-- Soundness: every provable proposition (`a = ⊤`) is true in `M`. -/
theorem sound (M : StandardModel α) {a : α} (h : a = ⊤) : M.eval a :=
  h ▸ M.eval_top

/-- Truth of `□a` implies truth of `a`. -/
theorem eval_of_eval_box (M : StandardModel α) {a : α} (h : M.eval (□a)) : M.eval a :=
  M.sound ((M.eval_box a).mp h)

/-- Monotonicity of truth with respect to the algebra order. -/
theorem eval_mono (M : StandardModel α) {a b : α} (hab : a ≤ b) (ha : M.eval a) : M.eval b := by
  have h : a ⇨ b = ⊤ := himp_eq_top_iff.mpr hab
  exact (M.eval_himp a b).mp (M.sound h) ha

/-- Consistency: in any nontrivial provability algebra with a standard model, `□⊥` is false. -/
theorem not_eval_box_bot (M : StandardModel α) [Nontrivial α] : ¬ M.eval (□(⊥ : α)) := by
  rw [M.eval_box]
  exact bot_ne_top

/-- Iterated consistency: `□^[n + 1] ⊥` is false in the standard model for every `n`. -/
theorem not_eval_box_iterate_bot (M : StandardModel α) [Nontrivial α] :
    ∀ n : ℕ, ¬ M.eval (ProvabilityAlgebra.box^[n + 1] (⊥ : α))
  | 0 => M.not_eval_box_bot
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    intro h
    exact M.not_eval_box_iterate_bot n (M.eval_of_eval_box h)

/-- Relativized provability `□[k] a` is true in `M` iff `k ≤ a`. -/
theorem eval_relBox (M : StandardModel α) (k a : α) : M.eval (□[k] a) ↔ k ≤ a := by
  rw [ProvabilityAlgebra.relBox, M.eval_box, himp_eq_top_iff]

/-- Soundness of `PA + Con(PA)`: `□₁a` implies `a` in any nontrivial standard model. -/
theorem eval_of_eval_boxCon (M : StandardModel α) [Nontrivial α] {a : α}
    (h : M.eval (□₁a)) : M.eval a := by
  have hle : (□(⊥ : α))ᶜ ≤ a := (M.eval_relBox _ a).mp h
  exact M.eval_mono hle ((M.eval_compl _).mpr M.not_eval_box_bot)

/-- `PA + Con(PA)` is consistent in any nontrivial standard model. -/
theorem not_eval_boxCon_bot (M : StandardModel α) [Nontrivial α] : ¬ M.eval (□₁(⊥ : α)) :=
  fun h => M.eval_bot (M.eval_of_eval_boxCon h)

end StandardModel

/-! ### Concrete Model: Converse Well-Founded Kripke Frame on `ℕ` -/

/-- A concrete nontrivial `ProvabilityAlgebra` given by `Set ℕ` with the converse `<` Kripke
accessibility relation: `n ∈ □s ↔ ∀ m < n, m ∈ s`. Löb's axiom is strong induction on `ℕ`. -/
structure NatKripke where
  /-- Underlying subset of `ℕ`. -/
  toSet : Set ℕ
deriving Inhabited

namespace NatKripke

@[ext]
theorem ext {a b : NatKripke} (h : a.toSet = b.toSet) : a = b := by
  cases a; cases b; congr

instance : Nontrivial NatKripke :=
  ⟨⟨⟨∅⟩, ⟨Set.univ⟩, fun h => Set.empty_ne_univ (congrArg toSet h)⟩⟩

instance : HeytingAlgebra NatKripke where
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

instance : ProvabilityAlgebra NatKripke where
  box a := ⟨{n | ∀ m < n, m ∈ a.toSet}⟩
  box_top := by
    ext n
    simp [Top.top]
  box_inf a b := by
    ext n
    change (∀ m < n, m ∈ a.toSet ∩ b.toSet) ↔
      (∀ m < n, m ∈ a.toSet) ∧ (∀ m < n, m ∈ b.toSet)
    exact ⟨fun h => ⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2⟩,
      fun ⟨ha, hb⟩ m hm => ⟨ha m hm, hb m hm⟩⟩
  box_lob a := by
    intro n hn m hmn
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hm := hn m hmn
      rcases hm with hnot | hmem
      · exfalso
        apply hnot
        intro k hkm
        exact ih k hkm (hkm.trans hmn)
      · exact hmem

/-- A concrete `StandardModel` for `NatKripke`, constructed using `Filter.hyperfilter ℕ`. -/
noncomputable def standardModel : StandardModel NatKripke where
  eval a := a.toSet ∈ Filter.hyperfilter ℕ
  eval_top := Filter.univ_mem
  eval_bot := Filter.empty_notMem _
  eval_inf a b := Filter.inter_mem_iff
  eval_sup a b := Ultrafilter.union_mem_iff
  eval_himp a b := by
    change (a.toSetᶜ ∪ b.toSet) ∈ Filter.hyperfilter ℕ ↔
      (a.toSet ∈ Filter.hyperfilter ℕ → b.toSet ∈ Filter.hyperfilter ℕ)
    rw [Ultrafilter.union_mem_iff, Ultrafilter.compl_mem_iff_notMem]
    tauto
  eval_box a := by
    constructor
    · intro hbox
      by_contra hne
      have hne' : a.toSet ≠ Set.univ := fun hs => hne (ext hs)
      obtain ⟨k, hk⟩ : ∃ k, k ∉ a.toSet := by
        by_contra hall
        push Not at hall
        exact hne' (Set.eq_univ_of_forall hall)
      have hsub : (□a).toSet ⊆ (Finset.range (k + 1) : Set ℕ) := by
        intro n hn
        refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
        by_contra hlt
        exact hk (hn k (Nat.lt_of_succ_le (Nat.le_of_not_lt hlt)))
      have hfin : (□a).toSet.Finite := (Finset.finite_toSet _).subset hsub
      exact hfin.notMem_hyperfilter hbox
    · intro h
      rw [h, ProvabilityAlgebra.box_top]
      exact Filter.univ_mem

end NatKripke

end Rati.Modal
