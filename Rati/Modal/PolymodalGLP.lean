/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.SetTheory.Cardinal.Regular
import Rati.Modal.ProvabilityAlgebra

/-!
# Japaridze's Polymodal Provability Logic (`GLP`), Topological Models, & Graded Modal Agents

This module extends `Rati.Modal.ProvabilityAlgebra` from unimodal Gödel–Löb logic (`GL`) to
**Japaridze's Polymodal Provability Logic (`GLP`)**, with graded provability operators `gbox n`
(`n : ℕ`) corresponding to the reflection / `ω`-rule hierarchy:

## Architecture & Main Results

1. **§1 `GLPAlgebra` & Core Polymodal Provability Theorems**:
   * `GLPAlgebra α`: `HeytingAlgebra α` equipped with `gbox : ℕ → α → α` where every level `n`
     satisfies necessitation (`gbox_top`), meet-preservation (`gbox_inf`), and Löb's axiom
     (`gbox_lob`), linked across levels by Japaridze monotonicity (`m ≤ n → gbox m a ≤ gbox n a`)
     and Japaridze negative introspection (`m < n → (gbox m a)ᶜ ≤ gbox n (gbox m a)ᶜ`).
   * `GLPAlgebra.atLevel n`: canonical `ProvabilityAlgebra α` instance at every level `n : ℕ`.
   * **`glp_pos_intro`**: Positive introspection across levels
     (`m ≤ n → gbox m a ≤ gbox n (gbox m a)`).
   * **`glp_higher_proves_lower_con`** & **`glp_higher_unconditionally_proves_lower_con`**:
     For `m < n`, `(gbox m ⊥)ᶜ ≤ gbox n (gbox m ⊥)ᶜ`, and in any classical `GLPAlgebra`
     (`∀ a, a ⊔ aᶜ = ⊤`), **`gbox n (gbox m ⊥)ᶜ = ⊤`** unconditionally!
   * **`glp_con_hierarchy_strict`**: In any classical `GLPAlgebra`, whenever `m < n` and level `n`
     is consistent (`gbox n ⊥ ≠ ⊤`), **`gbox m ⊥ < gbox n ⊥` strictly**!

2. **§2 Kripke Incompleteness Theorem for `GLP` (`glp_kripke_incompleteness`)**:
   * Formalizes the classic theorem of Japaridze / Ignatiev / Beklemishev: NO Kripke frame
     `(W, R : ℕ → W → W → Prop)` can validate `GLP` with a nonempty relation `R n` for `n ≥ 1`
     (hence every Kripke model of `GLP` collapses `kripkeBox (R n) ∅ = Set.univ`).

3. **§3 Concrete Non-Degenerate `GLPAlgebra` Models**:
   * **Model 1 (`WithTopNatGLP`)**: Concrete Heyting `GLPAlgebra` on `WithTop ℕ` with
     `gbox n a = a + (n + 1)`, proving **ALL `ω` levels strictly separated**:
     `∀ m < n, gbox m ⊥ < gbox n ⊥` and `∀ n, gbox n ⊥ < ⊤`!
   * **Model 2 (`TopoGLP`, Beklemishev–Gabelaia Topological Semantics)**:
     For EVERY well-ordered type `(W, <)`, the recursive scattered-space co-derivative topologies
     `glpOpen n` turn the full powerset `TopoGLP W` into a **classical (`a ⊔ aᶜ = ⊤`)
     `GLPAlgebra`**! Instantiating at `W := Set.Iic (Cardinal.aleph 1).ord` (`ω₁ + 1`) and proving
     the regular-cardinal club lemma (`omega1_glp_strict_classical_separation`) gives a **concrete
     classical Boolean `GLPAlgebra`** strictly separating `⊥ < gbox 0 ⊥ < gbox 1 ⊥ < ⊤`
     (bypassing Kripke incompleteness!).

4. **§4 Graded Reflection-Strength Modal Agents (`GradedFairBot` & `GradedPrudentBot`)**:
   * `IsGradedFairBot coop n F`: level-`n` FairBot (`coop F B = gbox n (coop F B ⇨ coop B F)`).
   * **`gradedFairBot_mutual_coop`**: Any two `GradedFairBot`s at arbitrary heterogeneous levels
     `m, n : ℕ` provably achieve mutual cooperation (`coop F₁ F₂ = ⊤ ∧ coop F₂ F₁ = ⊤`)!
   * **`gradedPrudentBot_cooperates_with_lower_fair`**: In any classical `GLPAlgebra`, a level-`n`
     `GradedPrudentBot` detects and defects against `DefectBot` and `CooperateBot`, uses Japaridze
     reflection (`gbox n (coop F D)ᶜ = ⊤`) to verify a level-`m` `GradedFairBot` (`m < n`), and
     provably achieves **unconditional mutual cooperation** `coop P F = ⊤ ∧ coop F P = ⊤`!
-/

namespace Rati.Modal.PolymodalGLP

open Rati.Modal Rati.Modal.ProvabilityAlgebra

/-! ## §1 `GLPAlgebra` & Core Polymodal Provability Theorems -/

/-- An algebraic model of **Japaridze's Polymodal Provability Logic (`GLP`)** over any
`HeytingAlgebra` (covering both intuitionistic and classical Boolean algebras). -/
class GLPAlgebra (α : Type*) extends HeytingAlgebra α where
  /-- Level-`n` provability modality `[n] a`. -/
  gbox : ℕ → α → α
  /-- Necessitation at every level `n`: `[n] ⊤ = ⊤`. -/
  gbox_top (n : ℕ) : gbox n ⊤ = ⊤
  /-- Meet-preservation at every level `n`: `[n](a ⊓ b) = [n] a ⊓ [n] b`. -/
  gbox_inf (n : ℕ) (a b : α) : gbox n (a ⊓ b) = gbox n a ⊓ gbox n b
  /-- Löb's axiom at every level `n`: `[n]([n] a ⇨ a) ≤ [n] a`. -/
  gbox_lob (n : ℕ) (a : α) : gbox n (gbox n a ⇨ a) ≤ gbox n a
  /-- Japaridze monotonicity across levels: `m ≤ n → [m] a ≤ [n] a`. -/
  gbox_mono_level {m n : ℕ} (h : m ≤ n) (a : α) : gbox m a ≤ gbox n a
  /-- Japaridze negative introspection: `m < n → ([m] a)ᶜ ≤ [n] ([m] a)ᶜ`. -/
  gbox_neg_intro {m n : ℕ} (h : m < n) (a : α) : (gbox m a)ᶜ ≤ gbox n (gbox m a)ᶜ

namespace GLPAlgebra

variable {α : Type*} [GLPAlgebra α]

/-- Level-`n` provability induces a standard `ProvabilityAlgebra α` instance. -/
@[instance_reducible]
def atLevel (n : ℕ) : ProvabilityAlgebra α where
  toHeytingAlgebra := inferInstance
  box := gbox n
  box_top := gbox_top n
  box_inf := gbox_inf n
  box_lob := gbox_lob n

theorem gbox_mono (n : ℕ) : Monotone (gbox (α := α) n) :=
  letI := atLevel (α := α) n
  ProvabilityAlgebra.box_mono

theorem gbox_himp (n : ℕ) (a b : α) : gbox n (a ⇨ b) ≤ gbox n a ⇨ gbox n b :=
  letI := atLevel (α := α) n
  ProvabilityAlgebra.box_himp a b

theorem gbox_box (n : ℕ) (a : α) : gbox n a ≤ gbox n (gbox n a) :=
  letI := atLevel (α := α) n
  ProvabilityAlgebra.box_box a

theorem gbox_lob_eq (n : ℕ) (a : α) : gbox n (gbox n a ⇨ a) = gbox n a :=
  letI := atLevel (α := α) n
  ProvabilityAlgebra.box_lob_eq a

theorem gbox_lob_rule (n : ℕ) {a : α} (h : gbox n a ≤ a) : a = ⊤ :=
  letI := atLevel (α := α) n
  ProvabilityAlgebra.lob_rule h

theorem gbox_lob_le (n : ℕ) {a b : α} (h : b ⊓ gbox n (b ⇨ a) ≤ a) : b ≤ a :=
  letI := atLevel (α := α) n
  ProvabilityAlgebra.lob_le h

theorem glp_godel_second (n : ℕ) : gbox n (gbox n (⊥ : α))ᶜ = gbox n ⊥ :=
  letI := atLevel (α := α) n
  ProvabilityAlgebra.godel_second_incompleteness

/-- **Positive Introspection Across Levels (`glp_pos_intro`)**:
For `m ≤ n`, `[m] a ≤ [n] ([m] a)`. -/
theorem glp_pos_intro {m n : ℕ} (h : m ≤ n) (a : α) :
    gbox m a ≤ gbox n (gbox m a) :=
  (gbox_box m a).trans (gbox_mono_level h (gbox m a))

/-- **Higher-Level Consistency Reflection (`glp_higher_proves_lower_con`)**:
For `m < n`, `([m] ⊥)ᶜ ≤ [n] ([m] ⊥)ᶜ` — level `n` proves the consistency of level `m` whenever
level `m` is consistent! -/
theorem glp_higher_proves_lower_con {m n : ℕ} (h : m < n) :
    (gbox m (⊥ : α))ᶜ ≤ gbox n (gbox m (⊥ : α))ᶜ :=
  gbox_neg_intro h ⊥

/-- **Japaridze's Unconditional Consistency Reflection
(`glp_higher_unconditionally_proves_lower_con`)**:
In any classical `GLPAlgebra` (`∀ a, a ⊔ aᶜ = ⊤`), for EVERY `m < n`, level `n` **unconditionally**
proves the consistency of level `m`: **`[n] ([m] ⊥)ᶜ = ⊤`**! -/
theorem glp_higher_unconditionally_proves_lower_con (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤)
    {m n : ℕ} (h : m < n) :
    gbox n (gbox m (⊥ : α))ᶜ = ⊤ := by
  apply eq_top_iff.mpr
  rw [← hcompl (gbox m ⊥)]
  exact sup_le ((gbox_mono_level h.le ⊥).trans (gbox_mono n bot_le)) (gbox_neg_intro h ⊥)

/-- **Strict Consistency Hierarchy (`glp_con_hierarchy_strict`)**:
In any classical `GLPAlgebra` (`∀ a, a ⊔ aᶜ = ⊤`), whenever `m < n` and level `n` is consistent
(`gbox n ⊥ ≠ ⊤`), we have the strict inequality `gbox m ⊥ < gbox n ⊥`! -/
theorem glp_con_hierarchy_strict (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤)
    {m n : ℕ} (h : m < n) (hcon : gbox n (⊥ : α) ≠ ⊤) :
    gbox m (⊥ : α) < gbox n (⊥ : α) := by
  refine lt_of_le_of_ne (gbox_mono_level h.le ⊥) ?_
  intro heq
  have hneg : (gbox n (⊥ : α))ᶜ ≤ gbox n (⊥ : α) := by
    calc (gbox n (⊥ : α))ᶜ = (gbox m (⊥ : α))ᶜ := by rw [heq]
      _ ≤ gbox n (gbox m (⊥ : α))ᶜ := gbox_neg_intro h ⊥
      _ = gbox n (gbox n (⊥ : α))ᶜ := by rw [heq]
      _ = gbox n ⊥ := glp_godel_second n
  have htop : (⊤ : α) ≤ gbox n ⊥ := by
    rw [← hcompl (gbox n ⊥)]
    exact sup_le le_rfl hneg
  exact hcon (eq_top_iff.mpr htop)

/-- If level `n` is inconsistent (`gbox n ⊥ = ⊤`), then every higher level `k ≥ n` proves every
proposition `a` (`gbox k a = ⊤`). -/
theorem glp_inconsistent_upward {n k : ℕ} (h : n ≤ k) (hinc : gbox n (⊥ : α) = ⊤) (a : α) :
    gbox k a = ⊤ :=
  eq_top_iff.mpr (hinc ▸ (gbox_mono_level h ⊥).trans (gbox_mono k bot_le))

end GLPAlgebra

/-! ## §2 Kripke Incompleteness Theorem for `GLP` -/

section KripkeIncompleteness

/-- Kripke-frame box operator for accessibility relation `R : W → W → Prop`:
`w ∈ kripkeBox R A ↔ ∀ u, R u w → u ∈ A`. -/
def kripkeBox {W : Type*} (R : W → W → Prop) (A : Set W) : Set W :=
  { w | ∀ u, R u w → u ∈ A }

/-- **Kripke Incompleteness Theorem for `GLP` (`glp_kripke_incompleteness`)**:
Formalizes the classic theorem of Japaridze / Ignatiev / Beklemishev: if a Kripke frame
`(W, R : ℕ → W → W → Prop)` validates the `GLP` axioms (Löb at level `0`, monotonicity
`[0] A ⊆ [n] A`, and negative introspection `([0] A)ᶜ ⊆ [n] ([0] A)ᶜ` for `n ≥ 1`), then
**`R n` MUST BE EMPTY for every `n ≥ 1`** (hence `kripkeBox (R n) ∅ = Set.univ`)! -/
theorem glp_kripke_incompleteness {W : Type*} (R : ℕ → W → W → Prop)
    (hlob0 : ∀ A : Set W, kripkeBox (R 0) ((kripkeBox (R 0) A)ᶜ ∪ A) ⊆ kripkeBox (R 0) A)
    (hmono : ∀ {m n : ℕ}, m ≤ n → ∀ A : Set W, kripkeBox (R m) A ⊆ kripkeBox (R n) A)
    (hneg : ∀ {m n : ℕ}, m < n → ∀ A : Set W,
      (kripkeBox (R m) A)ᶜ ⊆ kripkeBox (R n) (kripkeBox (R m) A)ᶜ)
    {n : ℕ} (hn : 0 < n) :
    (∀ u w, ¬ R n u w) ∧ kripkeBox (R n) ∅ = Set.univ := by
  have hirrefl0 : ∀ u : W, ¬ R 0 u u := by
    intro u hruu
    have hmem : u ∈ kripkeBox (R 0) ((kripkeBox (R 0) ({u}ᶜ))ᶜ ∪ ({u}ᶜ)) := by
      intro v hrvu
      by_cases hvu : v = u
      · subst hvu
        left
        intro hbox
        exact hbox v hruu rfl
      · right; exact hvu
    exact hlob0 ({u}ᶜ) hmem u hruu rfl
  have hsub : ∀ u w, R n u w → R 0 u w := by
    intro u w hruw
    by_contra hnot
    have hw : w ∈ kripkeBox (R 0) ({u}ᶜ) := fun v hrv heq => by
      subst heq; exact hnot hrv
    exact hmono (Nat.zero_le n) ({u}ᶜ) hw u hruw rfl
  have hempty : ∀ u w, ¬ R n u w := by
    intro u w hruw
    have h0 : R 0 u w := hsub u w hruw
    have hw_neg : w ∈ (kripkeBox (R 0) ({u}ᶜ))ᶜ := fun hbox => hbox u h0 rfl
    have hu_neg : u ∈ (kripkeBox (R 0) ({u}ᶜ))ᶜ := hneg hn ({u}ᶜ) hw_neg u hruw
    exact hu_neg fun v hrv heq => by subst heq; exact hirrefl0 v hrv
  refine ⟨hempty, ?_⟩
  ext w
  simp only [kripkeBox, Set.mem_ofPred_eq, Set.mem_empty_iff_false, Set.mem_univ, iff_true]
  intro u hruw
  exact hempty u w hruw

end KripkeIncompleteness

/-! ## §3 Concrete Non-Degenerate `GLPAlgebra` Models -/

section ConcreteModels

/-! ### §3.1 Model 1: Infinite-Level Heyting `GLPAlgebra` on `WithTop ℕ` -/

/-- Wrapper around `WithTop ℕ` carrying a concrete non-degenerate Heyting `GLPAlgebra` with
`gbox n a = a + (n + 1)` — strictly separating ALL `ω` consistency levels `gbox n ⊥`! -/
structure WithTopNatGLP where
  val : WithTop ℕ
  deriving DecidableEq

namespace WithTopNatGLP

instance : LinearOrder WithTopNatGLP :=
  LinearOrder.lift' WithTopNatGLP.val fun a b h => by cases a; cases b; congr

instance : BoundedOrder WithTopNatGLP where
  top := ⟨⊤⟩
  bot := ⟨(0 : ℕ)⟩
  le_top a := le_top (α := WithTop ℕ) (a := a.val)
  bot_le a := by
    change ((0 : ℕ) : WithTop ℕ) ≤ a.val
    cases h : a.val with
    | top => exact le_top
    | coe k => exact WithTop.coe_le_coe.mpr (Nat.zero_le k)

/-- Gödel–Heyting implication on the linear order `WithTopNatGLP`:
`a ⇨ b = if a ≤ b then ⊤ else b`. -/
instance : HeytingAlgebra WithTopNatGLP where
  himp a b := if a ≤ b then ⊤ else b
  le_himp_iff a b c := by
    change a ≤ (if b ≤ c then ⊤ else c) ↔ a ⊓ b ≤ c
    split_ifs with hbc
    · simp only [le_top, true_iff]
      exact inf_le_right.trans hbc
    · constructor
      · intro hac; exact inf_le_left.trans hac
      · intro hinf
        rcases le_total a b with hab | hba
        · rwa [inf_eq_left.mpr hab] at hinf
        · rw [inf_eq_right.mpr hba] at hinf
          exact absurd hinf hbc
  compl a := if a ≤ ⊥ then ⊤ else ⊥
  himp_bot a := rfl

/-- Graded provability on `WithTopNatGLP`: `gbox n a = a + (n + 1)`. -/
def gboxFn (n : ℕ) (a : WithTopNatGLP) : WithTopNatGLP :=
  ⟨a.val + ((n + 1 : ℕ) : WithTop ℕ)⟩

theorem gboxFn_le_iff (n : ℕ) (a b : WithTopNatGLP) :
    gboxFn n a ≤ gboxFn n b ↔ a ≤ b := by
  change a.val + ((n + 1 : ℕ) : WithTop ℕ) ≤ b.val + ((n + 1 : ℕ) : WithTop ℕ) ↔ a.val ≤ b.val
  cases ha : a.val <;> cases hb : b.val <;> simp

theorem lt_gboxFn {a : WithTopNatGLP} (ha : a ≠ ⊤) (n : ℕ) : a < gboxFn n a := by
  change a.val < a.val + ((n + 1 : ℕ) : WithTop ℕ)
  cases h : a.val with
  | top => exact absurd (by cases a; simp_all [Top.top]) ha
  | coe k =>
    change ((k : ℕ) : WithTop ℕ) < ((k + (n + 1) : ℕ) : WithTop ℕ)
    norm_cast
    omega

/-- Concrete `GLPAlgebra` instance on `WithTopNatGLP`! -/
instance : GLPAlgebra WithTopNatGLP where
  gbox := gboxFn
  gbox_top n := by
    apply congrArg WithTopNatGLP.mk
    change (⊤ : WithTop ℕ) + ((n + 1 : ℕ) : WithTop ℕ) = ⊤
    simp
  gbox_inf n a b := by
    rcases le_total a b with hab | hba
    · rw [inf_eq_left.mpr hab, inf_eq_left.mpr ((gboxFn_le_iff n a b).mpr hab)]
    · rw [inf_eq_right.mpr hba, inf_eq_right.mpr ((gboxFn_le_iff n b a).mpr hba)]
  gbox_lob n a := by
    by_cases ha : a = ⊤
    · subst ha; exact le_top
    · have hlt : a < gboxFn n a := lt_gboxFn ha n
      have hnot : ¬ gboxFn n a ≤ a := not_le.mpr hlt
      have hhimp : gboxFn n a ⇨ a = a := by
        change (if gboxFn n a ≤ a then ⊤ else a) = a
        simp only [hnot, ↓reduceIte]
      rw [hhimp]
  gbox_mono_level {m n} h a := by
    change a.val + ((m + 1 : ℕ) : WithTop ℕ) ≤ a.val + ((n + 1 : ℕ) : WithTop ℕ)
    cases a.val with
    | top => simp
    | coe k =>
      change ((k + (m + 1) : ℕ) : WithTop ℕ) ≤ ((k + (n + 1) : ℕ) : WithTop ℕ)
      norm_cast
      omega
  gbox_neg_intro {m n} _ a := by
    have hnot : ¬ gboxFn m a ≤ ⊥ := by
      change ¬ a.val + ((m + 1 : ℕ) : WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ)
      cases a.val with
      | top => simp
      | coe k =>
        change ¬ ((k + (m + 1) : ℕ) : WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ)
        norm_cast
        omega
    have hbot : (gboxFn m a)ᶜ = ⊥ := by
      change (if gboxFn m a ≤ ⊥ then ⊤ else ⊥) = ⊥
      simp only [hnot, ↓reduceIte]
    rw [hbot]
    exact bot_le

/-- **Strict Infinite Consistency Separation in `WithTopNatGLP`**:
All `ω` levels `gbox n ⊥` are strictly increasing and strictly below `⊤`! -/
theorem gbox_bot_strict_hierarchy :
    (∀ m n : ℕ, m < n →
      GLPAlgebra.gbox m (⊥ : WithTopNatGLP) < GLPAlgebra.gbox n (⊥ : WithTopNatGLP)) ∧
    (∀ n : ℕ, GLPAlgebra.gbox n (⊥ : WithTopNatGLP) < ⊤) := by
  constructor
  · intro m n hmn
    change ((0 + (m + 1) : ℕ) : WithTop ℕ) < ((0 + (n + 1) : ℕ) : WithTop ℕ)
    norm_cast
    omega
  · intro n
    change ((0 + (n + 1) : ℕ) : WithTop ℕ) < (⊤ : WithTop ℕ)
    exact WithTop.coe_lt_top _

end WithTopNatGLP

/-! ### §3.2 Model 2: Beklemishev–Gabelaia Classical Boolean Topological `GLPAlgebra` -/

/-- Topology generated by a subbasis `B : Set (Set W)` (strictly positive inductive closure under
`Set.univ`, finite intersection, and arbitrary union). -/
inductive GenOpen {W : Type*} (B : Set (Set W)) : Set W → Prop
  | of_base {U : Set W} (h : U ∈ B) : GenOpen B U
  | univ : GenOpen B Set.univ
  | inter {U V : Set W} (hU : GenOpen B U) (hV : GenOpen B V) : GenOpen B (U ∩ V)
  | sUnion {ℱ : Set (Set W)} (hℱ : ∀ U ∈ ℱ, GenOpen B U) : GenOpen B (⋃₀ ℱ)

/-- Recursive Beklemishev–Gabelaia `n`-th order scattered topology on any linear order `(W, <)`:
- `glpOpen 0 U`: left-order open (`∀ x ∈ U, (∀ y, ¬ y < x) ∨ ∃ y < x, ∀ z, y < z → z ≤ x → z ∈ U`).
- `glpOpen (n + 1)`: topology generated by `glpOpen n` together with all `n`-th Cantor–Bendixson
  derived sets `{ x | ∀ O, glpOpen n O → x ∈ O → ∃ y ∈ O, y ≠ x ∧ y ∈ S }`! -/
def glpOpen {W : Type*} [LinearOrder W] : ℕ → Set W → Prop
  | 0, U => ∀ x ∈ U, (∀ y, ¬ y < x) ∨ ∃ y < x, ∀ z, y < z → z ≤ x → z ∈ U
  | n + 1, U =>
      GenOpen ({ V | glpOpen n V } ∪
        { V | ∃ S : Set W, V = { x | ∀ O, glpOpen n O → x ∈ O → ∃ y ∈ O, y ≠ x ∧ y ∈ S } }) U

/-- `n`-th topological co-derivative (provability operator) on `Set W`:
`x ∈ topoBox n A ↔ ∃ U, glpOpen n U ∧ x ∈ U ∧ ∀ y ∈ U, y ≠ x → y ∈ A`. -/
def topoBox {W : Type*} [LinearOrder W] (n : ℕ) (A : Set W) : Set W :=
  { x | ∃ U, glpOpen n U ∧ x ∈ U ∧ ∀ y ∈ U, y ≠ x → y ∈ A }

/-- `n`-th Cantor–Bendixson derived set `d_n(S) = (topoBox n Sᶜ)ᶜ`. -/
def glpDeriv {W : Type*} [LinearOrder W] (n : ℕ) (S : Set W) : Set W :=
  { x | ∀ O, glpOpen n O → x ∈ O → ∃ y ∈ O, y ≠ x ∧ y ∈ S }

theorem glpOpen_univ {W : Type*} [LinearOrder W] : ∀ n : ℕ, glpOpen n (Set.univ : Set W)
  | 0 => fun x _ => by
      by_cases h : ∀ y, ¬ y < x
      · exact Or.inl h
      · push Not at h; rcases h with ⟨y, hy⟩; exact Or.inr ⟨y, hy, fun _ _ _ => trivial⟩
  | _ + 1 => GenOpen.univ

theorem glpOpen_inter {W : Type*} [LinearOrder W] :
    ∀ {n : ℕ} {U V : Set W}, glpOpen n U → glpOpen n V → glpOpen n (U ∩ V)
  | 0, _, _, hU, hV => fun x ⟨hxU, hxV⟩ => by
      rcases hU x hxU with hmin | ⟨y₁, hy₁, hsub₁⟩
      · exact Or.inl hmin
      · rcases hV x hxV with hmin | ⟨y₂, hy₂, hsub₂⟩
        · exact Or.inl hmin
        · refine Or.inr ⟨max y₁ y₂, max_lt hy₁ hy₂, fun z hz hzx => ?_⟩
          exact ⟨hsub₁ z (lt_of_le_of_lt (le_max_left _ _) hz) hzx,
            hsub₂ z (lt_of_le_of_lt (le_max_right _ _) hz) hzx⟩
  | _ + 1, _, _, hU, hV => GenOpen.inter hU hV

theorem glpOpen_lift {W : Type*} [LinearOrder W] {n : ℕ} {U : Set W}
    (hU : glpOpen n U) : glpOpen (n + 1) U :=
  GenOpen.of_base (Or.inl hU)

theorem glpOpen_mono_level {W : Type*} [LinearOrder W] {m n : ℕ} (h : m ≤ n) {U : Set W}
    (hU : glpOpen m U) : glpOpen n U := by
  induction h with
  | refl => exact hU
  | step _ ih => exact glpOpen_lift ih

theorem glpOpen_deriv {W : Type*} [LinearOrder W] (n : ℕ) (S : Set W) :
    glpOpen (n + 1) (glpDeriv n S) :=
  GenOpen.of_base (Or.inr ⟨S, rfl⟩)

theorem glpOpen_Iic {W : Type*} [LinearOrder W] (n : ℕ) (x : W) :
    glpOpen n (Set.Iic x) := by
  apply glpOpen_mono_level (Nat.zero_le n)
  intro u hu
  by_cases h : ∀ y, ¬ y < u
  · exact Or.inl h
  · push Not at h; rcases h with ⟨y, hy⟩
    exact Or.inr ⟨y, hy, fun z _ hzu => le_trans hzu hu⟩

theorem glpOpen_Ioc {W : Type*} [LinearOrder W] (n : ℕ) (y x : W) :
    glpOpen n (Set.Ioc y x) := by
  apply glpOpen_mono_level (Nat.zero_le n)
  intro u hu
  exact Or.inr ⟨y, hu.1, fun z hyz hzu => ⟨hyz, le_trans hzu hu.2⟩⟩

theorem topoBox_compl_eq_deriv {W : Type*} [LinearOrder W] (n : ℕ) (A : Set W) :
    (topoBox n A)ᶜ = glpDeriv n Aᶜ := by
  ext x
  change (¬ ∃ U, glpOpen n U ∧ x ∈ U ∧ ∀ y ∈ U, y ≠ x → y ∈ A) ↔
    (∀ O, glpOpen n O → x ∈ O → ∃ y ∈ O, y ≠ x ∧ y ∉ A)
  push Not
  rfl

/-- **Wrapper for the Classical Boolean Beklemishev–Gabelaia Topological `GLPAlgebra` on `Set W`**
for ANY well-ordered type `(W, <)`. -/
structure TopoGLP (W : Type*) where
  toSet : Set W

namespace TopoGLP

@[ext]
theorem ext {W : Type*} {a b : TopoGLP W} (h : a.toSet = b.toSet) : a = b := by
  cases a; cases b; congr

instance {W : Type*} : HeytingAlgebra (TopoGLP W) where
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

/-- `TopoGLP W` is classical (complemented Boolean algebra): `a ⊔ aᶜ = ⊤`. -/
theorem compl_sup {W : Type*} (a : TopoGLP W) : a ⊔ aᶜ = ⊤ := by
  ext x
  change x ∈ a.toSet ∪ a.toSetᶜ ↔ x ∈ Set.univ
  simp

variable {W : Type*} [LinearOrder W] [WellFoundedLT W]

/-- **Beklemishev–Gabelaia Classical Boolean `GLPAlgebra` Instance on `TopoGLP W`**!
Every single `GLP` axiom (including Löb at every level `n` and Japaridze negative introspection
across all `m < n`) holds unconditionally on ANY well-ordered space `(W, <)`! -/
instance : GLPAlgebra (TopoGLP W) where
  gbox n a := ⟨topoBox n a.toSet⟩
  gbox_top n := by
    ext x
    change x ∈ topoBox n Set.univ ↔ x ∈ Set.univ
    simp only [Set.mem_univ, iff_true]
    exact ⟨Set.univ, glpOpen_univ n, trivial, fun _ _ _ => trivial⟩
  gbox_inf n a b := by
    ext x
    change x ∈ topoBox n (a.toSet ∩ b.toSet) ↔ x ∈ topoBox n a.toSet ∩ topoBox n b.toSet
    constructor
    · rintro ⟨U, hU, hxU, hsub⟩
      exact ⟨⟨U, hU, hxU, fun y hy hne => (hsub y hy hne).1⟩,
        ⟨U, hU, hxU, fun y hy hne => (hsub y hy hne).2⟩⟩
    · rintro ⟨⟨U, hU, hxU, hA⟩, ⟨V, hV, hxV, hB⟩⟩
      exact ⟨U ∩ V, glpOpen_inter hU hV, ⟨hxU, hxV⟩,
        fun y hy hne => ⟨hA y hy.1 hne, hB y hy.2 hne⟩⟩
  gbox_lob n a := by
    intro x hx
    rcases hx with ⟨U, hU, hxU, hsub⟩
    let U' : Set W := U ∩ Set.Iic x
    have hU' : glpOpen n U' := glpOpen_inter hU (glpOpen_Iic n x)
    refine ⟨U', hU', ⟨hxU, le_rfl⟩, fun y hyU' hne => ?_⟩
    by_contra hyA
    let S : Set W := { z | z ∈ U' ∧ z ≠ x ∧ z ∉ a.toSet }
    have hSne : S.Nonempty := ⟨y, hyU', hne, hyA⟩
    let z₀ : W := wellFounded_lt.min S hSne
    have hz₀_mem : z₀ ∈ S := wellFounded_lt.min_mem S hSne
    have hz₀_lt_x : z₀ < x := lt_of_le_of_ne hz₀_mem.1.2 hz₀_mem.2.1
    have hz₀_box : z₀ ∈ topoBox n a.toSet := by
      refine ⟨U' ∩ Set.Iic z₀, glpOpen_inter hU' (glpOpen_Iic n z₀), ⟨hz₀_mem.1, le_rfl⟩,
        fun w hw hwne => ?_⟩
      by_contra hwA
      have hwlt : w < z₀ := lt_of_le_of_ne hw.2 hwne
      have hw_ne_x : w ≠ x := ne_of_lt (lt_trans hwlt hz₀_lt_x)
      exact wellFounded_lt.not_lt_min S ⟨hw.1, hw_ne_x, hwA⟩ hwlt
    have hstep := hsub z₀ hz₀_mem.1.1 hz₀_mem.2.1
    change z₀ ∈ (topoBox n a.toSet)ᶜ ∪ a.toSet at hstep
    rcases hstep with hnot | hin
    · exact hnot hz₀_box
    · exact hz₀_mem.2.2 hin
  gbox_mono_level {m n} h a := fun x ⟨U, hU, hxU, hsub⟩ =>
    ⟨U, glpOpen_mono_level h hU, hxU, hsub⟩
  gbox_neg_intro {m n} h a := by
    intro x hx
    have hopen : glpOpen n (topoBox m a.toSet)ᶜ := by
      rw [topoBox_compl_eq_deriv]
      exact glpOpen_mono_level (Nat.succ_le_of_lt h) (glpOpen_deriv m a.toSetᶜ)
    exact ⟨(topoBox m a.toSet)ᶜ, hopen, hx, fun y hy _ => hy⟩

end TopoGLP

/-- **Strict Classical Boolean Separation of `GLP` Levels `0` and `1` on `ω₁ + 1`
(`omega1_glp_strict_classical_separation`)**:
In the concrete classical Boolean `GLPAlgebra` `TopoGLP (Set.Iic (Cardinal.aleph 1).ord)`:
1. `⊥ < gbox 0 ⊥` (`0` is isolated in `glpOpen 0`),
2. `gbox 0 ⊥ < gbox 1 ⊥` (by `glp_con_hierarchy_strict`), AND
3. `gbox 1 ⊥ < ⊤` (`ω₁` has uncountable cofinality `ℵ₁ > ℵ₀`, so by the club-intersection lemma
   every `glpOpen 1` neighborhood of `ω₁` meets `[0, ω₁)`, hence `ω₁ ∉ gbox 1 ⊥`)! -/
theorem omega1_glp_strict_classical_separation :
    let Ω := (Cardinal.aleph 1).ord
    let α := TopoGLP (Set.Iic Ω)
    (∀ a : α, a ⊔ aᶜ = ⊤) ∧
    (⊥ : α) < GLPAlgebra.gbox 0 (⊥ : α) ∧
    GLPAlgebra.gbox 0 (⊥ : α) < GLPAlgebra.gbox 1 (⊥ : α) ∧
    GLPAlgebra.gbox 1 (⊥ : α) < (⊤ : α) := by
  intro Ω α
  have hcompl : ∀ a : α, a ⊔ aᶜ = ⊤ := TopoGLP.compl_sup
  have h0ltΩ : (0 : Ordinal) < Ω := Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1)
  let Ωpt : Set.Iic Ω := ⟨Ω, Set.mem_Iic.mpr le_rfl⟩
  let z0pt : Set.Iic Ω := ⟨0, Set.mem_Iic.mpr h0ltΩ.le⟩
  have hΩ_ne_top : GLPAlgebra.gbox 1 (⊥ : α) ≠ ⊤ := by
    intro htop
    have hmem : Ωpt ∈ topoBox 1 (∅ : Set (Set.Iic Ω)) := by
      have h1 : (GLPAlgebra.gbox 1 (⊥ : α)).toSet = Set.univ := by rw [htop]; rfl
      rw [show (GLPAlgebra.gbox 1 (⊥ : α)).toSet = topoBox 1 ∅ from rfl] at h1
      rw [h1]; trivial
    rcases hmem with ⟨U, hU, hΩU, hsub⟩
    -- Structural induction on `GenOpen` characterizing every `glpOpen 1` neighborhood of `Ω`:
    have hbasis : ∀ {V : Set (Set.Iic Ω)}, glpOpen 1 V → Ωpt ∈ V →
        ∃ (y : Set.Iic Ω) (L : List (Set (Set.Iic Ω))),
          y < Ωpt ∧
          (∀ S ∈ L, Ωpt ∈ glpDeriv 0 S) ∧
          (∀ z : Set.Iic Ω, y < z → (∀ S ∈ L, z ∈ glpDeriv 0 S) → z ∈ V) := by
      intro V hV
      induction hV with
      | of_base hb =>
        intro hΩV
        rcases hb with h0V | ⟨S, rfl⟩
        · rcases h0V Ωpt hΩV with hmin | ⟨y, hy, hIoc⟩
          · exfalso; exact hmin z0pt h0ltΩ
          · exact ⟨y, [], hy, by simp, fun z hyz _ => hIoc z hyz z.2⟩
        · exact ⟨z0pt, [S], h0ltΩ,
            fun T hT => by simp only [List.mem_singleton] at hT; subst hT; exact hΩV,
            fun z _ hL => hL S (by simp)⟩
      | univ =>
        intro _
        exact ⟨z0pt, [], h0ltΩ, by simp, fun _ _ _ => trivial⟩
      | inter _ _ ihU ihV =>
        intro hΩUV
        obtain ⟨y₁, L₁, hy₁, hL₁, hsub₁⟩ := ihU hΩUV.1
        obtain ⟨y₂, L₂, hy₂, hL₂, hsub₂⟩ := ihV hΩUV.2
        refine ⟨max y₁ y₂, L₁ ++ L₂, max_lt hy₁ hy₂, ?_, fun z hyz hL => ?_⟩
        · intro S hS
          rcases List.mem_append.mp hS with h1 | h2
          · exact hL₁ S h1
          · exact hL₂ S h2
        · exact ⟨hsub₁ z (lt_of_le_of_lt (le_max_left _ _) hyz)
              (fun S hS => hL S (List.mem_append_left _ hS)),
            hsub₂ z (lt_of_le_of_lt (le_max_right _ _) hyz)
              (fun S hS => hL S (List.mem_append_right _ hS))⟩
      | sUnion _ ih =>
        intro hΩU
        rcases hΩU with ⟨W, hWmem, hΩW⟩
        obtain ⟨y, L, hy, hL, hsubW⟩ := ih W hWmem hΩW
        exact ⟨y, L, hy, hL, fun z hyz hLz => ⟨W, hWmem, hsubW z hyz hLz⟩⟩
    obtain ⟨y₀, L, hy₀, hL, hUsub⟩ := hbasis hU hΩU
    -- Helper: for any `a < Ω`, find `a'` with `a < a' < Ω` bracketing one witness in every `S ∈ L`:
    have hcof_step : ∀ a : Set.Iic Ω, a < Ωpt →
        ∃ a' : Set.Iic Ω, a < a' ∧ a' < Ωpt ∧
          ∀ S ∈ L, ∃ b ∈ S, a < b ∧ b ≤ a' := by
      intro a ha
      have hex : ∀ S ∈ L, ∃ b : Set.Iic Ω, b ∈ S ∧ a < b ∧ b < Ωpt := by
        intro S hS
        have hd := hL S hS (Set.Ioc a Ωpt) (glpOpen_Ioc 0 a Ωpt) ⟨ha, le_rfl⟩
        rcases hd with ⟨b, hbIoc, hbne, hbS⟩
        exact ⟨b, hbS, hbIoc.1, lt_of_le_of_ne hbIoc.2 hbne⟩
      have hlist : ∀ (M : List (Set (Set.Iic Ω))),
          (∀ S ∈ M, ∃ b : Set.Iic Ω, b ∈ S ∧ a < b ∧ b < Ωpt) →
          ∃ a' : Set.Iic Ω, a < a' ∧ a' < Ωpt ∧
            ∀ S ∈ M, ∃ b ∈ S, a < b ∧ b ≤ a' := by
        intro M
        induction M with
        | nil =>
          intro _
          have hlim : Order.IsSuccLimit Ω :=
            Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
          have hsucc_lt : Order.succ a.1 < Ω := hlim.succ_lt ha
          exact ⟨⟨Order.succ a.1, hsucc_lt.le⟩, Order.lt_succ a.1, hsucc_lt, by simp⟩
        | cons S M ih =>
          intro hM
          obtain ⟨b, hbS, hab, hbΩ⟩ := hM S (by simp)
          obtain ⟨a', haa', ha'Ω, hrest⟩ := ih fun T hT => hM T (by simp [hT])
          refine ⟨max b a', lt_of_lt_of_le hab (le_max_left _ _), max_lt hbΩ ha'Ω, ?_⟩
          intro T hT
          rcases List.mem_cons.mp hT with rfl | hTm
          · exact ⟨b, hbS, hab, le_max_left _ _⟩
          · obtain ⟨b', hb'T, hab', hb'a'⟩ := hrest T hTm
            exact ⟨b', hb'T, hab', le_trans hb'a' (le_max_right _ _)⟩
      exact hlist L hex
    have hstep_fn : ∀ a : { x : Set.Iic Ω // x < Ωpt },
        { a' : { x : Set.Iic Ω // x < Ωpt } //
          a.1 < a'.1 ∧ ∀ S ∈ L, ∃ b ∈ S, a.1 < b ∧ b ≤ a'.1 } := fun a =>
      let h := hcof_step a.1 a.2
      ⟨⟨Classical.choose h, (Classical.choose_spec h).2.1⟩,
        (Classical.choose_spec h).1, (Classical.choose_spec h).2.2⟩
    let seq : ℕ → { x : Set.Iic Ω // x < Ωpt } :=
      Nat.rec ⟨y₀, hy₀⟩ fun _ prev => (hstep_fn prev).1
    have hseq_mono : ∀ k : ℕ, (seq k).1 < (seq (k + 1)).1 := fun k => (hstep_fn (seq k)).2.1
    have hseq_wit : ∀ k : ℕ, ∀ S ∈ L, ∃ b ∈ S, (seq k).1 < b ∧ b ≤ (seq (k + 1)).1 :=
      fun k => (hstep_fn (seq k)).2.2
    let zOrd : Ordinal := ⨆ k : ℕ, (seq k).1.1
    have hz_lt_Ω : zOrd < Ω := by
      have hΩ_eq : Ω = Ordinal.omega 1 := Cardinal.ord_aleph 1
      rw [hΩ_eq]
      exact Ordinal.iSup_lt_omega_one fun k => hΩ_eq ▸ (seq k).2
    let z : Set.Iic Ω := ⟨zOrd, hz_lt_Ω.le⟩
    have hseq_lt_z : ∀ k : ℕ, (seq k).1 < z := fun k => by
      have h1 : (seq k).1 < (seq (k + 1)).1 := hseq_mono k
      have h2 : (seq (k + 1)).1.1 ≤ zOrd :=
        le_ciSup (⟨Ω, by rintro _ ⟨j, rfl⟩; exact (seq j).2.le⟩) (k + 1)
      exact lt_of_lt_of_le h1 h2
    have hy₀_lt_z : y₀ < z := hseq_lt_z 0
    have hz_deriv : ∀ S ∈ L, z ∈ glpDeriv 0 S := by
      intro S hS V hV hzV
      rcases hV z hzV with hmin | ⟨w, hwz, hIoc⟩
      · exfalso; exact hmin y₀ hy₀_lt_z
      · have hexk : ∃ k : ℕ, w < (seq k).1 := by
          by_contra hall
          push Not at hall
          have hle : zOrd ≤ w.1 := ciSup_le fun k => hall k
          exact not_le.mpr hwz hle
        rcases hexk with ⟨k, hk⟩
        obtain ⟨b, hbS, hkb, hbk1⟩ := hseq_wit k S hS
        have hbz : b < z := lt_of_le_of_lt hbk1 (hseq_lt_z (k + 1))
        exact ⟨b, hIoc b (lt_trans hk hkb) hbz.le, ne_of_lt hbz, hbS⟩
    have hzU : z ∈ U := hUsub z hy₀_lt_z hz_deriv
    exact hsub z hzU (ne_of_lt hz_lt_Ω)
  have h0_gt_bot : (⊥ : α) < GLPAlgebra.gbox 0 (⊥ : α) := by
    refine lt_of_le_of_ne bot_le ?_
    intro heq
    have h0_mem : z0pt ∈ topoBox 0 (∅ : Set (Set.Iic Ω)) :=
      ⟨Set.Iic z0pt, glpOpen_Iic 0 z0pt, Set.mem_Iic.mpr le_rfl, fun y hy hne =>
        absurd (Subtype.ext (le_antisymm hy bot_le)) hne⟩
    have h0_empty : z0pt ∈ (∅ : Set (Set.Iic Ω)) := by
      have h1 : (GLPAlgebra.gbox 0 (⊥ : α)).toSet = ∅ := by rw [← heq]; rfl
      rw [← h1]; exact h0_mem
    exact h0_empty
  have h01_lt : GLPAlgebra.gbox 0 (⊥ : α) < GLPAlgebra.gbox 1 (⊥ : α) :=
    GLPAlgebra.glp_con_hierarchy_strict hcompl (by omega) hΩ_ne_top
  exact ⟨hcompl, h0_gt_bot, h01_lt, lt_of_le_of_ne le_top hΩ_ne_top⟩

end ConcreteModels

/-! ## §4 Graded Reflection-Strength Modal Agents (`GradedFairBot` & `GradedPrudentBot`) -/

section GradedAgents

variable {α Agent : Type*} [GLPAlgebra α]

/-- **Level-`n` `GradedFairBot` (`IsGradedFairBot`)**:
Cooperates with opponent `B` iff it proves at reflection level `n` that its own cooperation
implies `B`'s cooperation: `coop F B = [n](coop F B ⇨ coop B F)`. -/
def IsGradedFairBot (coop : Agent → Agent → α) (n : ℕ) (F : Agent) : Prop :=
  ∀ B, coop F B = GLPAlgebra.gbox n (coop F B ⇨ coop B F)

/-- Every `GradedFairBot`'s cooperation reduces via Löb at level `n` to `[n](coop B F)`. -/
theorem gradedFairBot_eq_gbox {coop : Agent → Agent → α} {n : ℕ} {F : Agent}
    (hF : IsGradedFairBot coop n F) (B : Agent) :
    coop F B = GLPAlgebra.gbox n (coop B F) := by
  have hge : GLPAlgebra.gbox n (coop B F) ≤ coop F B := by
    rw [hF B]
    exact GLPAlgebra.gbox_mono n (le_himp_iff.mpr inf_le_left)
  refine le_antisymm ?_ hge
  have himp_le : coop F B ⇨ coop B F ≤ GLPAlgebra.gbox n (coop B F) ⇨ coop B F := by
    rw [le_himp_iff]
    exact (inf_le_inf_left _ hge).trans himp_inf_le
  calc coop F B = GLPAlgebra.gbox n (coop F B ⇨ coop B F) := hF B
    _ ≤ GLPAlgebra.gbox n (GLPAlgebra.gbox n (coop B F) ⇨ coop B F) :=
        GLPAlgebra.gbox_mono n himp_le
    _ ≤ GLPAlgebra.gbox n (coop B F) := GLPAlgebra.gbox_lob n (coop B F)

/-- **Heterogeneous-Level `GradedFairBot` Mutual Cooperation (`gradedFairBot_mutual_coop`)**:
Any two `GradedFairBot`s at **ARBITRARY** reflection levels `m, n : ℕ` (even `m ≠ n`!) provably
achieve universal mutual cooperation (`coop F₁ F₂ = ⊤ ∧ coop F₂ F₁ = ⊤`) in EVERY `GLPAlgebra`! -/
theorem gradedFairBot_mutual_coop {coop : Agent → Agent → α} {m n : ℕ} {F₁ F₂ : Agent}
    (hF₁ : IsGradedFairBot coop m F₁) (hF₂ : IsGradedFairBot coop n F₂) :
    coop F₁ F₂ = ⊤ ∧ coop F₂ F₁ = ⊤ := by
  have haux : ∀ {p q : ℕ} {A B : Agent}, p ≤ q →
      IsGradedFairBot coop p A → IsGradedFairBot coop q B →
      coop A B = ⊤ ∧ coop B A = ⊤ := by
    intro p q A B hpq hA hB
    have h1 : coop A B = GLPAlgebra.gbox p (coop B A) := gradedFairBot_eq_gbox hA B
    have h2 : coop B A = GLPAlgebra.gbox q (coop A B) := gradedFairBot_eq_gbox hB A
    have hlob : GLPAlgebra.gbox p (coop B A) ≤ coop B A := by
      calc GLPAlgebra.gbox p (coop B A)
          ≤ GLPAlgebra.gbox q (GLPAlgebra.gbox p (coop B A)) := GLPAlgebra.glp_pos_intro hpq _
        _ = GLPAlgebra.gbox q (coop A B) := by rw [← h1]
        _ = coop B A := h2.symm
    have hBA : coop B A = ⊤ := GLPAlgebra.gbox_lob_rule p hlob
    have hAB : coop A B = ⊤ := by rw [h1, hBA, GLPAlgebra.gbox_top]
    exact ⟨hAB, hBA⟩
  rcases le_total m n with hmn | hnm
  · exact haux hmn hF₁ hF₂
  · exact (haux hnm hF₂ hF₁).symm

/-- **Level-`n` `GradedPrudentBot` (`IsGradedPrudentBot`)**:
Cooperates with opponent `B` iff at reflection level `n` it proves BOTH that `B` cooperates with
`P` AND that `B` does NOT cooperate with `DefectBot` `D`:
`coop P B = [n](coop B P) ⊓ [n]((coop B D)ᶜ)`. -/
def IsGradedPrudentBot (coop : Agent → Agent → α) (n : ℕ) (D P : Agent) : Prop :=
  ∀ B, coop P B = GLPAlgebra.gbox n (coop B P) ⊓ GLPAlgebra.gbox n (coop B D)ᶜ

/-- **Reflection-Strength Cooperation Theorem (`gradedPrudentBot_cooperates_with_lower_fair`)**:
In ANY classical `GLPAlgebra` (`∀ a, a ⊔ aᶜ = ⊤`), let `D` be a `DefectBot`, `C` a `CooperateBot`,
`F` a level-`m` `GradedFairBot`, and `P` a strictly stronger level-`n` `GradedPrudentBot` (`m < n`).
Then:
1. `P` detects and defects against `D` (`coop P D = [n] ⊥`) and against gullible `C`
   (`coop P C = [n] ⊥`),
2. `F` defects against `D` with `coop F D = [m] ⊥`,
3. By **Japaridze's unconditional consistency reflection**, `P` provably verifies `F`'s
   non-gullibility: `[n] ((coop F D)ᶜ) = ⊤`!
4. Consequently `P` and `F` provably achieve **unconditional mutual cooperation**:
   `coop P F = ⊤ ∧ coop F P = ⊤`! -/
theorem gradedPrudentBot_cooperates_with_lower_fair (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤)
    {coop : Agent → Agent → α} {m n : ℕ} (hmn : m < n) {D C F P : Agent}
    (hD : ∀ B, coop D B = ⊥)
    (hC : ∀ B, coop C B = ⊤)
    (hF : IsGradedFairBot coop m F)
    (hP : IsGradedPrudentBot coop n D P) :
    coop P D = GLPAlgebra.gbox n ⊥ ∧
    coop P C = GLPAlgebra.gbox n ⊥ ∧
    coop F D = GLPAlgebra.gbox m ⊥ ∧
    GLPAlgebra.gbox n (coop F D)ᶜ = ⊤ ∧
    coop P F = ⊤ ∧ coop F P = ⊤ := by
  have hPD : coop P D = GLPAlgebra.gbox n ⊥ := by
    rw [hP D, hD P, hD D, compl_bot, GLPAlgebra.gbox_top, inf_top_eq]
  have hPC : coop P C = GLPAlgebra.gbox n ⊥ := by
    rw [hP C, hC P, hC D, compl_top, GLPAlgebra.gbox_top, top_inf_eq]
  have hFD : coop F D = GLPAlgebra.gbox m ⊥ := by
    rw [gradedFairBot_eq_gbox hF D, hD F]
  have hguard : GLPAlgebra.gbox n (coop F D)ᶜ = ⊤ := by
    rw [hFD]
    exact GLPAlgebra.glp_higher_unconditionally_proves_lower_con hcompl hmn
  have hPF_eq : coop P F = GLPAlgebra.gbox n (coop F P) := by
    rw [hP F, hguard, inf_top_eq]
  have hFP_eq : coop F P = GLPAlgebra.gbox m (coop P F) := gradedFairBot_eq_gbox hF P
  have hlob : GLPAlgebra.gbox m (coop P F) ≤ coop P F := by
    calc GLPAlgebra.gbox m (coop P F)
        ≤ GLPAlgebra.gbox n (GLPAlgebra.gbox m (coop P F)) := GLPAlgebra.glp_pos_intro hmn.le _
      _ = GLPAlgebra.gbox n (coop F P) := by rw [← hFP_eq]
      _ = coop P F := hPF_eq.symm
  have hPF : coop P F = ⊤ := GLPAlgebra.gbox_lob_rule m hlob
  have hFP : coop F P = ⊤ := by rw [hFP_eq, hPF, GLPAlgebra.gbox_top]
  exact ⟨hPD, hPC, hFD, hguard, hPF, hFP⟩

end GradedAgents

end Rati.Modal.PolymodalGLP
