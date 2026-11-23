/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.ProvabilityAlgebra

/-!
# Finite Partitions in Heyting & Provability Algebras

This module defines finite partitions `Partition α ι` in an arbitrary `HeytingAlgebra α`, modeling
finite-valued choice, observation, or outcome variables without requiring classical Boolean logic
or `CompleteLattice` structure.

## Main results

* `Partition.compl_eq_sup_erase` and `Partition.sup_compl_eq_top`: Every member of a finite
  partition in any `HeytingAlgebra` is automatically complemented (`P i ⊔ (P i)ᶜ = ⊤`).
* `Partition.prod`: Joint product of two partitions into `Partition α (ι × κ)`.
* `Partition.map`: Pushforward of a partition along any function `f : ι → κ` (e.g., mapping an
  action profile to its payoff).
* `StandardModel.existsUnique_eval`: In any `StandardModel`, every finite partition has a unique
  realized value.
-/

namespace Rati.Modal

section FinsetSup

variable {α : Type*} [HeytingAlgebra α] {ι : Type*}

/-- In any `HeytingAlgebra` (hence `DistribLattice`), `⊓` distributes over finite `Finset.sup`. -/
theorem inf_finset_sup (a : α) (s : Finset ι) (f : ι → α) :
    a ⊓ s.sup f = s.sup (fun i => a ⊓ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sup_insert, inf_sup_left, ih]

/-- Right distributivity of `⊓` over finite `Finset.sup` in any `HeytingAlgebra`. -/
theorem finset_sup_inf (s : Finset ι) (f : ι → α) (a : α) :
    s.sup f ⊓ a = s.sup (fun i => f i ⊓ a) := by
  rw [inf_comm, inf_finset_sup]
  congr 1
  funext i
  exact inf_comm _ _

end FinsetSup

/-- A finite disjoint exhaustive partition of `⊤` in a `HeytingAlgebra`, representing a
finite-valued action, observation, or outcome variable. -/
structure Partition (α : Type*) [HeytingAlgebra α] (ι : Type*) [Fintype ι] where
  /-- The proposition that the variable takes value `i`. -/
  prop : ι → α
  /-- Distinct values are mutually exclusive. -/
  disjoint : ∀ ⦃i j : ι⦄, i ≠ j → prop i ⊓ prop j = ⊥
  /-- The values exhaust `⊤`. -/
  exhaustive : Finset.univ.sup prop = ⊤

namespace Partition

variable {α : Type*} [HeytingAlgebra α] {ι κ : Type*} [Fintype ι] [Fintype κ]

instance : CoeFun (Partition α ι) (fun _ => ι → α) := ⟨Partition.prop⟩

theorem prop_le_compl_of_ne (P : Partition α ι) {i j : ι} (h : i ≠ j) :
    P i ≤ (P j)ᶜ := by
  rw [← himp_bot, le_himp_iff]
  exact (P.disjoint h).le

/-- The complement of `P i` equals the join of all other parts `j ≠ i`. -/
theorem compl_eq_sup_erase [DecidableEq ι] (P : Partition α ι) (i : ι) :
    (P i)ᶜ = (Finset.univ.erase i).sup P := by
  let r := (Finset.univ.erase i).sup P
  have htop : P i ⊔ r = ⊤ := by
    change P i ⊔ (Finset.univ.erase i).sup P = ⊤
    rw [← Finset.sup_insert, Finset.insert_erase (Finset.mem_univ i), P.exhaustive]
  refine le_antisymm ?_ ?_
  · calc
      (P i)ᶜ = (P i)ᶜ ⊓ ⊤ := (inf_top_eq _).symm
      _ = (P i)ᶜ ⊓ (P i ⊔ r) := by rw [htop]
      _ = ((P i)ᶜ ⊓ P i) ⊔ ((P i)ᶜ ⊓ r) := inf_sup_left _ _ _
      _ = ⊥ ⊔ ((P i)ᶜ ⊓ r) := by rw [compl_inf_eq_bot]
      _ = (P i)ᶜ ⊓ r := bot_sup_eq _
      _ ≤ r := inf_le_right
  · rw [← himp_bot, le_himp_iff]
    rw [finset_sup_inf, Finset.sup_le_iff]
    intro j hj
    exact (P.disjoint (Finset.ne_of_mem_erase hj)).le

/-- Every member of a finite partition in a `HeytingAlgebra` is complemented. -/
theorem sup_compl_eq_top (P : Partition α ι) (i : ι) :
    P i ⊔ (P i)ᶜ = ⊤ := by
  classical
  rw [P.compl_eq_sup_erase i, ← Finset.sup_insert, Finset.insert_erase (Finset.mem_univ i),
    P.exhaustive]

/-- If one value holds unconditionally (`P i = ⊤`), every other value is `⊥`. -/
theorem eq_bot_of_eq_top (P : Partition α ι) {i j : ι} (hi : P i = ⊤) (hne : j ≠ i) :
    P j = ⊥ := by
  calc
    P j = P j ⊓ ⊤ := (inf_top_eq _).symm
    _ = P j ⊓ P i := by rw [hi]
    _ = ⊥ := P.disjoint hne

/-- In a 2-element partition, the complement of one part is the other part. -/
theorem compl_eq_of_two (P : Partition α ι) {i j : ι} (hne : i ≠ j)
    (htwo : ∀ k : ι, k = i ∨ k = j) : (P i)ᶜ = P j := by
  classical
  rw [P.compl_eq_sup_erase i]
  have herase : Finset.univ.erase i = {j} := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    constructor
    · intro hki
      rcases htwo k with rfl | rfl
      · exact False.elim (hki rfl)
      · rfl
    · rintro rfl
      exact hne.symm
  rw [herase, Finset.sup_singleton]

/-- A deterministic partition concentrated at a single value `i₀`. -/
def const [DecidableEq ι] (i₀ : ι) : Partition α ι where
  prop i := if i = i₀ then ⊤ else ⊥
  disjoint i j hne := by
    by_cases hi : i = i₀
    · subst hi
      have hj : j ≠ i := hne.symm
      simp [hj]
    · simp [hi]
  exhaustive := by
    refine eq_top_iff.mpr ?_
    calc
      (⊤ : α) = (if i₀ = i₀ then (⊤ : α) else ⊥) := by simp
      _ ≤ Finset.univ.sup (fun i => if i = i₀ then (⊤ : α) else ⊥) :=
        Finset.le_sup (f := fun i => if i = i₀ then (⊤ : α) else ⊥) (Finset.mem_univ i₀)

/-- Joint product of two partitions `P` and `Q`. -/
def prod (P : Partition α ι) (Q : Partition α κ) : Partition α (ι × κ) where
  prop p := P p.1 ⊓ Q p.2
  disjoint p q hne := by
    rcases p with ⟨i₁, j₁⟩
    rcases q with ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ ≠ j₂ := fun h => hne (congrArg (Prod.mk i₁) h)
      calc
        (P i₁ ⊓ Q j₁) ⊓ (P i₁ ⊓ Q j₂) = P i₁ ⊓ (Q j₁ ⊓ Q j₂) := by ac_rfl
        _ = P i₁ ⊓ ⊥ := by rw [Q.disjoint hj]
        _ = ⊥ := inf_bot_eq _
    · calc
        (P i₁ ⊓ Q j₁) ⊓ (P i₂ ⊓ Q j₂) = (P i₁ ⊓ P i₂) ⊓ (Q j₁ ⊓ Q j₂) := by ac_rfl
        _ = ⊥ ⊓ (Q j₁ ⊓ Q j₂) := by rw [P.disjoint hi]
        _ = ⊥ := bot_inf_eq _
  exhaustive := by
    refine eq_top_iff.mpr ?_
    have h1 : (⊤ : α) = Finset.univ.sup (fun i => P i ⊓ Finset.univ.sup Q) := by
      simp [Q.exhaustive, P.exhaustive]
    rw [h1, Finset.sup_le_iff]
    intro i _
    rw [inf_finset_sup, Finset.sup_le_iff]
    intro j _
    exact Finset.le_sup (f := fun p : ι × κ => P p.1 ⊓ Q p.2) (Finset.mem_univ (i, j))

/-- Pushforward of a partition along a function `f : ι → κ`. -/
def map [DecidableEq κ] (P : Partition α ι) (f : ι → κ) : Partition α κ where
  prop k := (Finset.univ.filter (fun i => f i = k)).sup P
  disjoint k₁ k₂ hne := by
    rw [finset_sup_inf]
    refine le_antisymm ?_ bot_le
    rw [Finset.sup_le_iff]
    intro i₁ hi₁
    rw [inf_finset_sup, Finset.sup_le_iff]
    intro i₂ hi₂
    have h1 : f i₁ = k₁ := (Finset.mem_filter.mp hi₁).2
    have h2 : f i₂ = k₂ := (Finset.mem_filter.mp hi₂).2
    have hi : i₁ ≠ i₂ := fun h => hne (h1.symm.trans ((congrArg f h).trans h2))
    exact (P.disjoint hi).le
  exhaustive := by
    refine eq_top_iff.mpr ?_
    rw [← P.exhaustive, Finset.sup_le_iff]
    intro i _
    have hmem : i ∈ Finset.univ.filter (fun j => f j = f i) := by simp
    exact (Finset.le_sup (f := P.prop) hmem).trans
      (Finset.le_sup (f := fun k => (Finset.univ.filter (fun j => f j = k)).sup P.prop)
        (Finset.mem_univ (f i)))

theorem le_map [DecidableEq κ] (P : Partition α ι) (f : ι → κ) (i : ι) :
    P i ≤ (P.map f) (f i) :=
  Finset.le_sup (f := P.prop) (by simp)

theorem inf_map_eq_bot_of_ne [DecidableEq κ] (P : Partition α ι) (f : ι → κ) {i : ι} {k : κ}
    (hne : f i ≠ k) : P i ⊓ (P.map f) k = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc
    P i ⊓ (P.map f) k ≤ (P.map f) (f i) ⊓ (P.map f) k := inf_le_inf_right _ (P.le_map f i)
    _ = ⊥ := (P.map f).disjoint hne

theorem map_eq_top_of_eq_top [DecidableEq κ] (P : Partition α ι) (f : ι → κ) {i : ι}
    (hi : P i = ⊤) : (P.map f) (f i) = ⊤ :=
  eq_top_iff.mpr (hi ▸ P.le_map f i)

theorem prod_eq_top {P : Partition α ι} {Q : Partition α κ} {i : ι} {j : κ}
    (hi : P i = ⊤) (hj : Q j = ⊤) : (P.prod Q) (i, j) = ⊤ := by
  change P i ⊓ Q j = ⊤
  rw [hi, hj, top_inf_eq]

end Partition

/-! ### Standard Model Evaluation of Finite Partitions -/

namespace StandardModel

variable {α : Type*} [ProvabilityAlgebra α]

theorem eval_finset_sup {ι : Type*} (M : StandardModel α) (s : Finset ι) (f : ι → α) :
    M.eval (s.sup f) ↔ ∃ i ∈ s, M.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact M.eval_bot
  | insert x s hx ih =>
    rw [Finset.sup_insert, M.eval_sup, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨x, Finset.mem_insert_self x s, h⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Or.inl h
      · exact Or.inr ⟨i, hi', h⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- In any `StandardModel`, every finite partition has a unique realized value. -/
theorem existsUnique_eval (M : StandardModel α) (P : Partition α ι) :
    ∃! i : ι, M.eval (P i) := by
  have hex : ∃ i ∈ (Finset.univ : Finset ι), M.eval (P i) := by
    rw [← M.eval_finset_sup, P.exhaustive]
    exact M.eval_top
  rcases hex with ⟨i, _, hi⟩
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hne
  have hbot : M.eval (P j ⊓ P i) := (M.eval_inf _ _).mpr ⟨hj, hi⟩
  rw [P.disjoint hne] at hbot
  exact M.eval_bot hbot

/-- Pushforward preserves truth in a `StandardModel`. -/
theorem eval_map_of_eval (M : StandardModel α) {P : Partition α ι} [DecidableEq κ] (f : ι → κ)
    {i : ι} (hi : M.eval (P i)) : M.eval ((P.map f) (f i)) :=
  M.eval_mono (P.le_map f i) hi

/-- Product preserves truth in a `StandardModel`. -/
theorem eval_prod_of_eval (M : StandardModel α) {P : Partition α ι} {Q : Partition α κ}
    {i : ι} {j : κ} (hi : M.eval (P i)) (hj : M.eval (Q j)) :
    M.eval ((P.prod Q) (i, j)) :=
  (M.eval_inf _ _).mpr ⟨hi, hj⟩

end StandardModel

end Rati.Modal
