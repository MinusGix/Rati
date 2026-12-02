/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.Semantics

/-!
# Boolos's Letterless Normal Form, Initiality of `FinCofin`, & `GL`/`GLS` Completeness

This module upgrades `FinCofin` (from `Rati.Modal.Semantics`) from a `NatKripke` decision
procedure to the **universal initial Boolean provability algebra**—proving Boolos's Letterless
Normal Form & Completeness Theorem for classical `GL` and Solovay's Completeness Theorem for
letterless `GLS` (true provability logic).

## Main results

1. **Choice-Free Computable `StandardModel` (`finCofinStandardModel`)**:
   * On `FinCofin`, `eval s := s.cofin = true` is a `StandardModel` with zero ultrafilters and
     zero Axiom of Choice.
2. **Initiality of `FinCofin` (`FinCofin.initialHom`, `FinCofin.initialHom_unique`)**:
   * For **every** Boolean `ProvabilityAlgebra α` (`∀ a : α, a ⊔ aᶜ = ⊤`), there is a **unique**
     `ProvabilityHom FinCofin α` mapping each finite set `s` to its finite join of rank atoms
     `□^[k+1] ⊥ ⊓ (□^[k] ⊥)ᶜ` and each cofinite set to its complement.
3. **Boolos's Letterless Normal Form & `GL` Completeness**:
   * `FinCofin.toModalExpr`: canonical syntactic normal form as a Boolean combination of `□^[k] ⊥`.
   * `boolos_normal_form`: every closed `e : ModalExpr Empty Empty` evaluates identically to its
     Boolos normal form in **every** Boolean `ProvabilityAlgebra α`.
   * `boolos_gl_completeness`: universal equivalence across **all** Boolean `ProvabilityAlgebra`s
     is decidably equivalent to equality in `FinCofin` (`DecidableEq`).
4. **Solovay's Letterless `GLS` Completeness (`solovay_gls_letterless_completeness`)**:
   * A closed `e : ModalExpr Empty Empty` holds in **every** `StandardModel` of **every** Boolean
     `ProvabilityAlgebra` if and only if `(evalPure (α := FinCofin) Empty.elim e).cofin = true`!
-/

namespace Rati.Modal.Boolos

open Rati.Modal
open Rati.Modal.ProvabilityAlgebra
open Rati.Modal.Semantics
open Rati.Modal.Semantics.FinCofin
open scoped Provability

/-! ### 1. Choice-Free Computable `StandardModel` on `FinCofin` -/

/-- **Choice-Free `StandardModel` on `FinCofin`**:
A finite/cofinite set is true in the standard model iff it is **cofinite** (`s.cofin = true`).
Unlike `NatKripke.standardModel`, this requires zero ultrafilters and zero Axiom of Choice! -/
def finCofinStandardModel : StandardModel FinCofin where
  eval s := s.cofin = true
  eval_top := rfl
  eval_bot := by decide
  eval_inf a b := by
    change (fcInf a b).cofin = true ↔ a.cofin = true ∧ b.cofin = true
    cases ha : a.cofin <;> cases hb : b.cofin <;> simp [fcInf, ha, hb]
  eval_sup a b := by
    change (fcSup a b).cofin = true ↔ a.cofin = true ∨ b.cofin = true
    cases ha : a.cofin <;> cases hb : b.cofin <;> simp [fcSup, fcInf, fcCompl, ha, hb]
  eval_himp a b := by
    change (fcHimp a b).cofin = true ↔ (a.cofin = true → b.cofin = true)
    cases ha : a.cofin <;> cases hb : b.cofin <;> simp [fcHimp, fcSup, fcInf, fcCompl, ha, hb]
  eval_box a := by
    change (fcBox a).cofin = true ↔ a = ⟨true, ∅⟩
    rcases a with ⟨ac, ap⟩
    cases ac
    · simp [fcBox]
    · simp only [fcBox, ↓reduceIte]
      split_ifs with hne
      · constructor
        · intro h; cases h
        · intro h
          have hp : ap = ∅ := by cases h; rfl
          subst hp
          exact False.elim (Finset.not_nonempty_empty hne)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]

/-! ### 2. Boolean Helpers over `HeytingAlgebra` + Excluded Middle -/

section BooleanHelpers

variable {α : Type*} [HeytingAlgebra α]

theorem compl_compl_eq (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) (a : α) : aᶜᶜ = a := by
  refine le_antisymm ?_ le_compl_compl
  calc aᶜᶜ = aᶜᶜ ⊓ ⊤ := (inf_top_eq _).symm
    _ = aᶜᶜ ⊓ (a ⊔ aᶜ) := by rw [hcompl a]
    _ = (aᶜᶜ ⊓ a) ⊔ (aᶜᶜ ⊓ aᶜ) := inf_sup_left _ _ _
    _ = (aᶜᶜ ⊓ a) ⊔ ⊥ := by rw [compl_inf_eq_bot]
    _ = aᶜᶜ ⊓ a := sup_bot_eq _
    _ ≤ a := inf_le_right

theorem himp_eq_compl_sup (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) (a b : α) : a ⇨ b = aᶜ ⊔ b := by
  refine le_antisymm ?_ ?_
  · calc a ⇨ b = (a ⇨ b) ⊓ ⊤ := (inf_top_eq _).symm
      _ = (a ⇨ b) ⊓ (a ⊔ aᶜ) := by rw [hcompl a]
      _ = ((a ⇨ b) ⊓ a) ⊔ ((a ⇨ b) ⊓ aᶜ) := inf_sup_left _ _ _
      _ ≤ b ⊔ aᶜ := sup_le_sup himp_inf_le inf_le_right
      _ = aᶜ ⊔ b := sup_comm _ _
  · rw [le_himp_iff, inf_sup_right, compl_inf_eq_bot, bot_sup_eq]
    exact inf_le_left

theorem compl_inf_eq_sup_compl (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) (a b : α) :
    (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ := by
  refine le_antisymm ?_ (sup_le (compl_le_compl inf_le_left) (compl_le_compl inf_le_right))
  calc (a ⊓ b)ᶜ = (a ⊓ b)ᶜ ⊓ ⊤ := (inf_top_eq _).symm
    _ = (a ⊓ b)ᶜ ⊓ (a ⊔ aᶜ) := by rw [hcompl a]
    _ = ((a ⊓ b)ᶜ ⊓ a) ⊔ ((a ⊓ b)ᶜ ⊓ aᶜ) := inf_sup_left _ _ _
    _ ≤ bᶜ ⊔ aᶜ := by
      refine sup_le_sup ?_ inf_le_right
      rw [← himp_bot b, le_himp_iff, inf_assoc]
      exact compl_inf_eq_bot.le
    _ = aᶜ ⊔ bᶜ := sup_comm _ _

theorem inf_compl_eq_bot_iff_le_compl {a b : α} : a ⊓ b = ⊥ ↔ a ≤ bᶜ := by
  rw [← himp_bot, le_himp_iff, le_bot_iff]

end BooleanHelpers

/-! ### 3. Exact Rank Decomposition in Any Boolean `ProvabilityAlgebra` -/

section RankAlgebra

variable {α : Type*} [ProvabilityAlgebra α]

/-- Iterated provability of falsity `□^[k] ⊥` (`boxPow 0 = ⊥`, `boxPow (k + 1) = □(boxPow k)`). -/
def boxPow (k : ℕ) : α :=
  ProvabilityAlgebra.box^[k] (⊥ : α)

@[simp] theorem boxPow_zero : boxPow (α := α) 0 = ⊥ := rfl

@[simp] theorem boxPow_succ (k : ℕ) : boxPow (α := α) (k + 1) = □(boxPow k) :=
  Function.iterate_succ_apply' ProvabilityAlgebra.box k ⊥

theorem boxPow_le_succ : ∀ k : ℕ, boxPow (α := α) k ≤ boxPow (k + 1)
  | 0 => bot_le
  | k + 1 => by
    rw [boxPow_succ, boxPow_succ]
    exact box_mono (boxPow_le_succ k)

theorem boxPow_mono : Monotone (boxPow (α := α)) :=
  monotone_nat_of_le_succ boxPow_le_succ

/-- Exact rank-`k` atom in any `ProvabilityAlgebra`: `rank k := □^[k + 1] ⊥ ⊓ (□^[k] ⊥)ᶜ`.
In `NatKripke`, `rank k = ⟨{k}⟩`. -/
def rank (k : ℕ) : α :=
  boxPow (k + 1) ⊓ (boxPow k)ᶜ

theorem rank_le_boxPow_succ (k : ℕ) : rank (α := α) k ≤ boxPow (k + 1) :=
  inf_le_left

theorem rank_inf_boxPow_le (m n : ℕ) (h : n ≤ m) : boxPow (α := α) n ⊓ rank m = ⊥ := by
  rw [← le_bot_iff]
  unfold rank
  calc boxPow (α := α) n ⊓ (boxPow (m + 1) ⊓ (boxPow m)ᶜ)
      ≤ boxPow (α := α) n ⊓ (boxPow m)ᶜ := inf_le_inf_left _ inf_le_right
    _ ≤ boxPow (α := α) m ⊓ (boxPow m)ᶜ := inf_le_inf_right _ (boxPow_mono h)
    _ = ⊥ := inf_compl_eq_bot

theorem rank_disjoint {m n : ℕ} (hne : m ≠ n) : rank (α := α) m ⊓ rank n = ⊥ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [← le_bot_iff]
    calc rank m ⊓ rank n
        ≤ boxPow (m + 1) ⊓ rank n := inf_le_inf_right _ (rank_le_boxPow_succ m)
      _ = ⊥ := rank_inf_boxPow_le n (m + 1) hlt
  · rw [inf_comm, ← le_bot_iff]
    calc rank n ⊓ rank m
        ≤ boxPow (n + 1) ⊓ rank m := inf_le_inf_right _ (rank_le_boxPow_succ n)
      _ = ⊥ := rank_inf_boxPow_le m (n + 1) hgt

/-- Telescoping identity in any Boolean `ProvabilityAlgebra`:
`⋃_{k < n} rank k = □^[n] ⊥`. -/
theorem finset_sup_range_rank (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) :
    ∀ n : ℕ, (Finset.range n).sup (rank (α := α)) = boxPow n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.range_add_one, Finset.sup_insert, finset_sup_range_rank hcompl n, sup_comm]
    unfold rank
    rw [sup_inf_left, sup_eq_right.mpr (boxPow_le_succ n), hcompl (boxPow n), inf_top_eq]

/-- Key Löb identity on ranks: `(rank k)ᶜ = □(boxPow k) ⇨ boxPow k` in any Boolean
`ProvabilityAlgebra`! -/
theorem rank_compl_eq_box_himp (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) (k : ℕ) :
    (rank (α := α) k)ᶜ = □(boxPow k) ⇨ boxPow k := by
  unfold rank
  rw [boxPow_succ, compl_inf_eq_sup_compl hcompl, compl_compl_eq hcompl,
    himp_eq_compl_sup hcompl]

theorem finset_sup_rank_inf_eq_inter (s t : Finset ℕ) :
    s.sup (rank (α := α)) ⊓ t.sup (rank (α := α)) = (s ∩ t).sup (rank (α := α)) := by
  refine le_antisymm ?_ (le_inf (Finset.sup_mono Finset.inter_subset_left)
    (Finset.sup_mono Finset.inter_subset_right))
  rw [finset_sup_inf, Finset.sup_le_iff]
  intro i hi
  rw [inf_finset_sup, Finset.sup_le_iff]
  intro j hj
  by_cases hij : i = j
  · subst hij
    exact inf_le_left.trans (Finset.le_sup (Finset.mem_inter.mpr ⟨hi, hj⟩))
  · rw [rank_disjoint hij]
    exact bot_le

theorem finset_sup_rank_inf_compl_eq_sdiff (s t : Finset ℕ) :
    s.sup (rank (α := α)) ⊓ (t.sup (rank (α := α)))ᶜ = (s \ t).sup (rank (α := α)) := by
  refine le_antisymm ?_ ?_
  · rw [finset_sup_inf, Finset.sup_le_iff]
    intro i hi
    by_cases hit : i ∈ t
    · have hle : rank (α := α) i ≤ t.sup rank := Finset.le_sup hit
      have hbot : rank (α := α) i ⊓ (t.sup rank)ᶜ ≤ ⊥ :=
        (inf_le_inf_right _ hle).trans inf_compl_eq_bot.le
      exact hbot.trans bot_le
    · exact inf_le_left.trans (Finset.le_sup (Finset.mem_sdiff.mpr ⟨hi, hit⟩))
  · refine le_inf (Finset.sup_mono Finset.sdiff_subset) ?_
    rw [← himp_bot, le_himp_iff, finset_sup_rank_inf_eq_inter]
    have hemp : (s \ t) ∩ t = ∅ := by
      ext x; simp
    rw [hemp, Finset.sup_empty]

theorem box_finset_sup_rank_compl (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤)
    (s : Finset ℕ) (hne : s.Nonempty) :
    □((s.sup (rank (α := α)))ᶜ) = boxPow (s.min' hne + 1) := by
  let k := s.min' hne
  refine le_antisymm ?_ ?_
  · have hmem : k ∈ s := Finset.min'_mem s hne
    have hle : (s.sup (rank (α := α)))ᶜ ≤ (rank k)ᶜ :=
      compl_le_compl (Finset.le_sup hmem)
    calc □((s.sup (rank (α := α)))ᶜ)
        ≤ □((rank k)ᶜ) := box_mono hle
      _ = □(□(boxPow k) ⇨ boxPow k) := by rw [rank_compl_eq_box_himp hcompl k]
      _ ≤ □(boxPow k) := box_lob (boxPow k)
      _ = boxPow (k + 1) := (boxPow_succ k).symm
  · rw [boxPow_succ]
    apply box_mono
    rw [← inf_compl_eq_bot_iff_le_compl, inf_finset_sup, ← le_bot_iff, Finset.sup_le_iff]
    intro j hj
    exact (rank_inf_boxPow_le j k (Finset.min'_le s j hj)).le

theorem box_finset_sup_rank (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) (s : Finset ℕ) :
    □(s.sup (rank (α := α))) = boxPow (firstMissing s + 1) := by
  let k := firstMissing s
  refine le_antisymm ?_ ?_
  · have hle : s.sup (rank (α := α)) ≤ (rank k)ᶜ := by
      rw [← inf_compl_eq_bot_iff_le_compl, finset_sup_inf, ← le_bot_iff, Finset.sup_le_iff]
      intro j hj
      have hne : j ≠ k := by
        intro heq
        subst heq
        exact firstMissing_notMem s hj
      exact (rank_disjoint hne).le
    calc □(s.sup (rank (α := α)))
        ≤ □((rank k)ᶜ) := box_mono hle
      _ = □(□(boxPow k) ⇨ boxPow k) := by rw [rank_compl_eq_box_himp hcompl k]
      _ ≤ □(boxPow k) := box_lob (boxPow k)
      _ = boxPow (k + 1) := (boxPow_succ k).symm
  · rw [boxPow_succ, ← finset_sup_range_rank hcompl k]
    apply box_mono
    apply Finset.sup_mono
    intro m hm
    exact mem_of_lt_firstMissing (Finset.mem_range.mp hm)

end RankAlgebra

/-! ### 4. Initiality of `FinCofin` in the Category of Boolean `ProvabilityAlgebra`s -/

namespace FinCofin

/-- Underlying map of the canonical initial homomorphism `FinCofin → α`. -/
def interp {α : Type*} [ProvabilityAlgebra α] (s : FinCofin) : α :=
  if s.cofin then (s.pts.sup (rank (α := α)))ᶜ else s.pts.sup (rank (α := α))

private theorem interp_fcCompl {α : Type*} [ProvabilityAlgebra α]
    (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) (a : FinCofin) :
    interp (α := α) (fcCompl a) = (interp a)ᶜ := by
  rcases a with ⟨ac, ap⟩
  cases ac
  · simp [interp, fcCompl]
  · simp [interp, fcCompl, compl_compl_eq hcompl]

private theorem interp_fcInf {α : Type*} [ProvabilityAlgebra α] (a b : FinCofin) :
    interp (α := α) (fcInf a b) = interp a ⊓ interp b := by
  rcases a with ⟨ac, ap⟩
  rcases b with ⟨bc, bp⟩
  cases ac <;> cases bc
  · simp [interp, fcInf, finset_sup_rank_inf_eq_inter]
  · simp [interp, fcInf, finset_sup_rank_inf_compl_eq_sdiff]
  · simp only [interp, fcInf, Bool.false_eq_true, ↓reduceIte]
    rw [inf_comm, finset_sup_rank_inf_compl_eq_sdiff]
  · simp [interp, fcInf, Finset.sup_union, compl_sup]

/-- **Initial Homomorphism (`FinCofin → α`)**:
For **every** Boolean `ProvabilityAlgebra α`, `FinCofin.interp` is a `ProvabilityHom`! -/
def initialHom (α : Type*) [ProvabilityAlgebra α] (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) :
    ProvabilityHom FinCofin α where
  toFun := interp
  map_top := by
    change ((∅ : Finset ℕ).sup (rank (α := α)))ᶜ = ⊤
    simp
  map_bot := by
    change ((∅ : Finset ℕ).sup (rank (α := α))) = ⊥
    simp
  map_compl a := interp_fcCompl hcompl a
  map_inf a b := interp_fcInf a b
  map_sup a b := by
    change interp (fcCompl (fcInf (fcCompl a) (fcCompl b))) = interp a ⊔ interp b
    rw [interp_fcCompl hcompl, interp_fcInf, interp_fcCompl hcompl, interp_fcCompl hcompl,
      compl_inf_eq_sup_compl hcompl, compl_compl_eq hcompl, compl_compl_eq hcompl]
  map_himp a b := by
    change interp (fcCompl (fcInf (fcCompl (fcCompl a)) (fcCompl b))) = interp a ⇨ interp b
    rw [interp_fcCompl hcompl, interp_fcInf, interp_fcCompl hcompl, interp_fcCompl hcompl,
      interp_fcCompl hcompl, compl_inf_eq_sup_compl hcompl,
      compl_compl_eq hcompl, compl_compl_eq hcompl, himp_eq_compl_sup hcompl]
  map_box a := by
    change interp (fcBox a) = □(interp a)
    rcases a with ⟨ac, ap⟩
    cases ac
    · simp only [interp, fcBox, Bool.false_eq_true, ↓reduceIte]
      rw [finset_sup_range_rank hcompl, box_finset_sup_rank hcompl]
    · by_cases hne : ap.Nonempty
      · simp only [interp, fcBox, hne, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
        rw [finset_sup_range_rank hcompl, box_finset_sup_rank_compl hcompl ap hne]
      · simp only [interp, fcBox, hne, ↓reduceDIte, ↓reduceIte]
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simp [box_top]

theorem map_boxPow {α β : Type*} [ProvabilityAlgebra α] [ProvabilityAlgebra β]
    (f : ProvabilityHom α β) :
    ∀ k : ℕ, f (boxPow k) = boxPow k
  | 0 => f.map_bot
  | k + 1 => by
    rw [boxPow_succ, boxPow_succ, f.map_box, map_boxPow f k]

theorem map_rank {α β : Type*} [ProvabilityAlgebra α] [ProvabilityAlgebra β]
    (f : ProvabilityHom α β) (k : ℕ) :
    f (rank k) = rank k := by
  unfold rank
  rw [f.map_inf, f.map_compl, map_boxPow, map_boxPow]

theorem finCofin_boxPow_eq : ∀ k : ℕ, boxPow (α := FinCofin) k = ⟨false, Finset.range k⟩
  | 0 => rfl
  | k + 1 => by
    rw [boxPow_succ, finCofin_boxPow_eq k]
    apply toSet_injective
    change (fcBox ⟨false, Finset.range k⟩).toSet = (⟨false, Finset.range (k + 1)⟩ : FinCofin).toSet
    rw [toSet_fcBox]
    simp only [toSet, Bool.false_eq_true, ↓reduceIte, Finset.coe_range]
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    constructor
    · intro h
      by_contra hge
      have := h k (by omega)
      omega
    · intro hn m hmn
      omega

theorem finCofin_rank_eq (k : ℕ) : rank (α := FinCofin) k = ⟨false, {k}⟩ := by
  unfold rank
  rw [finCofin_boxPow_eq (k + 1), finCofin_boxPow_eq k]
  apply toSet_injective
  change (fcInf ⟨false, Finset.range (k + 1)⟩ (fcCompl ⟨false, Finset.range k⟩)).toSet =
    (⟨false, {k}⟩ : FinCofin).toSet
  rw [toSet_fcInf, toSet_fcCompl]
  simp only [toSet, Bool.false_eq_true, ↓reduceIte, Finset.coe_range, Finset.coe_singleton]
  ext n
  simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_compl_iff, Set.mem_singleton_iff]
  omega

/-- **Uniqueness of the Initial Homomorphism**:
`FinCofin` is the **unique initial object** in the category of Boolean `ProvabilityAlgebra`s! -/
theorem initialHom_unique {α : Type*} [ProvabilityAlgebra α]
    (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) (f : ProvabilityHom FinCofin α) :
    ∀ s : FinCofin, f s = initialHom α hcompl s := by
  have hfin : ∀ pts : Finset ℕ, f ⟨false, pts⟩ = pts.sup (rank (α := α)) := by
    intro pts
    induction pts using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact f.map_bot
    | @insert k s hk ih =>
      have hunion : (⟨false, insert k s⟩ : FinCofin) =
          (⟨false, {k}⟩ : FinCofin) ⊔ ⟨false, s⟩ := by
        apply toSet_injective
        change (⟨false, insert k s⟩ : FinCofin).toSet =
          (fcSup ⟨false, {k}⟩ ⟨false, s⟩).toSet
        rw [toSet_fcSup]
        simp [toSet]
      rw [hunion, f.map_sup, ← finCofin_rank_eq k, map_rank, ih, Finset.sup_insert]
  rintro ⟨sc, sp⟩
  cases sc
  · exact hfin sp
  · have hcomp : (⟨true, sp⟩ : FinCofin) = (⟨false, sp⟩ : FinCofin)ᶜ := rfl
    rw [hcomp, f.map_compl, hfin sp]
    rfl

/-! ### 5. Boolos's Syntactic Normal Form & Complete Decidability of Letterless `GL` & `GLS` -/

/-- Closed modal formula `□^[k] ⊥`. -/
def boxPowExpr : ℕ → ModalExpr Empty Empty
  | 0 => .bot
  | k + 1 => .box (boxPowExpr k)

/-- Closed modal formula `rank k := □^[k + 1] ⊥ ⊓ (□^[k] ⊥)ᶜ`. -/
def rankExpr (k : ℕ) : ModalExpr Empty Empty :=
  .inf (boxPowExpr (k + 1)) (.compl (boxPowExpr k))

/-- Disjunction of `rankExpr k` over a list of ranks. -/
def listSupRankExpr : List ℕ → ModalExpr Empty Empty
  | [] => .bot
  | k :: ks => .sup (rankExpr k) (listSupRankExpr ks)

/-- Canonical computable sorted list of elements of a `Finset ℕ`. -/
def finsetToList (s : Finset ℕ) : List ℕ :=
  (List.range (s.sup id + 1)).filter (fun k => k ∈ s)

theorem toFinset_finsetToList (s : Finset ℕ) : (finsetToList s).toFinset = s := by
  ext x
  simp only [finsetToList, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    and_iff_right_iff_imp]
  intro hx
  have hle : x ≤ s.sup id := Finset.le_sup (f := id) hx
  omega

/-- **Boolos Normal Form**: converts any `FinCofin` element into a canonical Boolean combination
of `□^[k] ⊥`. -/
def toModalExpr (s : FinCofin) : ModalExpr Empty Empty :=
  let body := listSupRankExpr (finsetToList s.pts)
  if s.cofin then .compl body else body

theorem evalPure_boxPowExpr {α : Type*} [ProvabilityAlgebra α] :
    ∀ k : ℕ, ModalExpr.evalPure (α := α) Empty.elim (boxPowExpr k) = boxPow k
  | 0 => rfl
  | k + 1 => by
    change □(ModalExpr.evalPure (α := α) Empty.elim (boxPowExpr k)) = boxPow (k + 1)
    rw [evalPure_boxPowExpr k, boxPow_succ]

theorem evalPure_rankExpr {α : Type*} [ProvabilityAlgebra α] (k : ℕ) :
    ModalExpr.evalPure (α := α) Empty.elim (rankExpr k) = rank k := by
  change ModalExpr.evalPure (α := α) Empty.elim (boxPowExpr (k + 1)) ⊓
    (ModalExpr.evalPure (α := α) Empty.elim (boxPowExpr k))ᶜ = rank k
  rw [evalPure_boxPowExpr, evalPure_boxPowExpr]
  rfl

theorem evalPure_listSupRankExpr {α : Type*} [ProvabilityAlgebra α] :
    ∀ l : List ℕ,
      ModalExpr.evalPure (α := α) Empty.elim (listSupRankExpr l) =
        l.toFinset.sup (rank (α := α))
  | [] => by
    change (⊥ : α) = (∅ : Finset ℕ).sup (rank (α := α))
    simp
  | k :: ks => by
    change ModalExpr.evalPure (α := α) Empty.elim (rankExpr k) ⊔
      ModalExpr.evalPure (α := α) Empty.elim (listSupRankExpr ks) =
      (k :: ks).toFinset.sup (rank (α := α))
    rw [evalPure_rankExpr, evalPure_listSupRankExpr ks, List.toFinset_cons, Finset.sup_insert]

theorem evalPure_toModalExpr {α : Type*} [ProvabilityAlgebra α]
    (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) (s : FinCofin) :
    ModalExpr.evalPure (α := α) Empty.elim (toModalExpr s) = initialHom α hcompl s := by
  rcases s with ⟨sc, sp⟩
  cases sc
  · simp only [toModalExpr, Bool.false_eq_true, ↓reduceIte, evalPure_listSupRankExpr,
      toFinset_finsetToList]
    rfl
  · change (ModalExpr.evalPure (α := α) Empty.elim (listSupRankExpr (finsetToList sp)))ᶜ =
      (sp.sup (rank (α := α)))ᶜ
    rw [evalPure_listSupRankExpr, toFinset_finsetToList]

/-- **Boolos's Letterless Normal Form Theorem**:
Every closed modal formula `e : ModalExpr Empty Empty` evaluates identically to its computable
Boolos Normal Form `toModalExpr (evalPure (α := FinCofin) Empty.elim e)` in **every** Boolean
`ProvabilityAlgebra α`! -/
theorem boolos_normal_form {α : Type*} [ProvabilityAlgebra α]
    (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) (e : ModalExpr Empty Empty) :
    ModalExpr.evalPure (α := α) Empty.elim e =
      ModalExpr.evalPure (α := α) Empty.elim
        (toModalExpr (ModalExpr.evalPure (α := FinCofin) Empty.elim e)) := by
  rw [evalPure_toModalExpr hcompl]
  have h := (initialHom α hcompl).map_evalPure Empty.elim e
  have hfun : (fun v : Empty => initialHom α hcompl (Empty.elim v)) = Empty.elim := by
    funext v; exact Empty.elim v
  rw [hfun] at h
  exact h.symm

/-- `FinCofin` satisfies the Law of Excluded Middle (`a ⊔ aᶜ = ⊤`). -/
theorem finCofin_compl_sup (a : FinCofin) : a ⊔ aᶜ = ⊤ := by
  apply toSet_injective
  change (fcSup a (fcCompl a)).toSet = (⟨true, ∅⟩ : FinCofin).toSet
  rw [toSet_fcSup, toSet_fcCompl]
  simp [toSet]

/-- **Boolos's Letterless `GL` Completeness & Decidability Theorem**:
Two closed modal formulas `e₁, e₂ : ModalExpr Empty Empty` are equivalent in **every** Boolean
`ProvabilityAlgebra` **if and only if** they evaluate to the same `FinCofin` element (which is
100% decidable by `DecidableEq FinCofin`!). -/
theorem boolos_gl_completeness (e₁ e₂ : ModalExpr Empty Empty) :
    (∀ (α : Type) [ProvabilityAlgebra α], (∀ a : α, a ⊔ aᶜ = ⊤) →
      ModalExpr.evalPure (α := α) Empty.elim e₁ =
        ModalExpr.evalPure (α := α) Empty.elim e₂) ↔
    ModalExpr.evalPure (α := FinCofin) Empty.elim e₁ =
      ModalExpr.evalPure (α := FinCofin) Empty.elim e₂ := by
  constructor
  · intro hall
    exact hall FinCofin finCofin_compl_sup
  · intro hfc α _ hcompl
    rw [boolos_normal_form hcompl e₁, boolos_normal_form hcompl e₂, hfc]

/-- In **every** `StandardModel M` of **every** `ProvabilityAlgebra α`, `boxPow k` is false for
every `k : ℕ` (no `[Nontrivial α]` needed—`StandardModel` itself witnesses `⊥ ≠ ⊤`). -/
theorem standardModel_not_eval_boxPow {α : Type*} [ProvabilityAlgebra α]
    (M : StandardModel α) : ∀ k : ℕ, ¬ M.eval (boxPow k)
  | 0 => M.eval_bot
  | k + 1 => by
    rw [boxPow_succ]
    intro h
    exact standardModel_not_eval_boxPow M k (M.eval_of_eval_box h)

/-- In **every** `StandardModel M` of **every** Boolean `ProvabilityAlgebra α`, an element of the
initial subalgebra `initialHom α hcompl s` is true in `M` **if and only if** `s.cofin = true`! -/
theorem standardModel_eval_initialHom {α : Type*} [ProvabilityAlgebra α]
    (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) (M : StandardModel α) (s : FinCofin) :
    M.eval (initialHom α hcompl s) ↔ s.cofin = true := by
  have hfin : ∀ pts : Finset ℕ, ¬ M.eval (pts.sup (rank (α := α))) := by
    intro pts
    induction pts using Finset.induction_on with
    | empty => simpa using M.eval_bot
    | @insert k t hk ih =>
      rw [Finset.sup_insert, M.eval_sup]
      rintro (hk_eval | ht_eval)
      · exact standardModel_not_eval_boxPow M (k + 1)
          (M.eval_mono (rank_le_boxPow_succ k) hk_eval)
      · exact ih ht_eval
  rcases s with ⟨sc, sp⟩
  cases sc
  · simp only [Bool.false_eq_true, iff_false]
    exact hfin sp
  · simp only [iff_true]
    change M.eval (sp.sup (rank (α := α)))ᶜ
    exact (M.eval_compl _).mpr (hfin sp)

/-- **Solovay's Letterless `GLS` Completeness & Decidability Theorem**:
A closed modal formula `e : ModalExpr Empty Empty` is true in **every** `StandardModel` of
**every** Boolean `ProvabilityAlgebra` **if and only if** its computable `FinCofin` normal form
is cofinite (`(evalPure (α := FinCofin) Empty.elim e).cofin = true`)! -/
theorem solovay_gls_letterless_completeness (e : ModalExpr Empty Empty) :
    (∀ (α : Type) [ProvabilityAlgebra α] (M : StandardModel α),
      (∀ a : α, a ⊔ aᶜ = ⊤) →
      M.eval (ModalExpr.evalPure (α := α) Empty.elim e)) ↔
    (ModalExpr.evalPure (α := FinCofin) Empty.elim e).cofin = true := by
  constructor
  · intro hall
    exact hall FinCofin finCofinStandardModel finCofin_compl_sup
  · intro hcofin α _ M hcompl
    rw [boolos_normal_form hcompl e, evalPure_toModalExpr hcompl]
    exact (standardModel_eval_initialHom hcompl M _).mpr hcofin

/-! ### 6. Concrete `decide`-Verified Universal `GL` & `GLS` Applications -/

/-- Universal `GL` theorem verified by `decide`: in **every** Boolean `ProvabilityAlgebra α`,
the compiled 2-box fixed point equals `rank 1 = □(□⊥) ⊓ (□⊥)ᶜ`! -/
theorem twoBox_universal_boolean_gl :
    ∀ (α : Type) [ProvabilityAlgebra α], (∀ a : α, a ⊔ aᶜ = ⊤) →
      ModalExpr.evalPure (α := α) Empty.elim
        (ModalExpr.sambinDeJonghSingleOpt twoBoxExpr ⟨trivial, trivial⟩) =
      ModalExpr.evalPure (α := α) Empty.elim (rankExpr 1) := by
  rw [boolos_gl_completeness]
  rw [twoBox_compiled_rfl]
  decide

/-- Universal `GLS` theorem verified by `decide`: the 2-box fixed point is **false** (its negation
holds) in **every** `StandardModel` of **every** Boolean `ProvabilityAlgebra`! -/
theorem twoBox_universal_gls_false :
    ∀ (α : Type) [ProvabilityAlgebra α] (M : StandardModel α),
      (∀ a : α, a ⊔ aᶜ = ⊤) →
      ¬ M.eval (ModalExpr.evalPure (α := α) Empty.elim
          (ModalExpr.sambinDeJonghSingleOpt twoBoxExpr ⟨trivial, trivial⟩)) := by
  intro α _ M hcompl
  rw [← M.eval_compl]
  have h : (ModalExpr.evalPure (α := FinCofin) Empty.elim
      (.compl (ModalExpr.sambinDeJonghSingleOpt twoBoxExpr ⟨trivial, trivial⟩))).cofin = true := by
    rw [ModalExpr.evalPure, twoBox_compiled_rfl]
    decide
  exact (solovay_gls_letterless_completeness _).mpr h α M hcompl

/-- Universal `GLS` theorem verified by `decide`: `PrudentBot` vs `MasochistBot` defects (its
negation holds) in **every** `StandardModel` of **every** Boolean `ProvabilityAlgebra`! -/
theorem prudentVsMasochist_universal_gls_false :
    ∀ (α : Type) [ProvabilityAlgebra α] (M : StandardModel α),
      (∀ a : α, a ⊔ aᶜ = ⊤) →
      ¬ M.eval (ModalExpr.evalPure (α := α) Empty.elim
          (ModalExpr.sambinDeJonghFinOpt prudentVsMasochistExpr
            prudentVsMasochist_guarded 0)) := by
  intro α _ M hcompl
  rw [← M.eval_compl]
  have h : (ModalExpr.evalPure (α := FinCofin) Empty.elim
      (.compl (ModalExpr.sambinDeJonghFinOpt prudentVsMasochistExpr
        prudentVsMasochist_guarded 0))).cofin = true := by
    rw [ModalExpr.evalPure, prudentVsMasochist_compiled_rfl.1]
    decide
  exact (solovay_gls_letterless_completeness _).mpr h α M hcompl

end FinCofin

end Rati.Modal.Boolos
