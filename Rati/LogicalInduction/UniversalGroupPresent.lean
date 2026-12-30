/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupEffective
import Rati.LogicalInduction.UniversalGroupRevealWorlds

/-!
# Computable support tests for a labeled partition

For a list of coordinates, compute their labels and compare every pair.
This decides membership even if there is no computable bound on the
last coordinate of a fiber. During a gradual reveal the same test uses
only the coordinates below the date.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {b : ℕ → ℕ}

open Computable in
theorem labels_computable (h : Computable b) :
    Computable (fun xs : List ℕ => xs.map b) := by
  let step (xs : List ℕ) (p : ℕ × List ℕ) := p.2 ++ [b (xs.getD p.1 0)]
  have op : Computable₂ step :=
    list_concat.comp (snd.comp snd)
      (h.comp ((Primrec.list_getD 0).to_comp.comp fst (fst.comp snd)))
  refine (nat_rec list_length (const []) op).of_eq ?_
  intro xs
  suffices ∀ n ≤ xs.length, Nat.rec ([] : List ℕ) (fun i ys => step xs (i, ys)) n =
      (xs.take n).map b by simpa using this xs.length le_rfl
  intro n le
  induction n with
  | zero => simp
  | succ n ih =>
    have lt : n < xs.length := le
    rw [List.take_succ_eq_append_getElem lt, List.map_append]
    simpa [step, List.getD, lt] using ih lt.le

private theorem test_computable {α : Type*} [Primcodable α] {L : α → List ℕ}
    (h : Computable b) (lists : Computable L) :
    ComputablePred (fun x => (L x).toFinset ∈ oneBlock b) := by
  classical
  have test : PrimrecPred (fun ys : List ℕ => ∀ j ∈ ys, ∀ k ∈ ys, k = j) :=
    Primrec.eq.forall_mem_list.swap.forall_mem_list.comp .id .id
  have eff : ComputablePred (fun x => ∀ j ∈ (L x).map b, ∀ k ∈ (L x).map b, k = j) :=
    (test.decide.to_comp.comp ((labels_computable h).comp lists)).computablePred
  apply eff.of_eq
  intro x
  have mem (j : ℕ) : j ∈ (L x).toFinset.image b ↔ j ∈ (L x).map b := by simp
  simp only [oneBlock, Set.mem_ofPred_eq, card_le_one, mem]
  exact ⟨fun same j hj k hk => same k hk j hj, fun same j hj k hk => same k hk j hj⟩

/-- Decidable from the list alone, with no restriction on the size of a fiber. -/
theorem oneBlock_computable (h : Computable b) :
    ComputablePred (fun xs : List ℕ => xs.toFinset ∈ oneBlock b) :=
  test_computable h Computable.id

theorem allowed_oneBlock_iff {F : Finset ℕ} : Allowed (oneBlock b) F ↔ F ∈ oneBlock b := by
  constructor
  · rintro ⟨G, mem, sub⟩
    exact (card_le_card (image_mono b sub)).trans mem
  exact fun mem => ⟨F, mem, Subset.rfl⟩

theorem exclusions_oneBlock (h : Computable b) : Exclusions (oneBlock b) :=
  ((oneBlock_computable h).of_eq fun _ => allowed_oneBlock_iff.symm).not.to_re

namespace Reveal

/-- The day and the support are both inputs to the test. -/
theorem family_computable (h : Computable b) :
    ComputablePred (fun p : ℕ × List ℕ => p.2.toFinset ∈ family b p.1) := by
  have visible : Computable fun p : ℕ × List ℕ => p.2.filter (fun j => decide (j < p.1)) :=
    (Primrec.nat_lt.listFilter.comp .snd .fst).to_comp
  apply (test_computable h visible).of_eq
  intro p
  have inter : (p.2.filter (fun j => decide (j < p.1))).toFinset =
      p.2.toFinset ∩ range p.1 := by ext; simp
  rw [inter]
  rfl

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem together_computable (h : Computable b) :
    ComputablePred (fun p : ℕ × List ℕ => Together (worlds R b) p.1 p.2.toFinset) :=
  (family_computable h).of_eq fun _ => (together_iff R b _ _).symm

theorem persistent_computable (h : Computable b) :
    ComputablePred (fun xs : List ℕ => xs.toFinset ∈ persistent (worlds R b)) := by
  rw [persistent_eq]
  exact oneBlock_computable h

theorem exclusions_persistent (h : Computable b) :
    Exclusions (persistent (worlds R b)) := by
  rw [persistent_eq]
  exact exclusions_oneBlock h

end Reveal

end Rati.LogicalInduction.Universal.Groups
