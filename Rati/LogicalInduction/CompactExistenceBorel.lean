/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistence

/-!
# Borel inputs and existential search

Both a Borel set and its complement admit closed witnesses. Projecting
out an entire sequence of choices preserves analyticity by encoding
two natural numbers in each witness coordinate.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

variable {α β : Type*} {x y : ℕ → α} {a b : ℕ → ℕ}
  {m n i j : ℕ} {S T : Set (ℕ → α)} {U : ℕ → Set (ℕ → α)}

theorem Closed.negative (h : Closed S) : Analytic Sᶜ := by
  let R (x : ℕ → α) (a : ℕ → ℕ) := ∀ y, Agree (a 0) x y → y ∉ S
  refine ⟨R, fun x a miss => ?_, fun x => ?_⟩
  · obtain ⟨z, bad⟩ := not_forall.mp miss
    obtain ⟨initial, ok⟩ := not_imp.mp bad
    refine ⟨a 0 + 1, fun y b eq same hit => ok (hit z ?_)⟩
    rw [← same 0 (Nat.succ_pos _)]
    exact (eq.mono (Nat.le_succ _)).symm.trans initial
  constructor
  · intro miss
    obtain ⟨n, out⟩ := h x miss
    exact ⟨fun _ => n, out⟩
  rintro ⟨a, ok⟩
  exact ok _ (Agree.refl _ _)

theorem Borel.both (form : Borel S) : Analytic S ∧ Analytic Sᶜ := by
  induction form with
  | basic closed => exact ⟨closed.analytic, closed.negative⟩
  | compl _ ih => rw [compl_compl]; exact ih.symm
  | @union U _ ih =>
    have eq : {x | ∃ i, x ∈ U i}ᶜ = {x | ∀ i, x ∈ (U i)ᶜ} := Set.ext fun _ => not_exists
    rw [eq]
    exact ⟨Analytic.some_mem fun _ => (ih _).1, Analytic.all fun _ => (ih _).2⟩

theorem Borel.all (h : ∀ i, Borel (U i)) : Borel {x | ∀ i, x ∈ U i} := by
  have eq : {x | ∀ i, x ∈ U i} = {x | ∃ i, x ∈ (U i)ᶜ}ᶜ := by ext; simp
  rw [eq]
  exact (Borel.union fun i => (h i).compl).compl

theorem Borel.any {ι : Type*} [Countable ι] {U : ι → Set (ℕ → α)}
    (h : ∀ i, Borel (U i)) : Borel {u | ∃ i, u ∈ U i} := by
  cases isEmpty_or_nonempty ι with
  | inl empty =>
    exact .basic fun _ _ => ⟨0, fun _ _ ⟨i, _⟩ => isEmptyElim i⟩
  | inr some =>
    obtain ⟨p, onto⟩ := exists_surjective_nat ι
    have eq : {u | ∃ i, u ∈ U i} = {u | ∃ n, u ∈ U (p n)} := by
      ext u
      exact ⟨fun ⟨i, hit⟩ => by obtain ⟨n, rfl⟩ := onto i; exact ⟨n, hit⟩,
        fun ⟨n, hit⟩ => ⟨p n, hit⟩⟩
    rw [eq]
    exact .union fun _ => h _

theorem Borel.each {ι : Type*} [Countable ι] {U : ι → Set (ℕ → α)}
    (h : ∀ i, Borel (U i)) : Borel {u | ∀ i, u ∈ U i} := by
  have eq : {u | ∀ i, u ∈ U i} = {u | ∃ i, u ∈ (U i)ᶜ}ᶜ := by ext; simp
  rw [eq]
  exact (Borel.any (U := fun i => (U i)ᶜ) fun i => (h i).compl).compl

theorem Borel.or (s : Borel S) (t : Borel T) : Borel (S ∪ T) := by
  let A (i : ℕ) := if i = 0 then S else T
  have form (i) : Borel (A i) := by unfold A; split <;> assumption
  have eq : S ∪ T = {x | ∃ i, x ∈ A i} := by
    ext x
    constructor
    · exact fun h => h.elim (fun yes => ⟨0, yes⟩) fun yes => ⟨1, yes⟩
    rintro ⟨i, yes⟩
    unfold A at yes
    split at yes
    · exact .inl yes
    exact .inr yes
  rw [eq]
  exact Borel.union form

theorem Borel.and (s : Borel S) (t : Borel T) : Borel (S ∩ T) := by
  have eq : S ∩ T = (Sᶜ ∪ Tᶜ)ᶜ := by simp
  rw [eq]
  exact (s.compl.or t.compl).compl

def pack (x : ℕ → α) (a : ℕ → ℕ) (i : ℕ) := (x i, a i)

def projected (V : Set (ℕ → α × ℕ)) := {x | ∃ a, pack x a ∈ V}

theorem Analytic.project {V : Set (ℕ → α × ℕ)} (h : Analytic V) :
    Analytic (projected V) := by
  obtain ⟨R, closed, law⟩ := h
  let left (a : ℕ → ℕ) (i : ℕ) := (a i).unpair.1
  let right (a : ℕ → ℕ) (i : ℕ) := (a i).unpair.2
  refine ⟨fun x a => R (pack x (left a)) (right a), fun x a miss => ?_, fun x => ?_⟩
  · obtain ⟨n, out⟩ := closed _ _ miss
    exact ⟨n, fun y b eq same => out _ _
      (fun i lt => by simp only [pack, left, eq i lt, same i lt])
      (fun i lt => by simp only [right, same i lt])⟩
  constructor
  · rintro ⟨a, yes⟩
    obtain ⟨b, good⟩ := (law _).mp yes
    refine ⟨fun i => Nat.pair (a i) (b i), ?_⟩
    simpa only [left, right, Nat.unpair_pair] using good
  rintro ⟨a, yes⟩
  exact ⟨left a, (law _).mpr ⟨right a, yes⟩⟩

theorem profile_borel {S : Set Profile.Bits} (h : Profile.FSigma S) : Borel S := by
  obtain ⟨U, closed, law⟩ := h
  rw [show S = {x | ∃ i, x ∈ U i} from Set.ext law]
  exact Borel.union fun i => Borel.basic (closed i)

end Existence

end Rati.LogicalInduction.Compact
