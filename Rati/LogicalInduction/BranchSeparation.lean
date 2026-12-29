/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchProgram
import Rati.LogicalInduction.BranchRank

/-!
# One mistake with an unrestricted learner, no computable learner

Assign one path to each total computable bit predictor. Its first true
bit names the predictor, and all subsequent bits contradict it. Every
individual path is computable. A learner with the whole assignment as
side information makes just one mistake. No total computable predictor
succeeds, even with an arbitrary finite budget depending on the path.

The assignment is deliberately non-effective. This is a separation
between two learning assumptions, not a proposed enumeration algorithm.
-/

namespace Rati.LogicalInduction.Branching.Effective

open Encodable

variable {S : Set Path} {g : List Bool → Bool} {x : Path} {n : ℕ}

def marker (k : ℕ) := List.replicate k false ++ [true]

@[simp] theorem marker_length (k : ℕ) : (marker k).length = k+1 := by simp [marker]

/-- Contradict the specified predictor after the first true bit. -/
def ray (g : List Bool → Bool) (k : ℕ) : Path :=
  continueFrom (fun v => !(g v)) (marker k)

theorem ray_computable (h : Computable g) (k : ℕ) : Computable (ray g k) :=
  (continue_computable (Primrec.not.to_comp.comp h)).comp (.const (marker k)) .id

theorem ray_initial (g : List Bool → Bool) {i k : ℕ} (hi : i < k) : ray g k i = false := by
  have lt : i < (marker k).length := by simp; omega
  have eq : ray g k i = unpack (marker k) i := rollout_agrees _ _ _ _ lt
  rw [eq, unpack, List.getD_eq_getElem?_getD, marker,
    List.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem ray_marker (g : List Bool → Bool) (k : ℕ) : ray g k k = true := by
  have lt : k < (marker k).length := by simp
  have eq : ray g k k = unpack (marker k) k := rollout_agrees _ _ _ _ lt
  rw [eq, unpack, List.getD_eq_getElem?_getD, marker,
    List.getElem?_append_right (by simp)]
  simp

theorem ray_miss (g : List Bool → Bool) {k i : ℕ} (hi : k < i) :
    drive g (ray g k) i ≠ ray g k i := by
  have le : (marker k).length ≤ i := by simpa using hi
  have eq : ray g k i = !(drive g (ray g k) i) :=
    rollout_follows (drive_online (fun v => !(g v))) (unpack (marker k)) le
  rw [eq]
  cases drive g (ray g k) i <;> decide

abbrev Predictor := {g : List Bool → Bool // Computable g}

def family (E : ℕ → Predictor) : Set Path := Set.range fun k => ray (E k).val k

theorem only_one (E : ℕ → Predictor) (p : Path) (i : ℕ) :
    (child (family E) p i true).Subsingleton := by
  rintro _ ⟨⟨⟨k, rfl⟩, hk⟩, ek⟩ _ ⟨⟨⟨j, rfl⟩, hj⟩, ej⟩
  dsimp only at hk hj ek ej ⊢
  have same := (hk.trans hj.symm).next (ek.trans ej.symm)
  have le₁ : k ≤ i := le_of_not_gt (fun lt => by
    rw [ray_initial _ lt] at ek
    contradiction)
  have le₂ : j ≤ i := le_of_not_gt (fun lt => by
    rw [ray_initial _ lt] at ej
    contradiction)
  rcases lt_trichotomy k j with lt | rfl | gt
  · have eq := same k (Nat.lt_succ_of_le le₁)
    rw [ray_marker, ray_initial _ lt] at eq
    contradiction
  · rfl
  have eq := same j (Nat.lt_succ_of_le le₂)
  rw [ray_marker, ray_initial _ gt] at eq
  contradiction

theorem no_two (E : ℕ → Predictor) : ¬Splits (family E) 2 := by
  intro h
  cases h with
  | fork p i _ right =>
    cases right with
    | fork q j a b =>
      obtain ⟨x, hx, ex⟩ := a.live
      obtain ⟨y, hy, ey⟩ := b.live
      have eq := congrFun (only_one E p i hx.1 hy.1) j
      rw [ex, ey] at eq
      contradiction

theorem diagonal (E : ℕ → Predictor) (all : Function.Surjective E) :
    ¬Predictable (family E) := by
  rintro ⟨g, hg, success⟩
  obtain ⟨k, eq⟩ := all ⟨g, hg⟩
  have mem : ray g k ∈ family E := ⟨k, by simp only [eq]⟩
  obtain ⟨d, cap⟩ := success _ mem
  obtain ⟨m, done⟩ := eventual cap
  exact ray_miss g (show k < max (k+1) m by omega) (done _ (le_max_right ..))

/-- Even with a uniform one-mistake bound and individually computable
paths, the family need not admit a safe rule whose midpoint comparison
can be computed on the public prefix. -/
theorem separation (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] :
    ∃ S : Set Path, (∀ x ∈ S, Computable x) ∧ ¬Splits S 2 ∧ Uniform R S ∧ ¬Readable R S := by
  let : Countable Predictor := predictors_countable
  let : Nonempty Predictor := ⟨⟨fun _ => false, Computable.const false⟩⟩
  obtain ⟨E, all⟩ := exists_surjective_nat Predictor
  refine ⟨family E, ?_, no_two E, uniform_iff_splits.mpr ⟨1, no_two E⟩,
    fun h => diagonal E all (readable_iff.mp h).predictable⟩
  rintro _ ⟨k, rfl⟩
  exact ray_computable (E k).property k

end Rati.LogicalInduction.Branching.Effective
