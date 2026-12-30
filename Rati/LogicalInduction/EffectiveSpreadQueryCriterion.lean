/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadQuerySafe
import Rati.LogicalInduction.EffectiveSpreadQueryAttack

/-!
# Exact criterion for interrogation of the two prices

A permitted answer tape of one side must have every finite part
realized densely on one common interval. Even the requirement to
finish on all inconsistent replies does not make arbitrary rational
threshold questions safe.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread.Query

open Adaptive

variable {ι κ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {f : ι → ℚ → Bool} {g : κ → ℚ → Bool} {A : Set (ι → Bool)} {B : Set (κ → Bool)}
  {claim : ℕ → Φ} {v : World}

theorem protects_iff (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1)
    (subA : Dialogue.truthful f ⊆ A) (subB : Dialogue.truthful g ⊆ B)
    (coverA : Dialogue.CountableSubcover A) (coverB : Dialogue.CountableSubcover B) :
    Protects W eval f g claim A B ↔ Room f A ∨ Room g B := by
  refine ⟨fun can => ?_, protects_of_room cap unit live top subA subB⟩
  by_contra! neither
  obtain ⟨r, done, win⟩ := attack cap unit zero subA subB coverA coverB neither.1 neither.2
  obtain ⟨P, prices, safe⟩ := can {r} (Set.countable_singleton r)
    (fun _ hr => (Set.mem_singleton_iff.mp hr).symm ▸ done)
  exact safe _ ⟨r, rfl, rfl⟩ (win P prices)

def cut (q x : ℚ) : Bool := decide (x < q)

theorem no_cut (S : Set (ℚ → Bool)) : ¬ Room cut S := by
  rintro ⟨l, u, _, lt, _, a, _, center⟩
  obtain ⟨q, lq, qu⟩ := exists_between lt
  obtain ⟨s, ls, sq⟩ := exists_between lq
  obtain ⟨t, qt, tu⟩ := exists_between qu
  obtain ⟨x, _, xq, left⟩ := center {q} s q ls sq qu
  obtain ⟨y, qy, _, right⟩ := center {q} q t lq qt tu
  have same := (left q (Finset.mem_singleton_self _)).trans
    (right q (Finset.mem_singleton_self _)).symm
  simp [Reader.answers, cut, xq, qy.not_gt] at same

/-- One dialogue that terminates on all pairs of answer vectors.
Every question compares a single price with a rational constant. -/
theorem thresholds (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0) :
    ∃ r : (ℚ → Bool) × (ℚ → Bool) → Policy (Option Φ), Finishes Set.univ Set.univ r ∧
      ∀ P : Market (Option Φ) ℚ, Reader.UnitPrices P →
        ExploitsStream (worlds W) (pay eval) P
          (joint (Reader.answers cut) (Reader.answers cut) claim r P) :=
  attack cap unit zero (Set.subset_univ _) (Set.subset_univ _)
    Dialogue.subcover_univ Dialogue.subcover_univ (no_cut _) (no_cut _)

end Rati.LogicalInduction.Universal.Effective.Spread.Query
