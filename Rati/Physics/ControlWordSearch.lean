/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.EditDynamics
public import Mathlib.Data.List.MinMax
import Mathlib.Data.Finset.Dedup

/-!
# Shortest witnesses for a stable description of edit words

Two words can share a search entry if every continuation preserves
equality of their descriptions. This covers both whole transformations
and images from unknown initial states. Stop when the table saturates.
An explicit upper bound avoids enumerating the ambient description type.
-/

@[expose] public section

namespace Rati.Physics.EditFactors.Search

variable {Y A : Type} [DecidableEq Y] (key : List A → Y)

/-- Retain one representative for each new value. -/
def fresh (seen : Finset Y) : List (List A) → List (List A)
  | [] => []
  | w :: ws =>
    let r := key w
    if r ∈ seen then fresh seen ws else w :: fresh (insert r seen) ws

private theorem subset (seen : Finset Y) (ws : List (List A)) :
    fresh key seen ws ⊆ ws := by
  induction ws generalizing seen with
  | nil => exact List.Subset.refl _
  | cons w ws ih =>
    rw [fresh]
    split
    · exact fun _ ha => List.mem_cons_of_mem _ (ih _ ha)
    · exact List.cons_subset_cons _ (ih _)

private theorem found (seen : Finset Y) (ws : List (List A)) (u : List A)
    (mem : u ∈ ws) (new : key u ∉ seen) :
    ∃ v ∈ fresh key seen ws, key v = key u := by
  induction ws generalizing seen with
  | nil => simp at mem
  | cons w ws ih =>
    rw [fresh]
    split
    · rename_i old
      exact ih seen (List.mem_of_ne_of_mem (fun eq => new (eq.symm ▸ old)) mem) new
    · by_cases same : key w = key u
      · exact ⟨w, List.mem_cons_self, same⟩
      · have ne : u ≠ w := fun e => same (congrArg _ e.symm)
        obtain ⟨v, here, ok⟩ := ih (insert (key w) seen)
          (List.mem_of_ne_of_mem ne mem) (by simp [Ne.symm same, new])
        exact ⟨v, List.mem_cons_of_mem _ here, ok⟩

variable (alphabet : List A)

/-- Extend the current representatives by one command. -/
def more (pool : List (List A)) : List (List A) :=
  fresh key (pool.map key).toFinset
    (pool.flatMap fun u => alphabet.map fun a => u ++ [a])

def explore : ℕ → List (List A) → List (List A)
  | 0, pool => pool
  | n + 1, pool =>
    let batch := more key alphabet pool
    if batch.isEmpty then pool else explore n (pool ++ batch)

/-- Stopping at a fixed point gives the same result as blindly
performing all the remaining steps. -/
private theorem next (n : ℕ) (pool : List (List A)) :
    explore key alphabet (n + 1) pool =
      explore key alphabet n (pool ++ more key alphabet pool) := by
  by_cases done : more key alphabet pool = []
  · cases n <;> simp [explore, done]
  · rw [explore]
    simp [done]

/-- The search invariant at depth k includes a shortest witness for
every value attainable by then. -/
private def Covers (pool : List (List A)) (k : ℕ) : Prop :=
  (∀ u ∈ pool, u.length ≤ k) ∧
    ∀ w : List A, w.length ≤ k → ∃ u ∈ pool, u.length ≤ w.length ∧ key u = key w

variable (all : ∀ a, a ∈ alphabet) (stable : Stable key)
include all stable

private theorem advance {pool : List (List A)} {k : ℕ} (h : Covers key pool k) :
    Covers key (pool ++ more key alphabet pool) (k + 1) := by
  have bound (u) (hu : u ∈ pool ++ more key alphabet pool) : u.length ≤ k + 1 := by
    rcases List.mem_append.mp hu with old | new
    · exact (h.1 _ old).trans (by omega)
    obtain ⟨w, hw, has⟩ := List.mem_flatMap.mp (subset key _ _ new)
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp has
    simpa using h.1 w hw
  refine ⟨bound, fun w len => ?_⟩
  by_cases short : w.length ≤ k
  · obtain ⟨u, hu, good⟩ := h.2 w short
    exact ⟨u, List.mem_append_left _ hu, good⟩
  have length : w.length = k + 1 := by omega
  suffices ∃ u ∈ pool ++ more key alphabet pool, key u = key w by
    obtain ⟨u, hu, ok⟩ := this
    exact ⟨u, hu, (bound u hu).trans length.ge, ok⟩
  cases w using List.reverseRecOn with
  | nil => simp at short
  | append_singleton w a =>
    obtain ⟨u, hu, _, eq⟩ := h.2 w (by simpa using len)
    have same := stable _ _ eq [a]
    by_cases old : key (u ++ [a]) ∈ (pool.map key).toFinset
    · obtain ⟨v, hv, hit⟩ := List.mem_map.mp (List.mem_toFinset.mp old)
      exact ⟨v, List.mem_append_left _ hv, hit.trans same⟩
    · have mem : u ++ [a] ∈ pool.flatMap fun v => alphabet.map fun b => v ++ [b] :=
        List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨a, all a, rfl⟩⟩
      obtain ⟨v, hv, hit⟩ := found key _ _ _ mem old
      exact ⟨v, List.mem_append_right _ hv, hit.trans same⟩

private theorem covers {pool : List (List A)} {k : ℕ} (h : Covers key pool k) (n : ℕ) :
    Covers key (explore key alphabet n pool) (k + n) := by
  induction n generalizing pool k with
  | zero => exact h
  | succ n ih =>
    rw [next, show k + (n + 1) = k + 1 + n by omega]
    exact ih (advance key alphabet all stable h)

/-- Include at least one shortest word for every attainable value. -/
theorem representative [Fintype Y] (fuel : ℕ) (bound : Fintype.card Y ≤ fuel + 1)
    (w : List A) :
    ∃ u ∈ explore key alphabet fuel [[]], u.length ≤ w.length ∧ key u = key w := by
  have start : Covers key [[]] 0 := by
    refine ⟨by simp, fun w empty => ?_⟩
    rw [Nat.le_zero, List.length_eq_zero_iff] at empty
    subst w
    exact ⟨[], by simp⟩
  have top := covers key alphabet all stable start fuel
  simp only [zero_add] at top
  by_cases short : w.length ≤ fuel
  · exact top.2 w short
  obtain ⟨v, lt, eq⟩ := stable.short_word w
  obtain ⟨u, hu, size, same⟩ := top.2 v (by omega)
  exact ⟨u, hu, by omega, same.trans eq⟩

end Rati.Physics.EditFactors.Search
