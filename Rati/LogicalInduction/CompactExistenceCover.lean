/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceFinite

/-!
# Allowing a finite number of infinite price menus

First fix prices in the exceptional cells. This leaves a product of
finite menus. There are only countably many ways of fixing them, so
existence for a finite funded team is still a countable union of
closed sets.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

def Wide (D : Prices) : Set (ℕ × ℕ) := {c | (D c.1 c.2).Infinite}

def Live (D : Prices) := ∃ P, Admits D P

def Many (D : Prices) : Set (ℕ × ℕ) :=
  {c | ∃ q ∈ D c.1 c.2, ∃ r ∈ D c.1 c.2, q ≠ r}

theorem union_sigma {U : ℕ → Set Bits} (h : ∀ i, Profile.FSigma (U i)) :
    Profile.FSigma {u | ∃ i, u ∈ U i} := by
  unfold Profile.FSigma at h
  choose A closed law using h
  refine ⟨fun n => A n.unpair.1 n.unpair.2, fun _ => closed _ _, fun u => ?_⟩
  constructor
  · rintro ⟨i, hit⟩
    obtain ⟨j, good⟩ := (law i u).mp hit
    exact ⟨Nat.pair i j, by simpa using good⟩
  rintro ⟨n, hit⟩
  exact ⟨n.unpair.1, (law _ _).mpr ⟨_, hit⟩⟩

open Classical in
noncomputable def pin (D : Prices) (q : Wide D → ℚ) : Prices := fun n j =>
  if h : (n,j) ∈ Wide D then D n j ∩ {q ⟨_, h⟩} else D n j

theorem pin_subset (q : Wide D → ℚ) (hp : Admits (pin D q) P) : Admits D P := by
  intro n j
  have yes := hp n j
  unfold pin at yes
  split at yes
  · exact yes.1
  exact yes

theorem pin_finite (q : Wide D → ℚ) : FiniteMenus (pin D q) := by
  intro n j
  unfold pin
  split
  · exact (Set.finite_singleton _).subset Set.inter_subset_right
  next thin => exact Set.not_infinite.mp thin

theorem covered [Finite I] (h : Local T) (few : (Wide D).Finite)
    (low : ∀ u i P, Admits D P → BoundedBelowStream bits bitPayoff P (T u i P)) :
    Profile.FSigma (region T D) := by
  classical
  let := few.fintype
  obtain ⟨q, onto⟩ := exists_surjective_nat (Wide D → ℚ)
  have eq : region T D = {u | ∃ k, u ∈ region T (pin D (q k))} := by
    ext u
    constructor
    · rintro ⟨P, legal, safe⟩
      obtain ⟨k, matchAll⟩ := onto (fun c => P c.val.1 c.val.2)
      refine ⟨k, P, fun n j => ?_, safe⟩
      unfold pin
      split
      · rw [matchAll]
        exact ⟨legal n j, rfl⟩
      exact legal _ _
    rintro ⟨k, P, legal, safe⟩
    exact ⟨P, pin_subset _ legal, safe⟩
  rw [eq]
  exact union_sigma (U := fun k => region T (pin D (q k))) fun k =>
    finite_upper h (pin_finite _) fun u i P hp => low u i P (pin_subset _ hp)

end Existence

end Rati.LogicalInduction.Compact
