/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactCatalogueWins

/-!
# The order of quantifiers for price precision

A countable collection of locally described families can each
have a finite grid chosen after seeing the family. In the other
direction a single funded expression sequence defeats every path
that eventually follows one of countably many proposed grids.
Only the diagonal prices are restricted.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Catalogue

open Profile (Bits Path)
open Profile.Syntax (Feature Legal code Code)
open OpenFrontier Universal.Effective
open Diagonal (orders discount mark)
open Existence.Language

variable {m n i j k : ℕ} {S : Menu} {P Q : Path} {H : ℕ → Text}

/-- Arbitrarily late starts and arbitrary finite exceptions are permitted. -/
theorem eventual (book : ℕ → Menu) :
    ∃ C : Code, Profile.Funded C.toTrader ∧
      ∀ P, (∃ i k, Follows (book i) k P) →
        ExploitsStream bits bitPayoff P (C.toTrader P) := by
  obtain ⟨C, paid, win⟩ := defeat (fun k => book k.unpair.1)
  refine ⟨C, paid, fun P hit => win P ?_⟩
  obtain ⟨i, k, ok⟩ := hit
  refine ⟨Nat.pair i k, fun n le => ?_⟩
  simpa using ok n ((Nat.right_le_pair i k).trans le)

def bound (b : ℕ → ℕ) : Menu := fun n =>
  (range (b n + 1)).image fun j => (Encodable.decode j : Option ℚ).getD 0

def Costly (b : ℕ → ℕ) (P : Path) :=
  ∀ N, ∃ n ≥ N, b n < Encodable.encode (P n n)

theorem escape (b : ℕ → ℕ → ℕ) :
    ∃ C : Code, Profile.Funded C.toTrader ∧
      ∀ P, ¬ ExploitsStream bits bitPayoff P (C.toTrader P) → ∀ i, Costly (b i) P := by
  obtain ⟨C, paid, win⟩ := eventual (fun i => bound (b i))
  refine ⟨C, paid, fun P safe i N => ?_⟩
  by_contra! cheap
  apply safe
  refine win P ⟨i, N, fun n le => ?_⟩
  exact mem_image.mpr ⟨Encodable.encode (P n n),
    mem_range.mpr (Nat.lt_succ_of_le (cheap n le)), by simp⟩

open Rati.LogicalInduction.Compact.Existence in
theorem no_catalogue (D : ℕ → Prices) (finite : ∀ i, FiniteMenus (D i)) :
    ∃ C : Code, Profile.Funded C.toTrader ∧
      ∀ i P, Admits (D i) P → ExploitsStream bits bitPayoff P (C.toTrader P) := by
  classical
  obtain ⟨C, paid, win⟩ := eventual fun i n => (finite i n n).toFinset
  exact ⟨C, paid, fun i P legal => win P
    ⟨i, 0, fun n _ => (finite i n n).mem_toFinset.mpr (legal n n)⟩⟩

end Catalogue

end Rati.LogicalInduction.Compact
