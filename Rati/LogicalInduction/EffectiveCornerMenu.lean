/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReader
import Rati.LogicalInduction.Adaptive

/-!
# A common Lipschitz bound for finitely many order choices

Through a fixed date only a finite square of the enumeration matters.
A finite menu in each entry gives finitely many tables. The firm replays
each table exactly at every candidate quote, so one bound works for all
choices. Both quotes in a comparison use the same choice.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner

open Existence Adaptive

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}

/-- No continuity in the menu parameter is required. -/
theorem menu_lipschitz [DecidableEq Φ] (fp : FiniteProjectionStream W eval)
    (unit : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (e : ℚ → ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (hhist : ∀ d φ, 0 ≤ hist d φ ∧ hist d φ ≤ 1) (n : ℕ)
    (finite : ∀ i ≤ n, ∀ d ≤ n, (Set.range fun a => (e a i).day d).Finite) :
    ∃ L : ℚ, 0 ≤ L ∧ ∀ (a : ℚ) (V₁ V₂ : Φ → ℚ),
      (∀ φ, 0 ≤ V₁ φ ∧ V₁ φ ≤ 1) → (∀ φ, 0 ≤ V₂ φ ∧ V₂ φ ≤ 1) →
      ∀ δ : ℚ, 0 ≤ δ → (∀ φ, |V₁ φ - V₂ φ| ≤ δ) →
      ∀ φ, |tradingFirmDay fp (e a) hist n V₁ φ - tradingFirmDay fp (e a) hist n V₂ φ| ≤
        L * δ := by
  let table (a : ℚ) (p : Fin (n+1) × Fin (n+1)) := (e a p.1.val).day p.2.val
  have cells (p : Fin (n+1) × Fin (n+1)) : (Set.range fun a => table a p).Finite :=
    finite p.1.val (Nat.le_of_lt_succ p.1.isLt) p.2.val (Nat.le_of_lt_succ p.2.isLt)
  have tables : (Set.range table).Finite := by
    refine (Set.Finite.pi' cells).subset ?_
    rintro _ ⟨a, rfl⟩ p
    exact ⟨a, rfl⟩
  let rep := Function.invFun table
  have replay (a : ℚ) : Replay (e a) (e (rep (table a))) n := by
    intro i hi d hd
    have eq : table (rep (table a)) = table a := Function.invFun_eq ⟨a, rfl⟩
    exact congrFun eq.symm (⟨i, Nat.lt_succ_of_le hi⟩, ⟨d, Nat.lt_succ_of_le hd⟩)
  choose K nn lip using fun a => tradingFirmDay_lipschitz fp unit (e a) hist hhist n
  obtain ⟨L, cap⟩ := (tables.image (fun t => K (rep t))).bddAbove
  have bound (a : ℚ) : K (rep (table a)) ≤ L := cap ⟨table a, Set.mem_range_self a, rfl⟩
  have pos := (nn _).trans (bound 0)
  refine ⟨L, pos, fun a V₁ V₂ h₁ h₂ δ hd near φ => ?_⟩
  rw [(replay a).firm fp hist V₁, (replay a).firm fp hist V₂]
  by_cases active : φ ∈ tradingFirmClaims (e (rep (table a))) n
  · exact (lip _ V₁ V₂ h₁ h₂ δ hd (fun j _ => near j) φ active).trans
      (mul_le_mul_of_nonneg_right (bound a) hd)
  have zero (V) : tradingFirmDay fp (e (rep (table a))) hist n V φ = 0 :=
    Finsupp.notMem_support_iff.mp fun mem =>
      active (tradingFirmDay_support_subset fp _ hist n V mem)
  rw [zero, zero, sub_self, abs_zero]
  exact mul_nonneg pos hd

end Rati.LogicalInduction.Universal.Effective.Corner
