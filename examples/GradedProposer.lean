/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.GradedProposer

/-!
# Executing a market with infinitely many possible values per claim

Each atom takes an independent rational degree. A finite query can contain
several dates for one atom with different rounding grids. The maximum of
their lower endpoints is the least possible degree, so testing this one
assignment decides joint realizability exactly. No world enumeration is used.
-/

namespace GradedExamples

open Rati.LogicalInduction Rati.LogicalInduction.GradedClaims
open Rati.LogicalInduction.GradedProposer

abbrev Degree := Set.Icc (0 : ℚ) 1

variable {Φ : Type} [DecidableEq Φ] (enum : ℕ → ExprStrategy Φ ℚ)

def worlds (Φ : Type) : WorldStream (Φ → Degree) := .const Set.univ
def value (w : Φ → Degree) (φ : Φ) : ℚ := (w φ).val

namespace UniformAtoms

variable (m : ℕ → ℕ) (pos : ∀ n, 0 < (m n : ℚ))

def lower (n : ℕ) (i : Fin (m n + 1)) : Degree :=
  ⟨(i.val : ℚ) / m n,
    div_nonneg (Nat.cast_nonneg _) (pos _).le,
    (div_le_one (pos _)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

omit [DecidableEq Φ] in
theorem lower_iff (n : ℕ) (i : Fin (m n + 1)) (d : Degree) :
    lower m pos n i ≤ d ↔ i ≤ bin (m n) d.val := by
  change (i.val : ℚ) / m n ≤ d.val ↔
    i.val ≤ min (m n) ⌊(m n : ℚ) * d.val⌋₊
  rw [div_le_iff₀ (pos _), mul_comm d.val, le_min_iff]
  exact ⟨fun h => ⟨Nat.le_of_lt_succ i.isLt, Nat.le_floor h⟩,
    fun h => (Nat.cast_le.mpr h.2).trans
      (Nat.floor_le (mul_nonneg (pos _).le d.property.1))⟩

variable (S : Finset (ℕ × Φ)) (b : Grid.Bins m S)

def candidate (φ : Φ) : Degree :=
  Finset.univ.sup fun x : S => if x.val.2 = φ then lower m pos x.val.1 (b x) else ⊥

theorem realized_iff (n : ℕ) :
    Grid.Realized m (worlds Φ) value n S b ↔
      ∀ x : S, bin (m x.val.1) (candidate m pos S b x.val.2).val = b x := by
  constructor
  · rintro ⟨w, _, hw⟩ x
    have small (φ) : candidate m pos S b φ ≤ w φ := by
      apply Finset.sup_le
      intro y _
      split
      next he =>
        subst φ
        exact (lower_iff m pos _ _ _).mpr (hw y).ge
      next => exact bot_le
    have lo : lower m pos x.val.1 (b x) ≤ candidate m pos S b x.val.2 := by
      simpa [candidate] using (Finset.le_sup
        (f := fun y : S => if y.val.2 = x.val.2 then lower m pos y.val.1 (b y) else ⊥)
        (Finset.mem_univ x))
    refine le_antisymm ?_ ((lower_iff m pos _ _ _).mp lo)
    rw [← hw x]
    exact min_le_min_left _ (Nat.floor_mono (mul_le_mul_of_nonneg_left
      (Subtype.coe_le_coe.mpr (small _)) (pos _).le))
  · exact fun h => ⟨candidate m pos S b, Set.mem_univ _, h⟩

def table := Grid.projection (W := worlds Φ) (eval := value) m pos fun n S b =>
  decidable_of_iff _ (realized_iff m pos S b n).symm

end UniformAtoms

def table := UniformAtoms.table (Φ := Φ) (ticks enum) (ticks_pos enum)

theorem core [Encodable Φ] (model : ℕ → Market Φ ℚ → Φ → ℚ) :
    Complete.SatisfiesCompleteLIA (worlds Φ) value (market Proposer.coreEnum
      (table Proposer.coreEnum) model) :=
  core_properties model _ (fun w _ x => (w x).property)
    ⟨fun _ => ⊥, Set.mem_iInter.mpr fun _ => Set.mem_univ _⟩

def buyers (_ : ℕ) : ExprStrategy Unit ℚ where
  day _ := ⟨[((), .const 2)]⟩
  causal _ := Nat.zero_le _

def published := market buyers (table buyers) (fun _ _ _ => 1/4)

#guard published 0 () = 1/2
#eval (List.range 2).map fun n => published n ()

end GradedExamples
