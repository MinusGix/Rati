/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactComputable
import Rati.LogicalInduction.CompactProfileDetector

/-!
# An opening price as a certificate

The first program asks for any reduced denominator larger than
the input. A witness is easy to choose here. Next compare other
primitive recursive tests for which no computable choice is possible.
-/

namespace LogicalComputableSearchExamples

open Rati.LogicalInduction
open Compact Compact.ComputableSearch OpenFrontier
open Compact.Existence (digits)
open Compact.Profile (Path)
open scoped Universal.Groups.Program

def lower (i : ℕ) (ds : ℕ × ℕ) := decide (i ≤ ds.1)

theorem elementary : Primrec₂ lower :=
  (Primrec.nat_le.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).decide

#guard (List.range 4).map (fun i => first lower 2 [i, 0, 0]) == [false, false, true, true]
#guard digits (fun _ _ => 2/3) 0 == 2
#guard checkOrder (first lower) 2 [1] == [(0,0)]
#guard (List.range 4).map Nat.unpair == [(0,0), (0,1), (1,0), (1,1)]
#guard checkOrder (first lower) 2 [1,1,1] == [(2,-1/2)]
#guard checkOrder (first lower) 2 [2/3,1,1] == [(2,0)]

theorem exactly (i : ℕ) (P : Path) :
    (¬ ExploitsStream bits bitPayoff P (judge lower i P)) ↔ i < (P 0 0).den := by
  rw [judge_safe]
  have pos := (P 0 0).den_pos
  constructor
  · intro ok
    have valid : i ≤ (P 0 0).den - 1 := of_decide_eq_true (ok 0)
    omega
  exact fun high _ => decide_eq_true (show i ≤ (P 0 0).den - 1 by omega)

theorem can_choose :
    Primitive (judge lower) ∧ ∃ f : ℕ → ℚ, Computable f ∧
      ∀ i, ∃ P : Path, P 0 0 = f i ∧ Solves (judge lower i) P :=
  ⟨judge_primitive elementary,
    (selector_iff lower).mpr ⟨id, Computable.id, fun _ _ => decide_eq_true le_rfl⟩⟩

/-- Each instance has a computable constant solution, with no computable
rule for picking even its first quote uniformly in the instance. -/
theorem two_prices :
    (∀ i, ∃ p ∈ ({1, 1/2} : Finset ℚ), Solves (binary i) (fun _ _ => p)) ∧
    ¬ ∃ f : ℕ → ℚ, Computable f ∧ ∀ i, ∃ P : Path, P 0 0 = f i ∧ Solves (binary i) P :=
  binary_no_selector.2

theorem wrong_on_a_tail (f : ℕ → ℚ) (comp : Computable f) :
    ∃ N, ∀ i ≥ N, ∀ P : Path, P 0 0 = f i →
      ExploitsStream bits bitPayoff P (requireBound i P) :=
  eventually_wrong comp

end LogicalComputableSearchExamples
