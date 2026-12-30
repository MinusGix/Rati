/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskBlocks
import Rati.LogicalInduction.CompactBandCriterion
import Rati.LogicalInduction.CompactDecisionFinite

/-!
# Which losses can happen together?

The two block models use the same claim names, eventual values,
proof dates and menus. Their markets give opposite answers.
On the independent stream, compare the portfolio test directly
to the interval formulation and its fixed-menu corollary.
-/

namespace LogicalPriceMenusExamples

open Rati.LogicalInduction
open Compact Compact.Risk OpenFrontier
open Universal.Effective.Load.Blocks (pay stream days harmonic proofDate)

#guard (List.range 7).map proofDate == [1, 3, 3, 7, 7, 7, 7]
#guard (List.range 7).map harmonic == [1, 1/2, 1/3, 1/4, 1/5, 1/6, 1/7]
#guard (List.range 5).map (fun n => pay (days 1) n) == [1, 0, 0, 1, 1]
#guard (List.range 5).map (fun n => pay {1} n) == [1, 0, 1, 1, 1]

theorem same_marginals (n i : ℕ) (p : ℚ) :
    (∃ w ∈ (stream true).atDay n, pay w i = p) ↔
      ∃ w ∈ (stream false).atDay n, pay w i = p :=
  Dependence.same n i p

theorem same_menus :
    Fits (restrict Dependence.prices) (fun _ _ => 1) ∧
    Joint (stream true) pay (restrict Dependence.prices) ∧
    ∃ q, Backed (stream false) pay q ∧ Forces (stream false) pay Dependence.prices q :=
  ⟨Dependence.one, Risk.joint (C := ℕ) (V := Bool) Dependence.together, Dependence.apart⟩

theorem independent : Model bits bitPayoff where
  unit := Band.unit
  live _ := ⟨fun _ => true, fun _ _ => rfl⟩
  fades := fades_of_final fun j => ⟨j+1, fun w hw => by simp [bitPayoff, hw j (Nat.lt_succ_self _)]⟩

theorem binary : Full bits bitPayoff := by
  intro i fresh
  unfold Risk.Open Known at fresh
  push Not at fresh
  obtain ⟨w, live, ne⟩ := fresh
  exact ⟨w, live, by unfold bitPayoff at ne ⊢; split at ne <;> simp_all⟩

variable {D : ℕ → ℕ → Set ℚ}

theorem interval_iff :
    Viable bits bitPayoff D ↔ Band.Viable D := by
  rw [Viable, cheap_iff_affordable independent binary, Band.viable_iff_joint]
  exact (Risk.joint_iff independent.ceiling).symm

theorem stationary (A : Set ℚ) :
    Joint bits bitPayoff (fun _ _ => A) ↔ Band.NearOne A :=
  Band.viable_iff_joint.symm.trans Band.constant_iff

theorem no_grids (A : Set ℚ) (finite : A.Finite) :
    ∃ q, Backed bits bitPayoff q ∧ Forces bits bitPayoff (fun _ _ => A) q :=
  (forces_iff independent.ceiling).mpr fun ok =>
    Decision.no_interval finite ((stationary A).mp ((Risk.joint_iff independent.ceiling).mpr ok))

end LogicalPriceMenusExamples
