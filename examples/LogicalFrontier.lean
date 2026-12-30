/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderHorizon
import Rati.LogicalInduction.EffectiveTraderPhase
import Rati.LogicalInduction.EffectiveSignalExample
import Rati.LogicalInduction.EffectiveSignalComplete
import Rati.LogicalInduction.EffectiveDialogueExamples
import Rati.LogicalInduction.EffectiveLoadBlocks
import Rati.LogicalInduction.EffectiveLoadCriterion
import Rati.LogicalInduction.EffectiveLoadResidual
import Rati.LogicalInduction.EffectiveLoadExamples

/-!
# What a trader learns before placing an order

All prices, discounts, orders and loss bounds are rational. The first
calculations run the actual strategies. The last two theorems quantify
over every countable family of policies in the observation model.
-/

namespace Rati.LogicalInduction.Universal.Effective.Examples

open Diagonal.Game OpenFrontier

/- Three rounds, one unit of capital. At the boundary, sell four shares.
The branch where the claim fails already meets the target, so the rule
stops. On the other side of the boundary the rule buys instead. -/
#guard Horizon.rule 1 3 [] (1/4) == -4
#guard branch 1 (Horizon.rule 1 3) [] (1/4) == 4
#guard Diagonal.Game.capital 1 (Horizon.rule 1 3) [1/4] == 0
#guard Horizon.rule 1 3 [1/4] (1/2) == 0
#guard Horizon.rule 1 3 [] (1/2) == 4/3

theorem three_rounds (H : ℚ) :
    (∃ f, Solvent 1 f ∧ Forces 1 f H 3) ↔ H ≤ 4 := by
  rw [horizon_iff]
  norm_num

/- A phase starts at 1 + 1/4 and aims for eight. -/
#guard phase 8 2 [] (1/32) == -8
#guard phase 8 2 [] (1/16) == 5/4
#guard phase 8 2 [1/32] (1/16) == 0

/- The parity masks cancel when the reader can ask both questions. -/
#guard (Reader.masked false (1/2), Reader.masked true (1/2)) == (true, false)
#guard (Reader.masked false (1/3), Reader.masked true (1/3)) == (false, false)

theorem masking :
    (∀ b, Reader.Protects bits bitPayoff (fun _ : Unit => Reader.masked b) id) ∧
    ¬ Reader.Protects bits bitPayoff Reader.masked id :=
  ⟨fun b => Reader.bits_iff.mpr (Reader.room_masked b),
    Reader.bits_iff.not.mpr Reader.not_room_masked⟩

/-- A single answer label may depend on how far from zero we look. -/
theorem layers :
    Signal.Protects bits bitPayoff Signal.layers id ∧
    ∀ c : ℚ, 0 < c → ∀ k, ¬ Signal.DenseAnswer Signal.layers 0 c k :=
  ⟨Signal.bits_iff.mpr Signal.interior_layers, fun _ => Signal.not_denseAnswer_layers⟩

section Blocks

open Load.Blocks

#guard (List.range 8).map proofDate == [1, 3, 3, 7, 7, 7, 7, 15]
#guard signal 3 (1/5)
#guard !(signal 3 (1/4))

/-- Every claim has the same proof schedule in the two systems.
A single harmonic threshold per date nevertheless separates them. -/
theorem same_proofs :
    (∀ n i, (∀ w ∈ joint.atDay n, pay w i = 1) ↔
      ∀ w ∈ isolated.atDay n, pay w i = 1) ∧
    Moving.Protects joint pay signal id ∧ ¬ Moving.Protects isolated pay signal id := by
  refine ⟨fun n i => (one_iff true n i).trans (one_iff false n i).symm, ?_, ?_⟩
  · exact (Load.direct_iff (openDays true) (settles true) (fun w _ => unit w)).mpr windows_joint
  exact (Load.direct_iff (openDays false) (settles false)
    (fun w _ => unit w)).not.mpr not_windows_isolated

/-- The positive example also has a market satisfying the core LIA
properties in the presence of any additional countable set of fixed traders. -/
theorem complete_market {B : Set (Trader ℕ ℚ)} (fixed : B.Countable)
    {C : Set (Bool → Adaptive.Policy ℕ)} (count : C.Countable) :
    ∃ P : Market ℕ ℚ, Complete.SatisfiesCompleteLIA joint pay P ∧
      IsLogicalInductorStream joint pay B P ∧ IsLogicalInductorStream joint pay
        ((fun r => Moving.execute signal id r P) '' C) P :=
  same_proofs.2.1.complete (fun w _ => unit w) ⟨_, (survives true).1⟩ fixed count

end Blocks

section Residual

open Load.Residual

/-- Even if one claim may remain false forever and no positive fraction
of the initial risk is guaranteed to return, one loss per world suffices
to recover the same criterion as for next-day proofs. -/
theorem persistent {σ : Type*} (s : ℕ → ℚ → σ) :
    ¬ Load.Renews stream (pay 0) ∧
    (Moving.Protects stream (pay 0) s id ↔ Moving.Windows s) := by
  have h := openDays (r := 0) le_rfl zero_le_one
  have ref : ∀ n, Respects (stream.atDay n) (pay 0) (fun _ => 1) := by
    have eq : (fun _ => (1 : ℚ)) = pay 0 none := funext fun _ => rfl
    rw [eq]
    exact fun n _ _ lo _ => lo none (Set.mem_iInter.mp (survives 0).1 n)
  refine ⟨zero_recovery.1, ?_⟩
  rw [Load.direct_iff_of_tails h zero_recovery.2 (fun w _ => unit le_rfl zero_le_one w) ref]
  refine ⟨?_, Load.Windows.of_moving h⟩
  rintro ⟨c, hp, le, a, cost, dense⟩
  exact ⟨c, hp, le, a, (cost_iff le_rfl zero_le_one).mp cost, dense⟩

end Residual

end Rati.LogicalInduction.Universal.Effective.Examples
