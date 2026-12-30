/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveGraded
import examples.GradedProposer

/-!
The hidden value of a claim may be any rational degree. Day zero publicly
corrects a low proposal. Day one branches on that publication. Even the
size of the new order changes, so the two paths use different resolutions.
-/

namespace AdaptiveGradedExamples

open Rati.LogicalInduction Rati.LogicalInduction.AdaptiveGraded
open GradedExamples (worlds value)

def switch : Adaptive.Policy Unit where
  day
    | 0, _ => ⟨[((), .const 2)]⟩
    | n+1, h =>
      if h ⟨0, Nat.succ_pos n⟩ () < 1/2 then ⟨[((), .const 4)]⟩
      else ⟨[((), .add (.price 0 ()) (.const 1))]⟩
  causal n h := by
    cases n with
    | zero => exact le_rfl
    | succ n =>
      dsimp only
      split <;> exact Nat.zero_le _

def policies (k : ℕ) : Adaptive.Policy Unit :=
  if k = 0 then switch else ⟨fun _ _ => ⟨[]⟩, fun n _ => Nat.zero_le n⟩

def fp : Existence.FiniteProjectionStream (worlds Unit) (payout value) :=
  GradedExamples.UniformAtoms.table Nat.succ (fun n => by positivity)

def model (_ : ℕ) (_ : Market Unit ℚ) (_ : Unit) : ℚ := 1/4

def published := market policies fp model

theorem protectedPrices :
    IsLogicalInductorStream (worlds Unit) value
      (Set.range fun k => (policies k).toTrader published) published :=
  market_li policies fp model (fun w _ φ => (w φ).property)

#guard published 0 () = 1/2
#guard slot policies published 0 + 1 = 5
#guard slot policies published 1 + 1 = 9
#guard slot policies (fun _ _ => 1/4) 1 + 1 = 17
#eval (List.range 2).map fun n => (published n (), slot policies published n + 1)

end AdaptiveGradedExamples
