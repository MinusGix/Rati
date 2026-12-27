/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Channel

/-!
# Decision sets and Blackwell comparison
-/

noncomputable section
namespace Rati.Learning.Channel

universe v

variable {Θ R : Type*} {Y Z : Type v} [Fintype Y] [Fintype Z] [Field R]
  [LinearOrder R] [IsStrictOrderedRing R]

/-- For each action space, the set of all conditional action laws
achievable by a randomized rule. These capture more than the value
of any one loss function. -/
def decisions (K : Channel Θ Y R) (A : Type v) [Fintype A] : Set (Channel Θ A R) :=
  {P | K.BlackwellDominates P}

variable {K : Channel Θ Y R} {L : Channel Θ Z R}

theorem decisions_le : L.decisions ≤ K.decisions ↔ K.BlackwellDominates L :=
  ⟨fun h => h Z _ (BlackwellDominates.refl _),fun h _ _ _ a => h.trans a⟩

theorem decisions_eq :
    K.decisions = L.decisions ↔ K.BlackwellDominates L ∧ L.BlackwellDominates K := by
  rw [← decisions_le,← decisions_le]
  exact ⟨fun e => ⟨e.ge,e.le⟩,fun ⟨l,r⟩ => le_antisymm r l⟩

end Rati.Learning.Channel
