/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Extraction

/-!
# Independent experiments on a word of states

Each state coordinate is used once. Restricting the input to constant
words gives the repeated-observation channel `iid`.
-/

noncomputable section
namespace Rati.Learning.Channel
open Function

variable {X Y Z R : Type*} [Fintype Y] [Fintype Z]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Run one copy of the channel at each corresponding input. -/
def power (K : Channel X Y R) (k : ℕ) : Channel (Fin k → X) (Fin k → Y) R :=
  piProd (fun i => ⟨fun x => K (x i)⟩)

@[simp] theorem power_apply (K : Channel X Y R) (k : ℕ) (x : Fin k → X) (y : Fin k → Y) :
    K.power k x y = ∏ i, K (x i) (y i) := rfl

theorem power_const (K : Channel X Y R) (k : ℕ) (x : X) :
    K.power k (fun _ => x) = K.iid k x := rfl

theorem power_comp (K : Channel X Y R) (L : Channel Y Z R) (k : ℕ) :
    (L.comp K).power k = (L.power k).comp (K.power k) := by
  ext x z
  simp only [power_apply,comp_apply,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum _

theorem BlackwellDominates.power {K : Channel X Y R} {L : Channel X Z R}
    (h : K.BlackwellDominates L) (k : ℕ) : (K.power k).BlackwellDominates (L.power k) := by
  obtain ⟨G,rfl⟩ := h
  exact ⟨G.power k,(K.power_comp G k).symm⟩

end Rati.Learning.Channel
