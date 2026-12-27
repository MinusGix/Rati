/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesUncertain

/-!
# A common simulator for the same two mass bounds
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning
namespace Uncertain

def weights (W : Priors) := (fun w : ProbDist (Bool × Bool) ℝ => w.prob) '' W

private def envelope (i : Binary.Report) (t d : ℝ) : Priors :=
  {w | w (i.1, i.1) + w (i.1, !i.1) ≤ t ∧ w (i.1, !i.1) ≤ d}

private theorem convex_envelope (i : Binary.Report) (t d : ℝ) :
    Convex ℝ (weights (envelope i t d)) := by
  rintro _ ⟨u,⟨x,y⟩,rfl⟩ _ ⟨v,⟨z,w⟩,rfl⟩ a b p r e
  have q : b ≤ 1 := by linarith only [p,e]
  have f : 1-b = a := by linarith only [e]
  refine ⟨ProbDist.mix b r q u v,⟨?_,?_⟩,?_⟩
  · simp only [ProbDist.mix_apply,f]
    calc
      _ = a * (u (i.1, i.1) + u (i.1, !i.1)) +
          b * (v (i.1, i.1) + v (i.1, !i.1)) := by ring
      _ ≤ a*t+b*t := add_le_add (mul_le_mul_of_nonneg_left x p) (mul_le_mul_of_nonneg_left z r)
      _ = t := by rw [← add_mul,e,one_mul]
  · simp only [ProbDist.mix_apply,f]
    exact (add_le_add (mul_le_mul_of_nonneg_left y p) (mul_le_mul_of_nonneg_left w r)).trans_eq
      (by rw [← add_mul,e,one_mul])
  funext x
  simp [f]

variable {n : Noise} {μ : Law Bool} {i : Binary.Report} {W : Priors} {t d : ℝ} {m k : Mode}
  (h : Range n i W t d) (e : μ.p i.2 = rate n)

include h e

/-- A single simulator for all permitted priors incurs precisely
the loss witnessed by the decision comparison. The original set of
priors need not be convex. Its two mass bounds suffice. -/
theorem simulation (a : m ≠ .full) (b : k ≠ .full) :
    IsLeast {ε | (Dialogue.signal μ μ (record i m)).SimulatesOn
      (Dialogue.signal μ μ (record i k)) (weights W) ε} (cost (rate n) t d m k) := by
  have sub : W ⊆ envelope i t d := fun w z => ⟨h.row w z,h.limit w z⟩
  have r : Range n i (envelope i t d) t d := by
    refine ⟨h.pos,h.low,h.high,fun _ f => f.1,fun _ f => f.2,fun y p => ?_⟩
    obtain ⟨w,z,v⟩ := h.realizes y p
    exact ⟨w,sub z,v⟩
  have nn : ∀ w ∈ weights (envelope i t d), ∀ x, 0 ≤ w x := by
    rintro _ ⟨w,_,rfl⟩
    exact w.nonneg
  have g := (Channel.gainsOn_iff (convex_envelope i t d) nn).mpr (gains r e a b).2
  obtain ⟨G,v⟩ := g
  exact ⟨⟨G,fun _ f => v _ (image_mono sub f)⟩,
    fun _ c => Channel.SimulatesOn.bound c (gains h e a b).1⟩

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
