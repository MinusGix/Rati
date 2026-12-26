/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBracket

/-!
# Rational bounds for the costs of one pair of marks

The priority and separate-message formulas share the same second
singleton and joint excesses. They can both be checked directly.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Trial
open Real Set Rati.Condensation.Bracket

def jointB (p q r : ℚ) :=
  add (add (add (add (ln 2) (neg (Bracket.binary p))) (firstB p q r)) (otherB p q))
    (neg (totalB p q r))

variable {p q r : ℚ} {n : Noise}

theorem unit {x : ℚ} (h : x ∈ Ioo (0 : ℚ) 1) : (x:ℝ) ∈ Icc (0:ℝ) 1 :=
  ⟨(Rat.cast_pos.mpr h.1).le,by exact_mod_cast h.2.le⟩

theorem noise_mem (sample : n.p = p) : p ∈ Ioo (0 : ℚ) 1 :=
  ⟨Rat.cast_pos.mp (n.pos.trans_eq sample),
    Rat.cast_lt.mp (by rw [← sample,Rat.cast_one]; linarith [n.small])⟩

theorem cost_estimates (sample : n.p = p)
    (hq : q ∈ Ioo (0 : ℚ) 1) (hr : r ∈ Ioo (0 : ℚ) 1) :
    Holds (firstB p q r) (left p q r) ∧ Holds (otherB p q) (side p q) ∧
    Holds (jointB p q r) (joint p q r) ∧
    Holds (scale (1/2) (Bracket.binary p)) (binEntropy p / 2) := by
  have hp := noise_mem sample
  obtain ⟨a,b,e,g⟩ := estimates p q r hp hq hr
  refine ⟨a,b,?_,g⟩
  simpa only [jointB,joint,sub_eq_add_neg] using
    ((((two.add (binary_spec hp).neg).add a).add b).add e.neg)

end Rati.Condensation.NoisyParity.Masks.Priority.Trial
