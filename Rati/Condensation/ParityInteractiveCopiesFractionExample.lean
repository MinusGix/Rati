/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesTie

/-!
# Certified contamination threshold at fifteen percent
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Condensation.Bracket
namespace Uncertain

private def lo : ℚ := 0.138434668804502
private def hi : ℚ := 0.138434668804503

/-- At 15% source noise, allowing 29% arbitrary prior mass
still leaves a unique winner. At 30% the two replies tie. -/
theorem fifteen (n : Noise) (h : n.p = 0.15) :
    tieFraction n ∈ Ioo (0.29492467797745 : ℝ) 0.29492467797746 := by
  have a : lo ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have b : hi ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have e : n.p = ((0.15 : ℚ) : ℝ) := by norm_num [h]
  obtain ⟨_,s,t,_⟩ := Trial.cost_estimates e a a
  obtain ⟨_,f,g,_⟩ := Trial.cost_estimates e b b
  rw [← e] at s t f g
  have x := (balance_sign n (Trial.unit a)).1.mp (sub_neg.mpr (s.lt t (by decide +kernel)))
  have y := (balance_sign n (Trial.unit b)).2.2.mp (sub_pos.mpr (g.lt f (by decide +kernel)))
  norm_num [lo,hi] at x y
  have r := zero_lt_one.trans (denominator n)
  rw [tieFraction,mem_Ioo,lt_div_iff₀ r,div_lt_iff₀ r,h]
  constructor <;> linarith only [x,y]

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
