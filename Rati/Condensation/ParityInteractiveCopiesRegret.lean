/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesSelection

/-!
# Choosing an optimal reply before the future decision is known
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Disclosure

/-- The smallest possible worst-case Bayes loss against the other
price-optimal answers with that same opening and miss rule. -/
def regret (n : Noise) :=
  if n.p ≤ Disclosure.bit.limit.p then 0 else
  if n.p ≤ heavy.limit.p then heavyLoss (rate n) else rareLoss (rate n)

/-- Among the available replies, these minimize worst decision loss. -/
def Robust (n : Noise) (m : Mode) :=
  if n.p ≤ Disclosure.bit.limit.p then m = .bit ∨ m = .split else
  if n.p ≤ heavy.limit.p then m = .heavy else m = .rare ∨ m = .both

variable {n : Noise} {m k : Mode}

/-- With no prior information both caps are one. -/
theorem regret_all (n : Noise) : Uncertain.regret n 1 1 = regret n := by
  obtain ⟨a,b,_⟩ := Uncertain.directions (t := 1) (d := 1) (rate_mem n)
  rw [Uncertain.cost_all,heavy_both (rate_mem n)] at a
  rw [Uncertain.cost_all,rare_both (rate_mem n)] at b
  rw [Uncertain.regret,regret,a,b]

theorem robust_all (n : Noise) (m : Mode) : Uncertain.Robust n 1 1 m ↔ Robust n m := by
  have h : 1 / (2-rate n) ≤ 1 :=
    div_le_one_of_le₀ (by linarith only [(rate_mem n).2]) (by linarith only [(rate_mem n).2])
  simp only [Uncertain.Robust,Robust,h,and_true]

theorem regret_upper (a : Repeats n m) (r : Robust n m) (v : Repeats n k) :
    penalty (rate n) m k ≤ regret n := by
  rw [← Uncertain.cost_all,← regret_all]
  exact Uncertain.regret_upper zero_lt_one zero_lt_one a ((robust_all _ _).mpr r) v

theorem regret_lower (a : Repeats n m) :
    ∃ k, Repeats n k ∧ regret n ≤ penalty (rate n) m k ∧
      (penalty (rate n) m k ≤ regret n → Robust n m) := by
  simpa only [Uncertain.cost_all,regret_all,robust_all] using
    Uncertain.regret_lower zero_lt_one zero_lt_one a

theorem exists_robust (b : switchNoise.p ≤ n.p) : ∃ m, Repeats n m ∧ Robust n m := by
  simpa only [robust_all] using Uncertain.exists_robust (t := 1) (d := 1) b

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
