/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPrimeNegative
import Rati.Condensation.ParityPrimePositive
import Rati.Condensation.ParityRiskPin

/-!
# A rational noise and two rational marks cannot give a three-way tie

The statement about the two marks is disjunctive. It does not identify
an irrational mark or decide the arithmetic of the crossing itself.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Arithmetic
open Real Set LogRelation

theorem no_rational_tie {p q r : ℚ} (t : Interior p q r) (small : p < 1 / 2)
    (eq : left p q r = side p q) (jointEq : joint p q r = side p q) : False := by
  obtain ⟨ℓ,hℓ,neg⟩ := denominator (x := 2*p) ⟨by linarith only [t.hp.1],
    by linarith only [small]⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [ord_mul two_ne_zero t.hp.1.ne'] at neg
  have h := balance (ℓ := ℓ) t (by linarith only [neg]) eq jointEq
  rcases h.cases with ⟨b,c⟩|⟨b,c⟩
  · exact h.not_negative b c
  exact h.not_nonnegative b c

theorem irrational_of_tie {p q r : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2))
    (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    (eq : left p q r = side p q) (jointEq : joint p q r = side p q) :
    Irrational p ∨ Irrational q ∨ Irrational r := by
  by_contra! all
  obtain ⟨a,rfl⟩ := exists_rat_of_not_irrational all.1
  obtain ⟨b,rfl⟩ := exists_rat_of_not_irrational all.2.1
  obtain ⟨c,rfl⟩ := exists_rat_of_not_irrational all.2.2
  have small : a < 1 / 2 := by
    rw [← Rat.cast_lt (K := ℝ)]; push_cast; exact hp.2
  refine no_rational_tie ⟨⟨by exact_mod_cast hp.1,by linarith only [small]⟩,
    ⟨by exact_mod_cast hq.1,by exact_mod_cast hq.2⟩,
    ⟨by exact_mod_cast hr.1,by exact_mod_cast hr.2⟩⟩ small eq jointEq

/-- For rational noise on or above the crossing, at least one of the two
event probabilities needed for the optimal flag code is irrational. -/
theorem irrational_mark {n : Noise} (hi : star.p ≤ n.p) (rat : ¬ Irrational n.p) :
    Irrational (Risk.first n) ∨ Irrational (Risk.second n) := by
  have h := pinScore_pinned n hi
  obtain ⟨a,b,c⟩ := h.biases
  obtain ⟨x,y,z⟩ := h.costs
  exact (irrational_of_tie ⟨n.pos,n.small⟩ ⟨a,b.trans c⟩ ⟨a.trans b,c⟩
    (x.trans y.symm) (z.trans y.symm)).resolve_left rat

end Rati.Condensation.NoisyParity.Masks.Priority.Arithmetic
