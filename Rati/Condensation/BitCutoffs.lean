/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitBounded
import Rati.Condensation.RadicalCutoff

/-!
# Unboundedly many finite thresholds for every failed slope test
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly Filter
variable {σ : Law Bool} {Q : ℤ[X]}

/-- A failed slope test at unit endpoints is visible at arbitrarily
high finite orders. The cutoff can depend on the tag. -/
theorem arbitrarily_large_cutoffs (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q)) (h : ¬ IsCoprime Q (derivative Q))
    (r : ℕ) :
    ∃ (τ : Law Bool) (k : ℕ), r < k ∧
      ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
        ExactCode σ (fun _ => id) (withTag σ id τ) n s 0 ↔ s ≤ k := by
  classical
  obtain ⟨y,v,a,c,d⟩ := temporary_pair i z (bit_inside σ true) l h r
  let τ := toss y v
  let P (k : ℕ) := ∀ j, OrderValue Q (σ.p true) k (τ.p j)
  have u : P r := by
    intro j
    cases j
    · exact c
    exact a
  have e : ∃ k, ¬ P k := by
    by_contra! w
    exact d fun k => w k true
  have g : r < Nat.find e := lt_of_not_ge fun s =>
    Nat.find_spec e (fun j => (u j).mono s)
  obtain ⟨k,w⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
  have y : ¬ P (k+1) := by rw [← Nat.succ_eq_add_one,← w]; exact Nat.find_spec e
  refine ⟨τ,k+1,g.trans_eq w,bit_tag_cutoff i z l b ?_ y⟩
  exact not_not.mp (Nat.find_min e (show k < Nat.find e by omega))

end Rati.Condensation.TwoReader.Experiment
