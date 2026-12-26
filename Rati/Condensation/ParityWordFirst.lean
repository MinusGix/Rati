/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWordRare
import Rati.Condensation.SavingWords

/-!
# The first length to beat silence is a true cutoff
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Silence
open Real Set TwoReader Masks Rati.Learning

open Weak
variable (n : Noise) {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V)

/-- Total savings, as opposed to savings per position, cannot
decrease when another pair is appended. -/
theorem monotone :
    Monotone fun k : ℕ => k * information n - blockValue (square n) read k := by
  simpa only [savingOverSilence,price,blockValue] using saving_words (square n) read

theorem monotone_masked :
    Monotone fun k : ℕ => k * information n - value n α β k := by
  simpa only [savingOverSilence,info_masked,price,value] using
    saving_masked_words (square n) read α β

/-- The first strict improvement on silence. -/
def First (cost : ℕ → ℝ) (j : ℕ) : Prop :=
  0 < j ∧ ∀ k : ℕ, cost k < k * information n ↔ j ≤ k

private theorem first_of_mono {cost : ℕ → ℝ} (nonneg : 0 ≤ cost 0)
    (mono : Monotone fun k : ℕ => k * information n - cost k)
    (wins : ∀ k : ℕ, 0 < k → log 2 ≤ k * information n → cost k < k * information n) :
    ∃! j, First n cost j := by
  classical
  have g : ∃ k : ℕ, cost k < k * information n := by
    obtain ⟨k,h⟩ := exists_nat_gt (log 2 / information n)
    have a := (div_lt_iff₀ (info_pos n)).mp h
    exact ⟨k,wins k (by
      by_contra! e
      rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,zero_mul] at a
      linarith only [a,ln_two.1]) a.le⟩
  let j := Nat.find g
  have hj : cost j < j * information n := Nat.find_spec g
  have h : First n cost j := by
    constructor
    · by_contra! e
      rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,zero_mul] at hj
      exact nonneg.not_gt hj
    intro k
    exact ⟨fun a => Nat.find_min' g a,
      fun le => sub_pos.mp ((sub_pos.mpr hj).trans_le (mono le))⟩
  exact ⟨j,h,fun l hl => le_antisymm ((hl.2 j).mp hj)
    ((h.2 l).mp ((hl.2 l).mpr le_rfl))⟩

theorem first_length : ∃! j, First n (blockValue (square n) read) j :=
  first_of_mono n (Law.bestExcess_nonneg _ _) (monotone n)
    (fun _ hk a => gain n hk (binEntropy_le_log_two.trans a))

theorem masked_first_length : ∃! j, First n (value n α β) j :=
  first_of_mono n (Law.bestExcess_nonneg _ _) (monotone_masked n α β)
    (fun _ hk a => masked_gain n α β hk (smallest α) (smallest β) false
      (binEntropy_le_log_two.trans a))

end Rati.Condensation.NoisyParity.Words.Silence
