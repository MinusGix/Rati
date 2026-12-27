/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RadicalCutoff
import Rati.Condensation.BitPairRows

/-!
# A sharp cutoff of two inspections at the cube root
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly Filter
variable {σ τ : Law Bool} {n r : ℕ}

private theorem cube_range (h : σ.p true ^ 3 = 1 / 2) :
    3 * σ.p true - 2 ∈ Ioo (0 : ℝ) 1 := by
  have a : 2 / 3 < σ.p true := by
    by_contra! c
    have y := pow_le_pow_left₀ (σ.pos true).le c 3
    rw [h] at y
    norm_num at y
  exact ⟨by linarith only [a],by linarith only [(bit_inside σ true).2]⟩

/-- A free pair need not give triples when copying a different law.
This is an exact cutoff for all sufficiently large lengths. -/
theorem cube_two (h : σ.p true ^ 3 = 1 / 2) (u : τ.p true = 3 * σ.p true - 2) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      ExactCode σ (fun _ => id) (withTag σ id τ) n r 0 ↔ r ≤ 2 := by
  have p : ¬∃ k, 3 = 2 ^ k := by
    rintro ⟨k,e⟩
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow
      (show 3 ∣ 2 ^ k by rw [← e]))
  obtain ⟨_,a,b,c⟩ := step_value (by decide) p h 1
  have g : Int.fract (stepSize 3 1 * σ.p true) = τ.p true := by
    have v := cube_range h
    have e : ⌊3 * σ.p true⌋ = 2 := Int.floor_eq_iff.mpr (by
      push_cast
      constructor <;> linarith only [v.1,v.2])
    rw [show stepSize 3 1 = 3 by decide, Nat.cast_ofNat, Int.fract, e,u]
    norm_num
  rw [g] at a b c
  have z : aeval (σ.p true) (radical 2 3) = 0 := radical_root Nat.prime_two (by simpa using h)
  apply bit_tag_cutoff (radical_irreducible Nat.prime_two (by decide)) z
    (by norm_num [radical]) (by norm_num [radical]) _ (fun t => c (t true))
  intro j
  cases j
  · have e := τ.p.sum_eq_one
    rw [Fintype.sum_bool] at e
    rwa [show τ.p false = 1 - τ.p true by linarith only [e]]
  exact a

/-- Both probabilities in the example are genuine interior biases. -/
theorem cube_two_exists :
    ∃ σ τ : Law Bool, σ.p true ^ 3 = 1 / 2 ∧ τ.p true = 3 * σ.p true - 2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
        ExactCode σ (fun _ => id) (withTag σ id τ) n r 0 ↔ r ≤ 2 := by
  obtain ⟨σ,h⟩ := half_exists (d := 3) (by decide)
  exact ⟨σ,toss _ (cube_range h),h,rfl,cube_two h rfl⟩

end Rati.Condensation.TwoReader.Experiment
