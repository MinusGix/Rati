/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveThirdTurn
import Rati.Condensation.ParityInteractiveThreeCosts

/-!
# A strict advantage for a third public message with prescribed masks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.ThirdTurn
open Real Set Priority Local Parallel TwoReader Rati.Condensation.Bracket

open Alternating

/-- The full vector for a three-message transcript, using only
single-bit announcements until the first success. -/
def exampleCosts := costs source (1/128) (11/64) (11/64)

theorem offered : exampleCosts ∈ (protocol 3).available source mask mask := by
  refine Alternating.available source ?_ early ⟨_,later⟩ later
  rintro (_ | (_ | _)) <;> simp [small,regular]

private theorem reply_bound :
    Priority.left source.p (11/64) (1/128 + 11/64) +
      surcharge source.p (1/128) (11/64) (11/64) < 0.252 := by
  have k := Trial.cost_estimates sample (show (11/64 : ℚ) ∈ Ioo 0 1 by decide +kernel)
    (show (23/128 : ℚ) ∈ Ioo 0 1 by decide +kernel)
  have s := (binary_spec (show (1/23 : ℚ) ∈ Ioo 0 1 by decide +kernel)).scale
    (k := (1 - (1-1/8)*(11/64))*(23/128)/2) (by decide +kernel)
  have t := (binary_spec (show ((1-1/8)*(1/128) : ℚ) ∈ Ioo 0 1 by decide +kernel)).scale
    (k := (11/64)/2) (by decide +kernel)
  have e := (k.1.add (s.add t)).lt (exact_rat 0.252) (by decide +kernel)
  rw [sample,surcharge,split_eq (by norm_num),show (1:ℝ)/128 + 11/64 = 23/128 by norm_num]
  norm_num at e ⊢
  linarith only [e]

theorem lead : maxExcess exampleCosts = Priority.left source.p (1/128) (11/64) ∧
    0.2619 < Priority.left source.p (1/128) (11/64) ∧
    Priority.left source.p (1/128) (11/64) < 0.262 := by
  have t : (11/64 : ℚ) ∈ Ioo 0 1 := by decide +kernel
  have a := (Trial.cost_estimates sample (show (1/128 : ℚ) ∈ Ioo 0 1 by decide +kernel) t).1
  have j := (Trial.cost_estimates sample t (show (23/128 : ℚ) ∈ Ioo 0 1 by decide +kernel)).2.2.1
  have l := (exact_rat 0.2619).lt a (by decide +kernel)
  have u := a.lt (exact_rat 0.262) (by decide +kernel)
  have r := j.lt (exact_rat 0.259) (by decide +kernel)
  have b := reply_bound
  simp only [maxExcess,exampleCosts,costs,sample]
  rw [sample] at b
  norm_num at l u b r ⊢
  have m := (b.trans (lt_trans (by norm_num : (63:ℝ)/250 < 2619/10000) l)).le
  exact ⟨by rw [max_eq_left m,max_eq_left (by linarith only [r,l])],l,u⟩

theorem size : 0.2619 < maxExcess exampleCosts ∧ maxExcess exampleCosts < 0.262 :=
  lead.1.symm ▸ lead.2

/-- Allowing a third public message strictly improves the minimum
for these prescribed independent laws. The two-message lower bound
covers either speaker order, extensions and all finite alphabets. -/
theorem third_beats_two :
    ∃ z ∈ (protocol 3).available source mask mask,
      ∀ t ∈ (protocol 2).available source mask mask, maxExcess z + 0.0015 < maxExcess t := by
  refine ⟨_,offered,fun t h => lt_of_lt_of_le ?_ (minimum.2 ⟨t,h,rfl⟩)⟩
  linarith only [size.2,bracket.1]

end Rati.Condensation.NoisyParity.Masks.Interactive.ThirdTurn
