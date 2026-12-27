/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicAccuracy

/-!
# No smaller multiplicative guarantee is possible

Even with equal prediction accuracies and a Blackwell ordering,
the worst possible ratio of full gain to binary gain is the
maximum of one and two minus three times the disagreement rate.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel TwoState

variable (n : Noise) {u v : ℝ} (hu : u ∈ Icc 0 (1 / 2 : ℝ))

/-- When the erasure is sufficiently frequent, a rescaled
breakpoint beats every other binary decision. -/
theorem value_cut (h : span n * u ≤ room n)
    (g : span n * u ≤ (1 + 2 * room n) * v) :
    binaryValue n u v = advantage n u v / charge n u := by
  rw [binaryValue,ite_eq_left h,max_eq_left_iff,le_div_iff₀
    (zero_lt_one.trans_le ((charge_one n u).mpr h)),edgeValue,advantage,charge]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]

include hu in
theorem equal_value :
    binaryValue n u u = advantage n u u / max 1 (charge n u) := by
  by_cases a : span n * u ≤ room n
  · rw [max_eq_right ((charge_one n u).mpr a)]
    apply value_cut n a
    apply mul_le_mul_of_nonneg_right _ hu.1
    unfold span room
    linarith only [n.small]
  rw [max_eq_left (le_of_not_ge (mt (charge_one n u).mp a)),div_one,binaryValue,ite_eq_right a]

theorem value_pos (p : 0 < u) (q : u < 1 / 2) : 0 < advantage n u u :=
  mul_pos (mul_pos (span_pos n) p) (by linarith only [q])

/-- Any proposed smaller factor fails, even within the
equal-accuracy subfamily. -/
theorem smaller {c : ℝ} (h : c < ratio n) :
    ∃ u ∈ Ioo (0 : ℝ) (1 / 2), c * binaryValue n u u < advantage n u u := by
  obtain ⟨s,g,d⟩ : ∃ s ∈ Ioo (0 : ℝ) (1 / 2), c < max 1 (charge n s) := by
    rcases lt_or_ge c 1 with t|t
    · exact ⟨1 / 4,by norm_num,t.trans_le (le_max_left _ _)⟩
    have f := (lt_max_iff.mp h).resolve_left t.not_gt
    let s := (2 - 3 * n.p - c) / 4
    have a : 0 < s := by unfold s; linarith only [f]
    have b : s < 1 / 2 := by unfold s; linarith only [n.pos,t]
    have e := mul_lt_of_lt_one_left a (show span n < 1 by unfold span; linarith only [n.pos])
    refine ⟨s,⟨a,b⟩,lt_max_of_lt_right ?_⟩
    unfold charge room
    unfold s at e a ⊢
    linarith only [e,a]
  have i := Ioo_subset_Icc_self g
  refine ⟨s,g,?_⟩
  rw [equal_value n i,← mul_div_assoc,div_lt_iff₀ (zero_lt_one.trans_le (le_max_left _ _)),
    mul_comm c]
  exact mul_lt_mul_of_pos_left d (value_pos n g.1 g.2)

def captures (c : ℝ) :=
  ∀ {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z]
    {K : Channel (Bool × Bool) Y ℝ} {L : Channel (Bool × Bool) Z ℝ},
      Available n K → Available n L → ∃ b ∈ values n Bool K L,
        c * b ∈ upperBounds (K.gains L (prior n).prob)

theorem sharp_ratio : IsLeast {c | 0 ≤ c ∧ captures n c} (ratio n) := by
  constructor
  · refine ⟨(ratio_pos n).le,fun {_ _} _ _ _ _ {_ _} k l => ⟨_,guarantee n k l,?_⟩⟩
    rw [mul_div_cancel₀ _ (ratio_pos n).ne']
    exact upper n k l
  rintro c ⟨p,g⟩
  by_contra! e
  obtain ⟨s,h,t⟩ := smaller n e
  have i := Ioo_subset_Icc_self h
  obtain ⟨b,f,d⟩ := g (noisy_available n i) (missing_available n i)
  exact t.not_ge ((d (full n i i).1).trans (mul_le_mul_of_nonneg_left ((binary n i i).2 f) p))

end Rati.Condensation.NoisyParity.Words.Public
