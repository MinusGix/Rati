/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Payoff
import Rati.Learning.Disclosure
import Rati.Learning.CoordinateBit

/-!
# One binary guessing problem measures the loss from silence
-/

noncomputable section
namespace Rati.Learning.Channel

open Rati.Math

variable {Z : Type*} [Fintype Z] (s : Bool → ℝ)

/-- Error mass of an optimal bit guess with opposite silence
probabilities as the two unnormalized prior weights. -/
def overlap (K : Channel Bool Z ℝ) :=
  ∑ z, min (s true * K false z) (s false * K true z)

def guess (x a : Bool) : ℝ := if x = a then s (!x) else 0

theorem guess_value (K : Channel Bool Z ℝ) :
    K.optimum (guess s) = s false + s true - overlap s K := by
  rw [optimum_sum]
  have e (z) : (finMax fun a => ∑ x, K x z * guess s x a) =
      (s true * K false z + s false * K true z) -
        min (s true * K false z) (s false * K true z) := by
    rw [finMax_bool]
    simp [guess,mul_comm]
    grind
  simp only [e,overlap,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ProbDist.sum_eq_one,mul_one,add_comm (s true)]

variable (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1)

include hs in
theorem guess_spread : spread (guess s) = s false + s true := by
  simp [spread,finMax_bool,finMin_bool,guess,
    (hs false).1,(hs true).1]

theorem overlap_disclosure (t : Bool → ℝ) (ht : ∀ x, 0 ≤ t x ∧ t x ≤ 1)
    (h : ∀ x, 0 ≤ s x) :
    overlap s (disclosure t ht) = min (s true * t false) (s false * t true) := by
  simp [overlap,Fintype.sum_option,
    mul_nonneg (h false) (sub_nonneg.mpr (ht true).2),
    mul_nonneg (h true) (sub_nonneg.mpr (ht false).2)]

theorem necessary_overlap (K : Channel Bool Z ℝ) {ε : ℝ}
    (h : (disclosure s hs).Simulates K ε) :
    s false * s true ≤ overlap s K + ε * (s false + s true) := by
  have b := h.optimum_le (guess s)
  rw [guess_value,guess_value,guess_spread s hs,overlap_disclosure s s hs (fun x => (hs x).1),
    mul_comm (s true),min_self] at b
  linarith only [b]

end Rati.Learning.Channel
