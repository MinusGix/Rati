/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateGuesses
import Rati.Math.TentChords

/-!
# Binary Bayes error as a concave profile

Use total prior mass r. A perfect observation has zero risk.
A constant one has risk min(x,r-x), the upper tent.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (K : Channel Bool Y ℝ)
    (L : Channel Bool Z ℝ)

def risk (r x : ℝ) : ℝ := ∑ y, min (K false y * x) (K true y * (r - x))

theorem risk_eq (r x : ℝ) : risk K r x = x - gain K x (r - x) := by
  let s (i : Bool) := if i then x else r - x
  have a : risk K r x = overlap s K := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [s,mul_comm]
  rw [a]
  change overlap s K = s true - gain K (s true) (s false)
  rw [gain_overlap,sub_sub_cancel]

theorem risk_gap (r x : ℝ) :
    risk K r x - risk L r x = gain L x (r - x) - gain K x (r - x) := by
  rw [risk_eq,risk_eq]
  ring

private theorem under (p q r : ℝ) {x t z : ℝ} (xt : x ≤ t) (tz : t ≤ z) :
    (z - t) * min (p * x) (q * (r - x)) + (t - x) * min (p * z) (q * (r - z)) ≤
      (z - x) * min (p * t) (q * (r - t)) := by
  rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr (xt.trans tz))]
  apply le_min
  · refine (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr tz))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr xt))).trans_eq ?_
    ring
  refine (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr tz))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr xt))).trans_eq ?_
  ring

theorem risk_profile (r : ℝ) : Tent.Profile r (risk K r) := by
  constructor
  · intro x s
    have j (i : Bool) (t : ℝ) : ∑ y, K i y * t = t := by
      rw [← Finset.sum_mul,(K i).sum_eq_one,one_mul]
    refine ⟨Finset.sum_nonneg fun y _ => le_min (mul_nonneg ((K false).nonneg y) s.1)
      (mul_nonneg ((K true).nonneg y) (sub_nonneg.mpr s.2)),le_min ?_ ?_⟩
    · exact (Finset.sum_le_sum fun _ _ => min_le_left _ _).trans_eq (j false _)
    exact (Finset.sum_le_sum fun _ _ => min_le_right _ _).trans_eq (j true _)
  intro x t z _ xt tz _
  simp only [risk,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => under _ _ _ xt tz

end Rati.Learning.Channel.TwoState
