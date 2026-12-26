/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryCurvature
import Rati.Condensation.ParityFlagCost
import Rati.Condensation.ParityDiagonalBias
import Rati.Condensation.ParityEqualMarks

/-!
# Price each candidate at its own tangent

The weighted sum of the joint and singleton costs is concave. Choose
the weight to make its derivative vanish at the candidate width.
The candidate then dominates the same sum at the pinned width, with
strict inequality unless the widths coincide. No enclosure of the root
is needed for this step.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Rati.Learning

namespace Tangent
open Priority

variable {n : Noise} {x y z a b : ℝ}

open Diagonal

private theorem entropy_strict (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (ne : x ≠ y) :
    binEntropy y < binEntropy x + (y - x) * binSlope x := by
  have a := sub_pos.mpr hx.2
  have b := sub_pos.mpr hy.2
  have e := sub_lt_mul_log_div hy.1.le hx.1.le (fun _ => hx.1.ne') ne.symm
  have f := sub_le_mul_log_div b.le a.le (fun _ => a.ne')
  rw [log_div hy.1.ne' hx.1.ne'] at e
  rw [log_div b.ne' a.ne'] at f
  simp only [binSlope,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
  linarith only [e,f]

private theorem side_strict (n : Noise)
    (hx : x ∈ Ioc (0 : ℝ) (1 / 8)) (hy : y ∈ Ioc (0 : ℝ) (1 / 8)) (ne : x ≠ y) :
    side n.p (2 * y) < side n.p (2 * x) + (y - x) * sideSlope n x := by
  have l {t c : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 8)) (p : 0 < c) (m : c ≤ 2) :
      c * t ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos p ht.1,by linarith only [mul_le_mul_of_nonneg_right m ht.1.le,ht.2]⟩
  have u {c : ℝ} (p : 0 < c) (m : c ≤ 2) :=
    entropy_strict (l hx p m) (l hy p m) (fun e => ne (mul_left_cancel₀ p.ne' e))
  rw [sideSlope,markSlope,side_eq,side_eq]
  linarith only [u (sub_pos.mpr (corr_lt n)) (by linarith [corr_pos n]),
    u (add_pos zero_lt_one (corr_pos n)) (by linarith [corr_lt n])]

theorem center (n : Noise) : bias n / 2 ∈ Ioc (0 : ℝ) (1 / 8) :=
  ⟨half_pos (bias_mem n).1,by
    have h : bias n ≤ 1 / 4 := first_cap n (mem n)
    linarith only [h]⟩

/-- With the whole price on the second reader, a candidate at or
below the pinned budget must have the pinned width. -/
theorem pin (high : crossing.p ≤ n.p) (hx : x ∈ Ioc (0 : ℝ) (1 / 8))
    (pos : 0 < a) (balance : a * sideSlope n x = 2 * marginalGain n x x)
    (le : joint n.p (2 * x) (2 * x) + a * side n.p (2 * x) ≤ (1 + a) * value n) :
    2 * x = bias n := by
  by_contra ne
  have s := side_strict n hx (center n) (by intro e; apply ne; linarith only [e])
  have j := joint_upper n hx (center n)
  rw [mul_div_cancel₀ _ two_ne_zero,side_bias] at s
  rw [mul_div_cancel₀ _ two_ne_zero,joint_bias n high,← balance] at j
  linarith only [le,j,mul_lt_mul_of_pos_left s pos]

/-- If both values of the bit are marked on the same mask face,
the contribution from unmarked reports alone is this large. -/
def flat (x : ℝ) := (1 - x) * binEntropy x

def flatSlope (x : ℝ) := (1 - x) * binSlope x - binEntropy x

private theorem flat_upper (hx : x ∈ Ioc (0 : ℝ) (1 / 8)) (hy : y ∈ Ioc (0 : ℝ) (1 / 8)) :
    flat y ≤ flat x + (y - x) * flatSlope x := by
  rcases eq_or_ne x y with rfl|ne
  · simp
  have s := entropy_strict ⟨hx.1,by linarith [hx.2]⟩ ⟨hy.1,by linarith [hy.2]⟩ ne
  have k : 0 ≤ binSlope x := sub_nonneg.mpr (log_le_log hx.1 (by linarith [hx.2]))
  unfold flat flatSlope
  linarith only [mul_le_mul_of_nonneg_left s.le (show 0 ≤ 1 - y by linarith [hy.2]),
    mul_nonneg (sq_nonneg (y - x)) k]

theorem flat_center (high : crossing.p ≤ n.p) : value n < flat (bias n / 2) := by
  have q := Ioo_subset_Icc_self (bias_mem n)
  have s := side_gain n q
  have j := joint_gain n q q
  rw [side_bias] at s
  rw [joint_bias n high] at j
  have p := (center n).1
  have h : value n < (1 - bias n / 2) * Weak.information n := by
    linarith only [j,mul_pos (mul_pos (info_pos n) (bias_mem n).1)
      (sub_pos.mpr (bias_mem n).2)]
  unfold flat
  linarith only [mul_lt_mul_of_pos_left h p,
    mul_le_mul_of_nonneg_left s (show 0 ≤ 1 - bias n / 2 by linarith [(center n).2])]

/-- Splitting the price equally rules out the two - line pattern. -/
theorem no_flat (high : crossing.p ≤ n.p) (hx : x ∈ Ioc (0 : ℝ) (1 / 8))
    (pos : 0 < a) (balance : a * flatSlope x = marginalGain n x x) :
    (1 + 2 * a) * value n < joint n.p (2 * x) (2 * x) + 2 * a * flat x := by
  have s := (flat_center high).trans_le (flat_upper hx (center n))
  have j := joint_upper n hx (center n)
  rw [mul_div_cancel₀ _ two_ne_zero,joint_bias n high,← balance] at j
  linarith only [j,mul_lt_mul_of_pos_left s pos]

end Tangent

end Rati.Condensation.NoisyParity.Masks.Binary
