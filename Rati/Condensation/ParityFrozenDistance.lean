/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenNumbers
import Rati.Learning.TriangularLaw

/-!
# Information for detecting a change in noise

Compare any two possible noise levels. Only the second announcement
and silence have changing probabilities. Their mass difference is
the gate's change multiplied by the product of the mark rates.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

open Rati.Math.Triangular

def center (m n : Noise) := (m.p + n.p) / 2
def radius (m n : Noise) := (m.p - n.p) / 2

theorem center_mem (m n : Noise) : center m n ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold center
  constructor <;> linarith only [m.pos, n.pos, m.small, n.small]

theorem center_pos (m n : Noise) : 0 < 1 - center m n ^ 2 := by
  have h := center_mem m n
  nlinarith only [h.1, h.2]

theorem scale_pos (m n : Noise) : 0 < scale (center m n) :=
  lt_trans (mul_pos (by norm_num)
    (show 0 < slope by linarith only [slope_box.1])) (scale_box (center_mem m n)).1

namespace Device

variable (D : Device) (m n : Noise)

theorem gate_distance :
    (D.gateLaw m).triangular (D.gateLaw n) =
      2 * radius m n ^ 2 / (1 - center m n ^ 2) := by
  have h := center_pos m n
  have hu : 0 < 1 - center m n := by linarith only [(center_mem m n).2]
  have hv : 0 < 1 + center m n := by linarith only [(center_mem m n).1]
  rw [ProbDist.triangular, Fintype.sum_bool, D.gate_yes, D.gate_yes, D.gate_no, D.gate_no,
    term, term, show (1-m.p)/2 - (1-n.p)/2 = -radius m n by unfold radius; ring,
    show (1+m.p)/2 - (1+n.p)/2 = radius m n by unfold radius; ring,
    show (1-m.p)/2 + (1-n.p)/2 = 1 - center m n by unfold center; ring,
    show (1+m.p)/2 + (1+n.p)/2 = 1 + center m n by unfold center; ring]
  field_simp
  ring

theorem flag_distance :
    (D.flagLaw m).triangular (D.flagLaw n) =
      2 * radius m n ^ 2 * slope / scale (center m n) := by
  let f (x : Noise) := (1 - (1 - x.p) * star.q) * star.r / 2
  have hd : f m - f n = keep * radius m n := by unfold f keep radius; ring
  have hs : f m + f n = secondMass (center m n) := by unfold f secondMass keep center; ring
  have hu : 0 < secondMass (center m n) := by
    linarith only [(mass_box (center_mem m n)).1]
  have hv : 0 < 2 - star.q - secondMass (center m n) := by
    linarith only [q_box.2, (mass_box (center_mem m n)).2]
  rw [ProbDist.triangular, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, D.flag_first, D.flag_last, D.quiet, D.no_double,
    term_self, zero_add]
  change term (f m) (f n) + term (1 - star.q / 2 - f m) (1 - star.q / 2 - f n) = _
  rw [term, term, hd, hs,
    show 1 - star.q / 2 - f m - (1 - star.q / 2 - f n) = -(keep * radius m n)
      by linarith only [hd],
    show 1 - star.q / 2 - f m + (1 - star.q / 2 - f n) =
      2 - star.q - secondMass (center m n) by linarith only [hs], slope, scale]
  field_simp
  ring

/-- These are distances between individual record laws. For
expected counts the distances scale by the number of people. -/
theorem distance_bounds :
    688 * (D.flagLaw m).triangular (D.flagLaw n) ≤
      (D.gateLaw m).triangular (D.gateLaw n) ∧
    (D.gateLaw m).triangular (D.gateLaw n) ≤
      979 * (D.flagLaw m).triangular (D.flagLaw n) := by
  have ht := center_mem m n
  have h : 3 / 4 ≤ 1 - center m n ^ 2 := by nlinarith only [ht.1, ht.2]
  have hp : 0 ≤ slope := by linarith only [slope_box.1]
  obtain ⟨hl, hu⟩ := scale_box ht
  have h₁ : 688 * slope * (1 - center m n ^ 2) ≤ scale (center m n) :=
    (mul_le_of_le_one_right (by positivity) (by linarith only [sq_nonneg (center m n)])).trans hl.le
  have h₂ : scale (center m n) ≤ 979 * slope * (1 - center m n ^ 2) := by
    linarith only [hu, mul_le_mul_of_nonneg_left h hp]
  rw [D.flag_distance, D.gate_distance, ← mul_div_assoc, ← mul_div_assoc 979,
    div_le_div_iff₀ (scale_pos m n) (center_pos m n),
    div_le_div_iff₀ (center_pos m n) (scale_pos m n)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (radius m n))]
  linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (radius m n))]

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
