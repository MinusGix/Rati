/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreMoments

/-! # The coefficient of mean direct reward cost and a finite-design error bound -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {g h : ℝ → ℝ} {x z : ℝ}
variable [DecidableEq ι]

def meanConstant := 64 * errorCoeff * Real.sqrt 2 + 2

theorem meanConstant_pos : 0 < meanConstant := by
  have := errorCoeff_pos
  unfold meanConstant
  positivity

theorem mean_absolute (hd : ∀ i, |d i| ≤ 1) :
    time d * (probeChannel d 0).expect (fun a =>
      |time d * directCost (likelihood d a) - (1 + tilt d a ^ 2)|) ≤
        64 * errorCoeff * Real.sqrt 2 := by
  rw [← ProbDist.expect_const_mul]
  exact ((probeChannel d 0).expect_mono (square_error hd)).trans (mean_polynomial d)

theorem direct_mean_error (hd : ∀ i, |d i| ≤ 1) :
    |time d * (probeChannel d 0).expect (fun a => directCost (likelihood d a)) - 2| ≤
      meanConstant / time d := by
  let p := probeChannel d 0
  let f := fun a => time d * directCost (likelihood d a) - (1 + tilt d a ^ 2)
  have ha : |p.expect f| ≤ p.expect (fun a => |f a|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg (p.nonneg a)]
  have hp := time_pos d
  have hb := (mul_le_mul_of_nonneg_left ha hp.le).trans (mean_absolute hd)
  unfold p f at hb
  rw [ProbDist.expect_sub, ProbDist.expect_const_mul, ProbDist.expect_add,
    ProbDist.expect_const, tilt_moment] at hb
  have ht : time d * (strength d / time d) = strength d := mul_div_cancel₀ _ hp.ne'
  rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp, abs_le]
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, abs_le] at hb
  unfold meanConstant
  have he : time d = 2 + strength d := rfl
  constructor <;> linarith only [hb.1, hb.2, ht, he]

theorem direct_mean_upper (hd : ∀ i, |d i| ≤ 1) :
    time d * (probeChannel d 0).expect (fun a => directCost (likelihood d a)) ≤
      2 + meanConstant := by
  have hu : 1 ≤ time d := by unfold time; linarith only [strength_nonneg d]
  exact sub_le_iff_le_add'.mp ((abs_le.mp (direct_mean_error hd)).2.trans
    (div_le_self meanConstant_pos.le hu))

omit [DecidableEq ι] in
theorem log_pos (d : ι → ℝ) : 0 < Real.log (time d) :=
  Real.log_pos (by unfold time; linarith only [strength_nonneg d])

theorem direct_mean_limit {D : Design} (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => time (D n) *
      (probeChannel (D n) 0).expect (fun a => directCost (likelihood (D n) a)))
      atTop (𝓝 2) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => direct_mean_error (hd n))
    ((tendsto_const_nhds (x := meanConstant)).div_atTop (tendsto_atTop_add_const_left _ 2 ht))

end Rati.SLT.DiscountProbe.Local
