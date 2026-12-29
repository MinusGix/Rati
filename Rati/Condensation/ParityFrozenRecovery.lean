/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenSimulation
import Rati.Learning.MixtureExtrapolation

/-!
# Exponentially accurate reverse simulation

An ordered record cannot exactly simulate the shared gate. The
second mark still gives an unbiased score for the hit probability.
After averaging, only the clipping bias affects a simulated coin.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader Channel.BinaryMixture

def inverseScore (y : Bool × Bool) : ℝ :=
  (star.r / 2 - if y.2 then 1 else 0) / keep

theorem keep_pos : 0 < keep := by linarith only [keep_box.1]

theorem score_box (y : Bool × Bool) : inverseScore y ∈ Icc (-50 : ℝ) 4 := by
  unfold inverseScore
  split <;> constructor <;>
    first | rw [div_le_iff₀ keep_pos] | rw [le_div_iff₀ keep_pos]
  all_goals linarith only [keep_box.1, keep_box.2, r_box.1, r_box.2]

namespace Device

variable (D : Device) (w : Noise)

theorem second_eq : D.flagLaw w (false, true) =
    star.r / 2 - keep * ((1 - w.p) / 2) := by
  rw [D.flag_last, keep]
  ring

theorem second_small : D.flagLaw w (false, true) ≤ 0.069 := by
  rw [D.second_eq]
  have hh := mul_le_mul_of_nonneg_left (show 1/4 ≤ (1 - w.p) / 2 by
    linarith only [w.small]) keep_pos.le
  linarith only [hh, keep_box.1, r_box.2]

theorem inverse_average : (D.flagLaw w).expect inverseScore = D.gateLaw w true := by
  have hk := keep_pos
  rw [ProbDist.expect, Fintype.sum_prod_type]
  have eq := (D.flagLaw w).sum_eq_one
  rw [Fintype.sum_prod_type] at eq
  simp only [Fintype.sum_bool, D.no_double] at eq
  rw [D.gate_yes]
  simp [D.no_double, inverseScore]
  field_simp
  linarith only [D.second_eq w, congrArg (fun a => a * star.r) eq]

theorem inverse_second :
    (D.flagLaw w).expect (fun y => inverseScore y ^ 2) ≤ 186 := by
  have he : (D.flagLaw w).expect (fun y => inverseScore y ^ 2) =
      ((star.r / 2)^2 + (1 - star.r) * D.flagLaw w (false, true)) / keep^2 := by
    rw [ProbDist.expect, Fintype.sum_prod_type]
    have eq := (D.flagLaw w).sum_eq_one
    rw [Fintype.sum_prod_type] at eq
    simp only [Fintype.sum_bool, D.no_double] at eq
    simp [D.no_double, inverseScore]
    have hk := keep_pos
    field_simp
    linarith only [congrArg (fun a => a * star.r ^ 2) eq]
  rw [he, div_le_iff₀ (pow_pos keep_pos 2)]
  have hr := pow_le_pow_left₀ (show 0 ≤ star.r by linarith only [r_box.1]) r_box.2 2
  have hf := mul_le_mul (sub_le_sub_left r_box.1 1) (D.second_small w)
    ((D.flagLaw w).nonneg _) (by norm_num)
  linarith only [hr, hf, pow_le_pow_left₀ (by norm_num) keep_box.1 2]

theorem tilt (f : Bool × Bool → ℝ)
    (hs : ∀ y, |f y| ≤ 51) (hm : (D.flagLaw w).expect f ≤ -(1 / 4))
    (hv : (D.flagLaw w).expect (fun y => f y ^ 2) ≤ 187.5) :
    (D.flagLaw w).expect (fun y => exp (1/1500 * f y)) ≤ exp (-(1/12000)) := by
  have ha (y) : |1/1500 * f y| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/1500)]
    linarith only [hs y]
  refine ((D.flagLaw w).moment f (by norm_num) ha hm hv).trans ?_
  rw [exp_le_exp]
  norm_num

theorem lower_tail :
    (D.flagLaw w).expect (fun y => exp (1/1500 * (-inverseScore y))) ≤ exp (-(1/12000)) := by
  apply D.tilt w (fun y => -inverseScore y)
  · intro y
    rw [abs_neg, abs_le]
    constructor <;> linarith only [(score_box y).1, (score_box y).2]
  · simp_rw [← neg_one_mul (inverseScore _)]
    rw [ProbDist.expect_const_mul, D.inverse_average, D.gate_yes]
    linarith only [w.small]
  · simp only [neg_sq]
    linarith only [D.inverse_second w]

theorem upper_tail :
    (D.flagLaw w).expect (fun y => exp (1/1500 * (inverseScore y - 1))) ≤ exp (-(1/12000)) := by
  apply D.tilt w (fun y => inverseScore y - 1)
  · intro y
    rw [abs_le]
    constructor <;> linarith only [(score_box y).1, (score_box y).2]
  · rw [ProbDist.expect_sub, ProbDist.expect_const, D.inverse_average, D.gate_yes]
    linarith only [w.pos]
  · simp only [sub_sq, one_pow, mul_one, ProbDist.expect_add, ProbDist.expect_sub,
      ProbDist.expect_const, ProbDist.expect_const_mul, D.inverse_average, D.gate_yes]
    linarith only [D.inverse_second w, w.small]

/-- For any positive number of ordered records, the same algorithm
works over the entire open interval of noise levels. -/
theorem approximate_gate {m : ℕ} (hm : 0 < m) :
    (D.flags.iid m).Simulates D.gates (1500 / m * exp (-(m:ℝ) / 12000)) := by
  have he := ClippedCoin.simulation D.flags D.gates inverseScore hm (by norm_num)
    D.inverse_average D.lower_tail D.upper_tail
  rw [show 1500 / (m:ℝ) * exp (-(m:ℝ) / 12000) =
      exp (m * (-(1/12000))) / (m * (1/1500)) by
    rw [show -(m:ℝ) / 12000 = m * (-(1/12000)) by ring]
    field_simp]
  exact he

/-- Every simulator has a positive exponential lower bound. This
does not identify the best exponent. -/
theorem gate_lower {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (h : (D.flags.iid m).Simulates D.gates ε) :
    1 / (96 * (6 : ℝ) ^ m) ≤ ε := by
  rw [← D.simulate] at h
  have hr (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      3/8 + (-1/8) * x ∈ range (fun θ => D.gates θ true) := by
    let v : Noise := ⟨(1 + x) / 4, by linarith only [hx.1], by linarith only [hx.2]⟩
    refine ⟨v, ?_⟩
    change D.gateLaw v true = _
    rw [D.gate_yes]
    dsimp [v]
    ring
  have hx : (3:ℝ)/8 + (-1/8) * ((6 + (6:ℝ)⁻¹) / 2) = -(1/96) := by norm_num
  have hp (y) : 0 ≤ row post (3/8 + (-1/8) * ((6 + (6:ℝ)⁻¹) / 2)) y := by
    rw [hx]
    have hi := threshold.extend_post y
    unfold row at hi ⊢
    linarith only [hi, (post false).nonneg y]
  have hu := reversal hm (by norm_num : (1:ℝ) ≤ 6) hr hp h
  rw [hx, neg_neg] at hu
  rwa [← div_div, div_le_iff₀ (by positivity : 0 < (6:ℝ) ^ m)]

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
