/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DirectLimit
import RatiSLT.ProductFloor

/-! # A second-order bound on the latent squared reward

The pointwise estimate only needs the two product identities, the
all-record floor and the conditional direct cost. Averaging then
uses the moment estimate for that direct cost.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {g h : ℝ → ℝ} {x z : ℝ}

def latentConstant := 1 + 4 * Real.exp (1/2)

theorem latentConstant_one : 1 ≤ latentConstant :=
  le_add_of_nonneg_right (by positivity)

theorem latent_scaled_le (d : ι → ℝ) (a : ι → Bool) :
    Real.log (time d) * latentCost (likelihood d a) ≤
      1 + time d * directCost (likelihood d a) := by
  have hc := continuous_likelihood d a
  have hp := likelihood_pos d a
  have ht : 1 ≤ time d := by unfold time; linarith only [strength_nonneg d]
  have he := mul_le_mul_of_nonneg_right (factor_lower hc hp ht) (latentCost_pos hc hp).le
  rw [factor_identity hc hp] at he
  have hD := directCost_nonneg (fun x => (hp x).le)
  have hu := mul_le_of_le_one_right (mul_nonneg (time_pos d).le hD) (latentCost_lt_one hc hp).le
  linarith only [he, hu, hD]

theorem latent_error (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) :
    let F := likelihood d a
    Real.log (time d) * |Real.log (time d) * latentCost F - 1| ≤
      (latentConstant + time d * directCost F) ^ 2 := by
  intro F
  have hc : Continuous F := continuous_likelihood d a
  have hp : ∀ x, 0 < F x := likelihood_pos d a
  have hL := latentCost_pos hc hp
  have hD := directCost_nonneg (fun x => (hp x).le)
  have ht : 1 ≤ time d := by unfold time; linarith only [strength_nonneg d]
  have he := mul_le_mul_of_nonneg_right (factor_lower hc hp ht) hL.le
  rw [factor_identity hc hp] at he
  have hv : 1 ≤ (latentConstant + Real.log (time d)) * latentCost F := by
    rw [latentConstant, add_right_comm, time]
    exact probe_floor hd a
  have hu : |Real.log (time d) * latentCost F - 1| ≤
      (latentConstant + time d * directCost F) * latentCost F := by
    rw [abs_le]
    constructor <;> linarith only [he, hv, hD, mul_nonneg (mul_nonneg (time_pos d).le hD) hL.le,
      mul_nonneg (zero_le_one.trans latentConstant_one) hL.le]
  have hb : Real.log (time d) * latentCost F ≤ latentConstant + time d * directCost F :=
    (latent_scaled_le d a).trans (add_le_add latentConstant_one le_rfl)
  refine (mul_le_mul_of_nonneg_left hu (log_pos d).le).trans ?_
  rw [mul_left_comm, sq]
  exact mul_le_mul_of_nonneg_left hb
    (add_nonneg (zero_le_one.trans latentConstant_one) (mul_nonneg (time_pos d).le hD))

theorem latent_polynomial (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) :
    Real.log (time d) * |Real.log (time d) * latentCost (likelihood d a) - 1| ≤
      (latentConstant + momentBound 1 1) ^ 2 * (1 + tilt d a ^ 2) ^ 2 := by
  have hc := zero_le_one.trans latentConstant_one
  have hD := directCost_nonneg (fun x => (likelihood_pos d a x).le)
  refine (latent_error hd a).trans ?_
  rw [← mul_pow, add_mul]
  exact pow_le_pow_left₀ (add_nonneg hc (mul_nonneg (time_pos d).le hD))
    (add_le_add (le_mul_of_one_le_right hc (le_add_of_nonneg_right (sq_nonneg _)))
      ((scaled_square_le hd a).trans (momentBound_le _ _))) 2

theorem latent_error_powers (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) →
      (probeChannel d 0).expect (fun a => (Real.log (time d) *
        |Real.log (time d) * latentCost (likelihood d a) - 1|) ^ m) ≤ C := by
  obtain ⟨C, hc, he⟩ := score_powers (2 * m)
  have hp := momentBound_pos 1 1
  have hu := zero_le_one.trans latentConstant_one
  refine ⟨((latentConstant + momentBound 1 1) ^ 2) ^ m * C, by positivity,
    fun {_} _ _ d hd => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he d)
    (show 0 ≤ ((latentConstant + momentBound 1 1) ^ 2) ^ m by positivity))
  rw [← ProbDist.expect_const_mul]
  refine (probeChannel d 0).expect_mono fun a => ?_
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (log_pos d).le (abs_nonneg _)) (latent_polynomial hd a) m

theorem latent_mean_error :
    ∃ C > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) →
      |Real.log (time d) * (probeChannel d 0).expect (fun a => latentCost (likelihood d a)) - 1|
        ≤ C / Real.log (time d) := by
  obtain ⟨C, hc, he⟩ := latent_error_powers 1
  refine ⟨C, hc, fun {_} _ _ d hd => ?_⟩
  have hh := he d hd
  simp only [pow_one, ProbDist.expect_const_mul] at hh
  rw [le_div_iff₀ (log_pos d), mul_comm, ← ProbDist.expect_const_mul,
    ← (probeChannel d 0).expect_const 1, ← ProbDist.expect_sub]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (log_pos d).le) hh
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg ((probeChannel d 0).nonneg a)]

theorem latent_mean_limit {D : Design} (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => Real.log (time (D n)) *
      (probeChannel (D n) 0).expect (fun a => latentCost (likelihood (D n) a)))
      atTop (𝓝 1) := by
  obtain ⟨C, _, he⟩ := latent_mean_error
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => he _ (hd n))
    ((tendsto_const_nhds (x := C)).div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 ht)))

end Rati.SLT.DiscountProbe.Local
