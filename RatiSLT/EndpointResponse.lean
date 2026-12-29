/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RareBudget
import RatiSLT.BlockContrast

/-! # Separation from a population at one endpoint

Monotonicity gives a lower bound on the change of the response
in terms of the mean displacement. No estimate of the population
mean over the whole parameter space is required.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
variable {L : ℝ}

theorem endpoint_response (hd : 0 < d) (hu : d ≤ L) (x : Signal) :
    (cosh L ^ 2)⁻¹ * (1 - x.val) ≤ response d high - response d x := by
  have hp := hd.trans_le hu
  have hx : d * x.val ∈ Icc (-L) L := by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos hd]
    exact (mul_le_of_le_one_right hd.le (signal_bound x)).trans hu
  have hs : d * x.val ≤ d := mul_le_of_le_one_right hd.le x.property.2
  have ht : Differentiable ℝ tanh := fun z => (deriv_tanh z).differentiableAt
  have hb (z) (hz : z ∈ interior (Icc (-L) L)) :
      (cosh L ^ 2)⁻¹ ≤ deriv tanh z := by
    rw [(deriv_tanh z).deriv]
    exact inv_anti₀ (pow_pos (cosh_pos z) 2)
      (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_cosh.mpr (show |z| ≤ |L| by
        rw [abs_of_pos hp]
        exact abs_le.mpr (interior_subset hz))) 2)
  have h := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv ht.continuous.continuousOn
    ht.differentiableOn hb _ hx d ⟨by linarith, hu⟩ hs
  rw [response, response, show high.val = 1 from rfl, mul_one, ← sub_div, le_div_iff₀ hd]
  linarith only [h]

theorem endpoint_scaled (hd : 0 < d) (hu : d ≤ L) (μ : Population) :
    (cosh L ^ 2)⁻¹ * (1 - moment 1 μ) ≤
      scaledMoment d 1 (point high) - scaledMoment d 1 μ := by
  have hp := power_integrable 1 μ
  have hr := scaled_integrable d 1 μ
  have h₁ : Integrable (fun _ => (1 : ℝ)) (μ : Measure Signal) := integrable_const _
  have hh : Integrable (fun _ => response d high) (μ : Measure Signal) := integrable_const _
  have he := integral_mono ((h₁.sub hp).const_mul ((cosh L ^ 2)⁻¹)) (hh.sub hr) (fun x => by
    simpa only [Pi.sub_apply, power, pow_one] using endpoint_response hd hu x)
  erw [integral_const_mul, integral_sub h₁ hp, integral_sub hh hr] at he
  have hh' : scaledMoment d 1 (point high) = response d high ^ 1 :=
    integral_dirac (fun x : Signal => response d x ^ 1) high
  rw [hh']
  simpa only [scaledMoment, moment, populationMean, integral_const,
    probReal_univ, one_smul, pow_one] using he

theorem endpoint_record (hL : 0 ≤ L) (hi : info m d ≤ L ^ 2) (μ : Population) :
    ((cosh L ^ 2)⁻¹ * (1 - moment 1 μ)) ^ 2 * min 1 (info m d) ≤
      12 * recordContrast m d (point high) μ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [info, recordContrast_empty]
  rcases eq_or_ne d 0 with rfl | hd
  · simp [info, recordContrast_zero]
  have hd' := abs_pos.mpr hd
  have hh : |d| ≤ L := le_of_sq_le_sq (by
    rw [sq_abs]
    exact (le_mul_of_one_le_left (sq_nonneg d) (by exact_mod_cast hm :
      (1 : ℝ) ≤ (m : ℝ))).trans hi) hL
  have hu := endpoint_scaled hd' hh μ
  have hn := sub_nonneg.mpr (abs_le.mp (abs_moment_le_one 1 μ)).2
  have hv := block_contrast (k := 1) one_pos hm hd' (point high) μ
  have he : info m |d| = info m d := by rw [info, info, sq_abs]
  norm_num only [he, pow_one, Nat.cast_one, show (4 : ℝ) * (1 + 2 * 1) = 12 by norm_num]
    at hv
  have hp : 0 ≤ info m d := by unfold info; positivity
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2)
    (by positivity : 0 ≤ min 1 (info m d))).trans (hv.trans ?_)
  have he' : discrepancy m |d| (point high) μ ≤ recordContrast m |d| (point high) μ :=
    ProbDist.hellinger_le_triangular _ _
  rw [recordContrast_abs] at he'
  rw [mul_comm]
  gcongr

end Rati.SLT.DiscountProbe.FreshPanel
