/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointSign
import RatiSLT.WeightedPrediction

/-! # A common test for all populations at the upper endpoint

Conditional on the individual's signal, multiply the weights
of that person's signs. Only then average over the population.
The uniform per-record bound lets the resulting estimate
retain a term linear in the population's mean displacement.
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
variable {L s₀ : ℝ}
variable {t : ℝ}

def recordWeight (m : ℕ) (t d : ℝ) (y : Row m) :=
  ∏ j, signWeight t d (y j)

theorem recordWeight_expect (m : ℕ) (t d : ℝ) (x : Signal) :
    ((records m d).law x).expect (recordWeight m t d) =
      ((choice (d * x.val)).expect (signWeight t d)) ^ m := by
  change ((choice (d * x.val)).iid m).expect _ = _
  unfold recordWeight
  rw [ProbDist.iid_factor _ _ (fun _ => signWeight t d)]
  simp

theorem endpoint_drift (hd : |d| ≤ L) (x : Signal) :
    (cosh L ^ 2)⁻¹ * d ^ 2 * (1 - x.val) ≤ d * (tanh d - tanh (d * x.val)) := by
  rcases eq_or_ne d 0 with rfl | hn
  · simp
  have hp := abs_pos.mpr hn
  have hh := endpoint_response hp hd x
  rw [response, response, show high.val = 1 from rfl, mul_one, ← sub_div, le_div_iff₀ hp] at hh
  have ht := mul_le_mul_of_nonneg_left hh hp.le
  rcases le_total 0 d with he | he
  · rw [abs_of_nonneg he] at ht
    linarith only [ht]
  rw [abs_of_nonpos he, neg_mul d x.val, tanh_neg, tanh_neg] at ht
  linarith only [ht]

theorem signWeight_suppress (ht : 0 ≤ t) (hd : |d| ≤ L) (x : Signal) :
    (choice (d * x.val)).expect (signWeight t d) ≤
      exp (-(t * (cosh L ^ 2)⁻¹ * d ^ 2 * (1 - x.val))) := by
  rw [signWeight_expect]
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left (endpoint_drift hd x) ht]

private theorem exp_neg_linear (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) :
    exp (-z) ≤ 1 - z / 2 := by
  rw [exp_neg]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp z)
    (by linarith only [hu] : 0 ≤ 1 - z / 2)
  rw [inv_le_iff_one_le_mul₀ (exp_pos z)]
  nlinarith only [hh, mul_nonneg hz (sub_nonneg.mpr hu)]

theorem recordWeight_suppress (ht : 0 ≤ t) (hd : |d| ≤ L) (hu : t * |d| ≤ 1 / 4)
    (hi : t * info m d ≤ 1 / 2) (x : Signal) :
    ((records m d).law x).expect (recordWeight m t d) ≤
      1 - t * (cosh L ^ 2)⁻¹ * info m d / 2 * (1 - x.val) := by
  have hf : 0 ≤ (choice (d * x.val)).expect (signWeight t d) :=
    Finset.sum_nonneg fun y _ => mul_nonneg ((choice _).nonneg y) (signWeight_pos ht hu y).le
  have hh := pow_le_pow_left₀ hf (signWeight_suppress ht hd x) m
  rw [← exp_nat_mul, show (m : ℝ) * -(t * (cosh L ^ 2)⁻¹ * d ^ 2 * (1 - x.val)) =
    -(t * (cosh L ^ 2)⁻¹ * info m d * (1 - x.val)) by unfold info; ring] at hh
  rw [recordWeight_expect, div_mul_eq_mul_div]
  refine hh.trans (exp_neg_linear _ ?_ ?_)
  · have := sub_nonneg.mpr x.property.2
    unfold info
    positivity
  have hc : (cosh L ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_cosh _))
  have hg : 0 ≤ info m d := by unfold info; positivity
  have hx : 1 - x.val ≤ 2 := by linarith only [x.property.1]
  calc
    _ ≤ t * 1 * info m d * 2 := by have := sub_nonneg.mpr x.property.2; gcongr
    _ ≤ _ := by linarith only [hi]

theorem population_suppress (ht : 0 ≤ t) (hd : |d| ≤ L) (hu : t * |d| ≤ 1 / 4)
    (hi : t * info m d ≤ 1 / 2) (μ : Population) :
    ((records m d).population μ).expect (recordWeight m t d) ≤
      exp (-(t * (cosh L ^ 2)⁻¹ * info m d / 2 * meanGap μ)) := by
  let s := t * (cosh L ^ 2)⁻¹ * info m d / 2
  have hx : Integrable (fun x : Signal => x.val) (μ : Measure Signal) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' := ((integrable_const (1 : ℝ)).sub hx).const_mul s
  have he := integral_mono
    ((records m d).integrable_law_expect (μ : Measure Signal) (recordWeight m t d))
    ((integrable_const (1 : ℝ)).sub hi') (recordWeight_suppress ht hd hu hi)
  rw [population, average_expect]
  refine he.trans (le_trans ?_ (add_one_le_exp _))
  erw [integral_sub (integrable_const _) hi']
  simp only [Pi.sub_apply, integral_const,
    probReal_univ, one_smul, integral_const_mul, ← meanGap_integral, s]
  linarith

end Rati.SLT.DiscountProbe.FreshPanel
