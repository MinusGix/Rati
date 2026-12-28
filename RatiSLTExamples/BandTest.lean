/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.BandDecision

/-!
# Regret of the comparison with the endpoint mean

The bound consists of an inverse-information term and a price-dependent
ambiguity. It applies both to signed and to absolute counts, including
every price down to zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryDecision BinaryRegression Set

variable {n : ℕ} {a b t x α : ℝ} {w : ℝ × ℝ}

theorem drop_bound (a b : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    t - floorPrice a b t n ≤ ambiguity a b t n := by
  have he : 1 - Real.exp (-uncertainty a b n) ≤ min 1 (uncertainty a b n) :=
    le_min (sub_le_self _ (Real.exp_pos _).le)
      (by linarith only [Real.add_one_le_exp (-uncertainty a b n)])
  simpa only [floorPrice, ambiguity, mul_sub, mul_one] using mul_le_mul_of_nonneg_left he ht

namespace Valid

variable (h : Valid b n)
include h

theorem ep : 0 < endpointStrength b n :=
  lt_of_lt_of_le (mul_pos (by positivity) h.ip) h.info_lower

theorem noise_sq : noise b n ^ 2 = 1 / info b n := by
  rw [noise, div_pow, one_pow, Real.sq_sqrt h.ip.le]

private theorem mean_comparison (ha : 0 ≤ a) (hx : |x| ≤ 1) (hα : α ∈ Icc a b)
    (ht : t ∈ Icc 0 1) {z u : ℝ} (hu : |z - meanAt b n x α| ≤ u) :
    regret (x - t) (choose (z - meanAt b n t b)) ≤
      u / (2 * curvature * endpointStrength b n) + ambiguity a b t n := by
  have hc := curvature_pos
  have hp := h.ep
  have hf : 0 ≤ u := (abs_nonneg _).trans hu
  have hr : 0 ≤ u / (2 * curvature * endpointStrength b n) := by positivity
  have hs := h.ambiguity_nonneg (hα.1.trans hα.2) ht.1
  refine regret_bound (add_nonneg hr hs) ?_ ?_
  · intro h₁ h₂
    refine le_add_of_le_of_nonneg ((le_div_iff₀' (by positivity)).mpr ?_) hs
    linarith only [h.above hx ⟨ha.trans hα.1, hα.2⟩ ht (sub_nonneg.mp h₁),
      (abs_le.mp hu).1, h₂]
  · intro _ h₂
    rcases le_total x (floorPrice a b t n) with he | he
    · have hl : floorPrice a b t n - x ≤ u / (2 * curvature * endpointStrength b n) := by
        rw [le_div_iff₀' (by positivity)]
        linarith only [h.below hx ha hα ht he, (abs_le.mp hu).2, h₂]
      linarith only [hl, drop_bound a b n ht.1]
    · linarith only [he, drop_bound a b n ht.1, hr]

theorem comparison_bound (ha : 0 ≤ a) (hw : w ∈ band a b) (ht : t ∈ Icc 0 1)
    (q : Target) (y : Fin n → Bool) :
    regret (q.value w.1 - t) (comparison q b t n y) ≤
      |projection (predictor n w) (cumulative (decay b) n) y| /
        (2 * curvature * endpointStrength b n) + ambiguity a b t n := by
  have hx : |q.value w.1| ≤ 1 := (q.abs_value _).trans_le (abs_le.mpr hw.1)
  exact h.mean_comparison ha hx hw.2 ht (q.residual w b y)

private theorem noise_term :
    2 * (endpointStrength b n / (2 * curvature * endpointStrength b n) ^ 2) ≤
      Real.exp 12 / curvature ^ 2 * noise b n ^ 2 := by
  rw [h.noise_sq]
  have hc := curvature_pos
  have hp := h.ep
  have hi := h.ip
  have hl := h.info_lower
  rw [Real.exp_neg] at hl
  field_simp at hl ⊢
  linarith

theorem comparison_square (ha : 0 ≤ a) (hw : w ∈ band a b) (ht : t ∈ Icc 0 1) (q : Target) :
    (law (predictor n w)).expect
      (fun y => regret (q.value w.1 - t) (comparison q b t n y) ^ 2) ≤
      Real.exp 12 / curvature ^ 2 * noise b n ^ 2 + 2 * ambiguity a b t n ^ 2 := by
  let V := predictor n w
  let d := cumulative (decay b) n
  let c := 2 * curvature * endpointStrength b n
  have he := (law V).expect_mono (fun y => show
      regret (q.value w.1 - t) (comparison q b t n y) ^ 2 ≤
        2 * (projection V d y ^ 2 / c ^ 2) + 2 * ambiguity a b t n ^ 2 from by
    refine (pow_le_pow_left₀ (regret_nonneg _ (choose_mem _))
      (h.comparison_bound ha hw ht q y) 2).trans ?_
    have hu : (|projection V d y| / c) ^ 2 = projection V d y ^ 2 / c ^ 2 := by
      rw [div_pow, sq_abs]
    rw [← hu]
    linarith only [sq_nonneg (|projection V d y| / c - ambiguity a b t n)])
  simp_rw [div_eq_mul_inv] at he
  rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul,
    ProbDist.expect_mul_const] at he
  refine he.trans (add_le_add_left ?_ _)
  rw [← div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (projection_moment_le V d)
    (sq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)).trans h.noise_term

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
