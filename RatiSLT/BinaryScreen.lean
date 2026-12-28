/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryReports
import RatiSLT.ContrastTest

/-!
# Bounding the overlap with a finite collection of tests

At the initial horizon k suppose some direction detects each
parameter w at level H(w). Then the ordinary and reflected sides
of the affinity have deterministic majorants. This works for a
nonzero true signal, with no independence between test directions.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning BinaryRegression Contrast DiscountProbe MeasureTheory Set

variable {W J : Type*} [MeasurableSpace W] {μ : Measure W} {u : ℕ → ℝ}
  {v : W → ℕ → ℝ} {k m : ℕ} {H g : W → ℝ}

theorem test_integral (hv : Measurable v) (hg : Integrable g μ)
    (f : Row k → ℝ) {K : W → ℝ} (hi : Integrable K μ)
    (h : ∀ᵐ w ∂μ, g w * (model v k w).expect f ≤ K w) :
    ∑ a, weight μ v g k a * f a ≤ ∫ w, K w ∂μ := by
  simp only [weight, ← integral_mul_const]
  have ht (a : Row k) := (weighted_integrable hv hg k a).mul_const (f a)
  rw [← integral_finsetSum _ (fun a _ => ht a)]
  refine integral_mono_ae (integrable_finsetSum _ (fun a _ => ht a)) hi ?_
  filter_upwards [h] with w hw
  simpa only [ProbDist.expect, Finset.mul_sum, ← mul_assoc] using hw

variable [Fintype J] {d : J → Fin k → ℝ} {t : ℝ}

def Detected (μ : Measure W) (u : ℕ → ℝ) (v : W → ℕ → ℝ)
    (d : J → Fin k → ℝ) (t : ℝ) (H : W → ℝ) : Prop :=
  ∀ᵐ w ∂μ, Detects (fun i : Fin k => u i) (fun i => v w i) d t (H w)

variable (hv : Measurable v) (ht : 0 < t) (hd : ∀ j, strength (d j) ≤ t)
  (he : Detected μ u v d t H)

include hv ht hd he

theorem numerator_bound (hg : Integrable (fun w => g w ^ 2) μ)
    {K : W → ℝ} (hi : Integrable K μ) (h : ∀ᵐ w ∂μ, g w ^ 2 * Real.exp (-H w) ≤ K w) :
    ∑ a, weight μ v (fun w => g w ^ 2) k a * test (fun i : Fin k => u i) d t a ≤
      (∫ w, K w ∂μ) * Real.sqrt 2 := by
  rw [← integral_mul_const]
  refine test_integral hv hg _ (hi.mul_const _) ?_
  filter_upwards [he, h] with w hw hh
  refine (mul_le_mul_of_nonneg_left (hw.accept ht hd) (sq_nonneg (g w))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

variable [IsFiniteMeasure μ]

theorem reflection_bound (hkm : k ≤ m) {K : W → ℝ} (hi : Integrable K μ)
    (h : ∀ᵐ w ∂μ, Real.exp (-H w) ≤ K w) :
    ∑ a, reflected μ u v m k a / test (fun i : Fin k => u i) d t a ≤
      (∫ w, K w ∂μ) * (Fintype.card J * Real.sqrt 2) := by
  simp only [test, div_inv_eq_mul]
  rw [← integral_mul_const]
  refine test_integral (mirror_measurable _ hv) (taper_integrable u hv m) _
    (hi.mul_const _) ?_
  filter_upwards [he, h] with w hw hh
  have hu := (hw.le ht hd).trans (distance_mono u v hkm w)
  have hm := inflation_bound ht hd (fun i : Fin k => u i) (fun i => mirror u v w i)
  change _ ≤ Fintype.card J * (Real.exp (distanceSq u (mirror u v) k w / 4) * Real.sqrt 2) at hm
  rw [distance_mirror] at hm
  have hx : taper u v m w * Real.exp (distanceSq u v k w / 4) ≤ K w := by
    refine le_trans ?_ hh
    rw [taper, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hu, distance_mono u v hkm w, distance_nonneg u v m w]
  refine (mul_le_mul_of_nonneg_left hm (taper_pos u v m w).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hx
    (by positivity : (0 : ℝ) ≤ Fintype.card J * Real.sqrt 2)]

theorem envelope_bound [Nonempty J] (hkm : k ≤ m)
    (hg : Integrable (fun w => g w ^ 2) μ)
    {K L : W → ℝ} (hi : Integrable K μ) (hj : Integrable L μ)
    (h : ∀ᵐ w ∂μ, g w ^ 2 * Real.exp (-H w) ≤ K w)
    (h' : ∀ᵐ w ∂μ, Real.exp (-H w) ≤ L w) :
    (∑ a, envelope μ u v g m k a) ^ 2 ≤
      2 * Fintype.card J * (∫ w, K w ∂μ) * (∫ w, L w ∂μ) := by
  have hp := weight_coherent hv hg (fun _ => sq_nonneg _)
  have hq := reflected_coherent (μ := μ) u hv m
  have hs := test_pos (fun i : Fin k => u i) d t
  refine (affinity_bound hp hq hs).trans ?_
  have ht₁ := numerator_bound hv ht hd he hg hi h
  have ht₂ := reflection_bound hv ht hd he hkm hj h'
  refine (mul_le_mul ht₁ ht₂
    (Finset.sum_nonneg fun a _ => div_nonneg (hq.nonneg _ _) (hs _).le)
    ((Finset.sum_nonneg fun a _ => mul_nonneg (hp.nonneg _ _) (hs _).le).trans ht₁)).trans_eq ?_
  rw [show (∫ w, K w ∂μ) * Real.sqrt 2 * ((∫ w, L w ∂μ) * (Fintype.card J * Real.sqrt 2)) =
      Real.sqrt 2 ^ 2 * Fintype.card J * (∫ w, K w ∂μ) * (∫ w, L w ∂μ) by ring,
    Real.sq_sqrt (by norm_num)]

end Rati.SLT.BinaryEvidence
