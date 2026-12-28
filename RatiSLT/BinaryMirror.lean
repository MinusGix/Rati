/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryAffinity
import RatiSLT.EvidenceComparison

/-!
# Reflecting a binary experiment around an arbitrary truth

Write u for the sequence of true half log odds. The auxiliary model
with predictors 2u-v reverses the linear part of the log likelihood
ratio. Downweight its prior by exp(-‖v-u‖²) at a final horizon m.
The product of the two marginal likelihoods then controls the true
likelihood at every earlier time, using one fixed reflected mixture.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning BinaryRegression DiscountProbe MeasureTheory Set

def truth (u : ℕ → ℝ) (n : ℕ) := law (fun i : Fin n => u i)

theorem truth_coherent (u : ℕ → ℝ) : Coherent (fun n a => truth u n a) :=
  ⟨fun _ _ => (truth _ _).nonneg _, fun n a => model_split id n u a⟩

theorem mirror_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (a : ι → Bool) :
    law u a ^ 2 * Real.exp (-strength (v-u)) ≤
      law v a * law (fun i => 2 * u i - v i) a := by
  let r i := 2 * u i - v i
  have hr : r - u = -(v - u) := by
    ext i
    simp only [Pi.sub_apply, Pi.neg_apply, r]
    ring
  have hs : strength (r - u) = strength (v - u) := by
    rw [hr]
    simp only [strength, Pi.neg_apply, neg_sq]
  have he : projection u (r - u) a = -projection u (v - u) a := by
    rw [hr]
    simp only [projection, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have h₁ := log_ratio u v a
  have h₂ := log_ratio u r a
  rw [he] at h₂
  have hh := kl_global u r
  rw [hs] at hh
  change _ ≤ law v a * law r a
  rw [← Real.log_le_log_iff (mul_pos (sq_pos_of_pos (law_pos u a)) (Real.exp_pos _))
      (mul_pos (law_pos v a) (law_pos r a)), Real.log_mul (pow_ne_zero _ (law_pos _ _).ne')
      (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, Nat.cast_ofNat,
    Real.log_mul (law_pos _ _).ne' (law_pos _ _).ne']
  linarith only [h₁, h₂, kl_global u v, hh]

variable {W : Type*} {u : ℕ → ℝ} {v : W → ℕ → ℝ} {n m : ℕ}

def mirror (u : ℕ → ℝ) (v : W → ℕ → ℝ) (w : W) (i : ℕ) := 2 * u i - v w i

def distanceSq (u : ℕ → ℝ) (v : W → ℕ → ℝ) (n : ℕ) (w : W) :=
  strength (fun i : Fin n => v w i - u i)

def taper (u : ℕ → ℝ) (v : W → ℕ → ℝ) (m : ℕ) (w : W) :=
  Real.exp (-distanceSq u v m w)

theorem distance_nonneg (u : ℕ → ℝ) (v : W → ℕ → ℝ) (n : ℕ) (w : W) :
    0 ≤ distanceSq u v n w := strength_nonneg _

theorem distance_mono (u : ℕ → ℝ) (v : W → ℕ → ℝ) (hn : n ≤ m) (w : W) :
    distanceSq u v n w ≤ distanceSq u v m w := by
  have he (j : ℕ) : distanceSq u v j w = ∑ i ∈ Finset.range j, (v w i - u i) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun i => (v w i - u i) ^ 2) j
  rw [he, he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun _ _ _ => sq_nonneg _)

theorem distance_mirror (u : ℕ → ℝ) (v : W → ℕ → ℝ) (n : ℕ) (w : W) :
    distanceSq u (mirror u v) n w = distanceSq u v n w := by
  unfold distanceSq strength mirror
  exact Finset.sum_congr rfl fun i _ => by ring

theorem taper_pos (u : ℕ → ℝ) (v : W → ℕ → ℝ) (m : ℕ) (w : W) :
    0 < taper u v m w := Real.exp_pos _

variable [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]

def locality (μ : Measure W) (u : ℕ → ℝ) (v : W → ℕ → ℝ) (m : ℕ) :=
  ∫ w, taper u v m w ∂μ

def reflected (μ : Measure W) (u : ℕ → ℝ) (v : W → ℕ → ℝ) (m : ℕ) :=
  weight μ (mirror u v) (taper u v m)

theorem mirror_measurable (u : ℕ → ℝ) (hv : Measurable v) : Measurable (mirror u v) :=
  Measurable.of_eval fun i => measurable_const.sub ((measurable_pi_apply i).comp hv)

theorem distance_measurable (u : ℕ → ℝ) (hv : Measurable v) (n : ℕ) :
    Measurable (distanceSq u v n) := by
  unfold distanceSq strength
  fun_prop

theorem taper_integrable (u : ℕ → ℝ) (hv : Measurable v) (n : ℕ) :
    Integrable (taper u v n) μ :=
  mass_integrable (distance_measurable u hv n) (distance_nonneg _ _ n)

theorem reflected_coherent (u : ℕ → ℝ) (hv : Measurable v) (m : ℕ) :
    Coherent (reflected μ u v m) :=
  weight_coherent (mirror_measurable u hv) (taper_integrable _ hv _) (fun _ => (Real.exp_pos _).le)

theorem mirror_lower (u : ℕ → ℝ) (hv : Measurable v) (hn : n ≤ m) (a : Row n) :
    (truth u n a * locality μ u v m) ^ 2 ≤ weight μ v 1 n a * reflected μ u v m n a := by
  let L := taper u v m
  have hi : Integrable L μ := taper_integrable u hv m
  have ht (w : W) : (truth u n a * L w) ^ 2 ≤
      model v n w a * (L w * model (mirror u v) n w a) := by
    have he : L w ≤ Real.exp (-distanceSq u v n w) :=
      Real.exp_le_exp.mpr (neg_le_neg (distance_mono _ _ hn w))
    have hh : truth u n a ^ 2 * L w ≤ model v n w a * model (mirror u v) n w a :=
      (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
        (mirror_point (fun i : Fin n => u i) (fun i => v w i) a)
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ L w from (Real.exp_pos _).le)]
  have h (t : ℝ) : 0 ≤ reflected μ u v m n a * (t*t) +
      (-2 * (truth u n a * locality μ u v m)) * t + weight μ v 1 n a := by
    have hu : 2 * t * (truth u n a * locality μ u v m) ≤
        weight μ v 1 n a + t ^ 2 * reflected μ u v m n a := by
      have h₁ := weighted_integrable (g := (1 : W → ℝ)) hv
        (integrable_const (μ := μ) (1 : ℝ)) n a
      have h₂ := weighted_integrable (mirror_measurable u hv) hi n a
      unfold reflected weight locality
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add h₁ (h₂.const_mul (t ^ 2))]
      refine integral_mono ((hi.const_mul _).const_mul _) (h₁.add (h₂.const_mul _)) ?_
      intro w
      simp only [Pi.one_apply, one_mul]
      exact pair_lower ((model v n w).nonneg _)
        (mul_nonneg (Real.exp_pos _).le ((model _ _ _).nonneg _)) (ht w)
    linarith only [hu]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

end Rati.SLT.BinaryEvidence
