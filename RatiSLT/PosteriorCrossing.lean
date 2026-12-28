/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryScreen

/-!
# Posterior contraction along binary observations

Test a set of alternatives at the start of a block and lower bound
the local likelihood integral at the end. A single exponential bound
controls the chance of large posterior mass anywhere in between.
The finer bound uses a Laplace integral of all detection levels.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning BinaryRegression Contrast DiscountProbe MeasureTheory Set Filter

variable {W J : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
  {u : ℕ → ℝ} {v : W → ℕ → ℝ} {k m : ℕ} {H : W → ℝ} {S : Set W} {c t : ℝ}
  [Fintype J] [Nonempty J] {d : J → Fin k → ℝ}

def probability (μ : Measure W) (v : W → ℕ → ℝ) (S : Set W) :=
  report μ v (S.indicator 1)

def detectMoment (H : W → ℝ) (w : W) := Real.exp (H w / 4)

def testMass (μ : Measure W) (H : W → ℝ) := ∫ w, Real.exp (-(H w) / 2) ∂μ

theorem indicator_integrable (μ : Measure W) [IsFiniteMeasure μ] (hS : MeasurableSet S) :
    Integrable (S.indicator (1 : W → ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hS

variable (hv : Measurable v) (ht : 0 < t) (hd : ∀ j, strength (d j) ≤ t)
include hv ht hd

theorem event_bound (hkm : k ≤ m) (hc : 0 ≤ c) (hS : MeasurableSet S)
    (he : ∀ᵐ w ∂μ, w ∈ S → Detects (fun i : Fin k => u i) (fun i => v w i) d t c) :
    ∑ a, envelope μ u v (S.indicator 1) m k a ≤
      Real.sqrt (2 * Fintype.card J) * μ.real univ * Real.exp (-c / 2) := by
  classical
  let g := S.indicator (1 : W → ℝ)
  let G (w : W) := if w ∈ S then c else 0
  have hg : Integrable (fun w => g w ^ 2) μ := by
    simpa only [show (fun w => g w ^ 2) = g by
      ext w; by_cases h : w ∈ S <;> simp [g, h]] using indicator_integrable μ hS
  have hh : Detected μ u v d t G := by
    filter_upwards [he] with w hw
    by_cases h : w ∈ S
    · simpa only [G, ite_eq_left h] using hw h
    · exact ⟨Classical.arbitrary J, by simp [G, h, sq_nonneg]⟩
  have he' : ∀ᵐ w ∂μ, Real.exp (-G w) ≤ (1 : ℝ) := by
    filter_upwards [hh] with w hw
    by_cases h : w ∈ S
    · exact Real.exp_le_one_iff.mpr (by simpa [G, h] using hc)
    simp [G, h]
  have hu := envelope_bound hv ht hd hh hkm hg
    (integrable_const (μ := μ) (Real.exp (-c))) (integrable_const (1 : ℝ))
    (Eventually.of_forall fun w => by
      by_cases h : w ∈ S
      · simp [G, g, h]
      · simp [G, g, h, (Real.exp_pos _).le]) he'
  rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul] at hu
  apply le_of_sq_le_sq _ (by positivity)
  refine hu.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _),
    ← Real.exp_add, add_halves]
  ring

theorem moment_bound (he : Detected μ u v d t H) (hkm : k ≤ m)
    (hh : Measurable H) (h₀ : 0 ≤ H) (hg : Integrable (fun w => detectMoment H w ^ 2) μ) :
    ∑ a, envelope μ u v (detectMoment H) m k a ≤
      Real.sqrt (2 * Fintype.card J) * testMass μ H := by
  have hi : Integrable (fun w => Real.exp (-H w / 2)) μ := by
    simp only [neg_div]
    exact mass_integrable (by fun_prop) (fun w => div_nonneg (h₀ _) (by norm_num))
  have ht' := envelope_bound hv ht hd he hkm hg hi hi (Eventually.of_forall fun w => by
    rw [detectMoment, sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith)
    (Eventually.of_forall fun w => Real.exp_le_exp.mpr (by
      linarith only [show 0 ≤ H w from h₀ w]))
  have hp : 0 ≤ testMass μ H := integral_nonneg fun _ => (Real.exp_pos _).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), sq (testMass μ H), ← mul_assoc]
  exact ht'

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {δ : ℝ} (hX : MeasurePreserving (history X m) P (truth u m).toPMF.toMeasure)
  (hkm : k ≤ m) (hl : 0 < locality μ u v m) (hδ : 0 < δ)

include hX hkm hl hδ

theorem event_crossing (hc : 0 ≤ c) (hS : MeasurableSet S)
    (he : ∀ᵐ w ∂μ, w ∈ S → Detects (fun i : Fin k => u i) (fun i => v w i) d t c) :
    P.real {ω | ∃ n ∈ Icc k m, δ ≤ |probability μ v S n (history X n ω)|} *
      (δ * locality μ u v m) ≤
      Real.sqrt (2 * Fintype.card J) * μ.real univ * Real.exp (-c / 2) := by
  have hg := indicator_integrable μ hS
  have hg₂ : Integrable (fun w => (S.indicator (1 : W → ℝ) w) ^ 2) μ := by
    refine hg.congr (Eventually.of_forall fun w => ?_)
    by_cases h : w ∈ S <;> simp [h]
  exact (report_crossing hv hg hg₂ hX hkm hl hδ).trans (event_bound hv ht hd hkm hc hS he)

theorem moment_crossing (he : Detected μ u v d t H) (hh : Measurable H) (h₀ : 0 ≤ H)
    (hg : Integrable (fun w => detectMoment H w ^ 2) μ) :
    P.real {ω | ∃ n ∈ Icc k m, δ ≤ |report μ v (detectMoment H) n (history X n ω)|} *
      (δ * locality μ u v m) ≤ Real.sqrt (2 * Fintype.card J) * testMass μ H := by
  have hi : Integrable (detectMoment H) μ := by
    refine hg.mono' (by unfold detectMoment; fun_prop) (Eventually.of_forall fun w => ?_)
    rw [detectMoment, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_self_pow₀ (Real.one_le_exp_iff.mpr (div_nonneg (h₀ w) (by norm_num))) (by norm_num)
  exact (report_crossing hv hi hg hX hkm hl hδ).trans (moment_bound hv ht hd he hkm hh h₀ hg)

end Rati.SLT.BinaryEvidence
