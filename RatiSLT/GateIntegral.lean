/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LikelihoodGate

/-! # Average cost of the likelihood check

A one-sided exponential bound is sufficient. The tuning parameter
in that bound may depend on the true mixture fraction, while the
decision itself uses just the two fixed tests.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Real Set LawFamily MeasureTheory

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {t w b : ℝ} {f : A → Bool}

theorem gate_risk (p q : ProbDist A ℝ)
    (ht : ∀ x : unitInterval, cutRisk P f t x ≤ |x.val - t| * exp (-b * (x.val - t) ^ 2))
    (hh : ∀ x : unitInterval, t ≤ x.val → ∃ s ≥ (0 : ℝ),
      (P x).expect (fun y => exp (s * (klDiv q p - logRatio p q y))) ≤
        exp (-b * (x.val - t) ^ 2)) (x : unitInterval) :
    cutRisk P (gate p q f) t x ≤ 2 * (|x.val - t| * exp (-b * (x.val - t) ^ 2)) := by
  rw [two_mul]
  rcases le_total t x.val with hx|hx
  · obtain ⟨s, hs, he⟩ := hh x hx
    refine (gate_loss p q (P x) f hs _ _).trans (add_le_add (ht x) ?_)
    rw [max_eq_left (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hx)]
    exact mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hx)
  refine (gate_loss p q (P x) f le_rfl (s := 0) _ _).trans (add_le_add (ht x) ?_)
  rw [max_eq_right (sub_nonpos.mpr hx), zero_mul]
  positivity

theorem gate_integral (hc : ∀ y, Continuous fun x => P x y)
    (hw : w ∈ Icc (0 : ℝ) 1) (ht : w ≤ t) (ht' : t ≤ 1 / 2) (hb : 0 < b)
    (hf : ∀ x : unitInterval, cutRisk P f t x ≤ 2 *
      (|x.val - t| * exp (-b * (x.val - t) ^ 2))) :
    (∫ x, cutRisk P f w x) ≤ 4 / b + (t - w) ^ 2 := by
  have hg : Continuous (fun x : unitInterval =>
      2 * (|x.val - t| * exp (-b * (x.val - t) ^ 2))) := by fun_prop
  have he := integral_mono (μ := volume)
    ((cutRisk_continuous hc t f).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _)) hf
  rw [integral_const_mul] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left
    (threshold_integral hb ⟨hw.1.trans ht, by linarith⟩) zero_le_two)
  have hd := cutRisk_shift hc f hw (sub_nonneg.mpr ht) (by linarith [hw.1])
  rw [add_sub_cancel] at hd
  have hn := integral_nonneg (μ := volume) (cutRisk_nonneg P f (w + 2 * (t - w)))
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hd, hh, hn]

end Rati.SLT.Switch
