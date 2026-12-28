/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CalibrationPosterior
import RatiSLT.RandomComparison

/-!
# Forecasting posterior error under misspecification

The actual action law has independent coordinates of log odds 2 vᵢ.
The learner uses 2 dᵢ x and a uniform prior on [-1,1]. The true law
need not be in this model or even admit bounded logits uniformly in n.
The order at any target uses only the learner's design and a single
projection of the true mean signs.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Calibration

open Rati.Learning BinaryRegression MeasureTheory Filter Asymptotics
open scoped Topology

variable {ι : Type*} [Fintype ι] (d v : ι → ℝ)

/-- Deterministic comparison for the learner's posterior squared error.
The target u can change with the experiment. -/
def rate (u : ℝ) := scale d (drift v d) u ^ 2

theorem rate_pos (u : ℝ) : 0 < rate d v u := pow_pos (scale_pos _ _ _) _

def factor (a : ι → Bool) := (1 + projection v d a ^ 2 / size d) ^ 2

theorem factor_pos (a : ι → Bool) : 0 < factor d v a := by
  have := size_pos d
  unfold factor
  positivity

private def multiplier := (2 + curvature⁻¹) ^ 2

private theorem multiplier_pos : 0 < multiplier := by
  have := curvature_pos
  unfold multiplier
  positivity

variable {d}

private theorem perturbation (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (u : ℝ) :
    let r := scale d (projection 0 d a) u ^ 2
    rate d v u ≤ multiplier * factor d v a * r ∧
    r ≤ multiplier * factor d v a * rate d v u := by
  have h₁ := pow_le_pow_left₀ (scale_pos _ _ _).le
    (scale_change hd (drift v d) (projection 0 d a) u) 2
  have h₂ := pow_le_pow_left₀ (scale_pos _ _ _).le
    (scale_change hd (projection 0 d a) (drift v d) u) 2
  have he : projection 0 d a - drift v d = projection v d a := by
    rw [projection_shift v, add_sub_cancel_right]
  rw [mul_pow, mul_pow, sub_sq_comm (drift v d), he] at h₁
  rw [mul_pow, mul_pow, he] at h₂
  exact ⟨h₁, h₂⟩

variable [DecidableEq ι]

theorem comparison :
    ∃ l > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (d v : ι → ℝ), (∀ i, |d i| ≤ 1) → ∀ u,
      RandomComparison (law v) (fun a => loss d a u) (factor d v) (rate d v u)
        l b (64 * Real.sqrt 2) := by
  obtain ⟨l, hl, b, hb, he⟩ := loss_bounds
  have hm := multiplier_pos
  refine ⟨l / multiplier, by positivity, b * multiplier, by positivity, fun d v hd u =>
    ⟨fun a => loss_nonneg d a u, fun a => (factor_pos d v a).le, ?_, ?_, ?_⟩⟩
  · intro a
    have hn := factor_pos d v a
    refine (mul_le_mul_of_nonneg_left (perturbation v hd a u).1
      (div_pos hl hm).le).trans ?_
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (he d hd a u).1 hn.le)
    field_simp
  · intro a
    refine (he d hd a u).2.trans
      ((mul_le_mul_of_nonneg_left (perturbation v hd a u).2 hb.le).trans_eq ?_)
    ring
  · exact projection_fourth v d (size_pos d) (le_add_of_nonneg_left zero_le_one)

variable (d)

/-- Frequentist risk of a draw from the fitted posterior at target u. -/
def meanLoss (u : ℝ) := (law v).expect (fun a => loss d a u)

theorem mean_bounds :
    ∃ l > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (d v : ι → ℝ), (∀ i, |d i| ≤ 1) → ∀ u,
      l * rate d v u ≤ meanLoss d v u ∧ meanLoss d v u ≤ b * rate d v u := by
  obtain ⟨l, hl, b, hb, he⟩ := comparison
  refine ⟨l / (4 * (64 * Real.sqrt 2)), by positivity,
    b * (64 * Real.sqrt 2), by positivity, fun d v hd u =>
    (he d v hd u).mean hl hb (rate_pos _ _ _).le (by positivity)⟩

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  {D : ∀ n, I n → ℝ} (V : ∀ n, I n → ℝ) (u : ℕ → ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ∀ n, Ω → I n → Bool}

theorem mean_order (hd : ∀ n i, |D n i| ≤ 1) :
    (fun n => meanLoss (D n) (V n) (u n)) =Θ[atTop] (fun n => rate (D n) (V n) (u n)) := by
  obtain ⟨l, hl, b, _, he⟩ := mean_bounds
  have hp n := (mul_pos hl (rate_pos _ _ _)).trans_le (he _ (V n) (hd n) (u n)).1
  constructor
  · refine isBigO_iff.mpr ⟨b, Eventually.of_forall fun n => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hp n), abs_of_pos (rate_pos _ _ _)]
    exact (he _ _ (hd n) _).2
  · refine isBigO_iff.mpr ⟨l⁻¹, Eventually.of_forall fun n => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hp n), abs_of_pos (rate_pos _ _ _),
      ← div_eq_inv_mul, le_div_iff₀' hl]
    exact (he _ _ (hd n) _).1

theorem loss_rate (hd : ∀ n i, |D n i| ≤ 1)
    (h : ∀ n, MeasurePreserving (X n) P (law (V n)).toPMF.toMeasure) :
    HasRateInProbability P (fun n ω => loss (D n) (X n ω) (u n))
      (fun n => rate (D n) (V n) (u n)) := by
  obtain ⟨l, hl, b, hb, he⟩ := comparison
  exact HasRateInProbability.of_randomComparison h hl hb (by positivity)
    (fun n => (rate_pos (D n) (V n) (u n)).le) (fun n => he _ _ (hd n) _)

theorem mean_iff_probability (hd : ∀ n i, |D n i| ≤ 1)
    (h : ∀ n, MeasurePreserving (X n) P (law (V n)).toPMF.toMeasure) :
    Tendsto (fun n => meanLoss (D n) (V n) (u n)) atTop (𝓝 0) ↔
    TendstoInMeasure P (fun n ω => loss (D n) (X n ω) (u n)) atTop (fun _ => 0) :=
  (mean_order V u hd).tendsto_zero_iff.trans
    ((loss_rate V u hd h).tendstoInMeasure_zero_iff
      (Eventually.of_forall fun _ => (rate_pos _ _ _).le)).symm

end Rati.SLT.DiscountProbe.Calibration
