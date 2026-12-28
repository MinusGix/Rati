/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryDecision
import RatiSLTExamples.BandMinimax

/-!
# Comparing a vanishing signal with a price

Compare the signed count in the endpoint direction against its mean
at reward t and speed b. For a magnitude test use the absolute count.
With speed in [a,b], the interval of ambiguous rewards lies between
t exp(-(b-a) log n) and t. In particular, testing the sign costs
nothing extra for an unknown speed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryDecision BinaryRegression Set

inductive Target
  | signed
  | magnitude

def Target.value : Target → ℝ → ℝ
  | .signed => id
  | .magnitude => abs

def meanAt (b : ℝ) (n : ℕ) (x α : ℝ) :=
  drift (predictor n (x,α)) (cumulative (decay b) n)

def noise (b : ℝ) (n : ℕ) := 1 / Real.sqrt (info b n)

def ambiguity (a b t : ℝ) (n : ℕ) := t * min 1 (uncertainty a b n)

def penalty (a b t : ℝ) (n : ℕ) := min (ambiguity a b t n) (load b n * noise b n)

def margin (a b t : ℝ) (n : ℕ) := noise b n + penalty a b t n

def comparison (q : Target) (b t : ℝ) (n : ℕ) (y : Fin n → Bool) :=
  choose (q.value (projection 0 (cumulative (decay b) n) y) - meanAt b n t b)

variable {n : ℕ} {a b t x α : ℝ}

theorem Target.abs_value (q : Target) (x : ℝ) : |q.value x| = |x| := by
  cases q <;> simp [value]

theorem Target.contract (q : Target) (x y : ℝ) : |q.value x - q.value y| ≤ |x - y| := by
  cases q
  · exact le_rfl
  · exact abs_abs_sub_abs_le_abs_sub _ _

theorem Target.mean (q : Target) (b : ℝ) (n : ℕ) (x α : ℝ) :
    q.value (meanAt b n x α) = meanAt b n (q.value x) α := by
  cases q
  · rfl
  change |meanAt b n x α| = meanAt b n |x| α
  have hp : 0 ≤ meanAt b n |x| α := by
    unfold meanAt drift
    refine Finset.sum_nonneg fun i _ => mul_nonneg (by unfold cumulative decay; positivity) ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    refine div_nonneg (Real.sinh_nonneg_iff.mpr ?_) (Real.cosh_pos _).le
    simp only [predictor, decay]
    positivity
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hp ⊢
    exact abs_of_nonneg hp
  · rw [abs_of_nonpos hx] at hp ⊢
    have he : meanAt b n (-x) α = -meanAt b n x α := by
      simp [meanAt, drift, predictor, Real.tanh_neg, Finset.sum_neg_distrib]
    exact abs_of_nonpos (by linarith) |>.trans he.symm

theorem Target.residual (q : Target) (w : ℝ × ℝ) (b : ℝ) (y : Fin n → Bool) :
    |q.value (projection 0 (cumulative (decay b) n) y) - meanAt b n (q.value w.1) w.2| ≤
      |projection (predictor n w) (cumulative (decay b) n) y| := by
  rw [← q.mean]
  refine (q.contract _ _).trans ?_
  rw [projection_shift (predictor n w), meanAt]
  simp

def floorPrice (a b t : ℝ) (n : ℕ) := t * Real.exp (-uncertainty a b n)

namespace Valid

variable (h : Valid b n)
include h

theorem noise_pos : 0 < noise b n := one_div_pos.mpr (Real.sqrt_pos.2 h.ip)

theorem ambiguity_nonneg (hab : a ≤ b) (ht : 0 ≤ t) : 0 ≤ ambiguity a b t n :=
  mul_nonneg ht (le_min zero_le_one (mul_nonneg (sub_nonneg.mpr hab) h.lp.le))

theorem penalty_nonneg (hab : a ≤ b) (ht : 0 ≤ t) : 0 ≤ penalty a b t n :=
  le_min (h.ambiguity_nonneg hab ht) (mul_nonneg h.hp.le h.noise_pos.le)

theorem margin_pos (hab : a ≤ b) (ht : 0 ≤ t) : 0 < margin a b t n :=
  add_pos_of_pos_of_nonneg h.noise_pos (h.penalty_nonneg hab ht)

theorem above (hx : |x| ≤ 1) (hα : α ∈ Icc 0 b) (ht : t ∈ Icc 0 1) (he : t ≤ x) :
    2 * curvature * endpointStrength b n * (x - t) ≤ meanAt b n x α - meanAt b n t b := by
  refine drift_lower (show (x,α) ∈ domain from
    ⟨abs_le.mp hx, hα.1, hα.2.trans h.subcritical⟩)
    (show (t,b) ∈ domain from ⟨⟨by dsimp; linarith [ht.1], ht.2⟩, h.nonneg, h.subcritical⟩)
    (sub_nonneg.mpr he) _ (fun i => Or.inr ⟨Real.rpow_pos_of_pos (by positivity) _, ?_⟩)
  have hu : cumulative (decay b) n i ≤ decay α (i.val + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (neg_le_neg hα.2)
  rw [mul_sub]
  exact sub_le_sub (mul_le_mul_of_nonneg_right hu (ht.1.trans he)) le_rfl

theorem below (hx : |x| ≤ 1) (ha : 0 ≤ a) (hα : α ∈ Icc a b) (ht : t ∈ Icc 0 1)
    (he : x ≤ floorPrice a b t n) :
    2 * curvature * endpointStrength b n * (floorPrice a b t n - x) ≤
      meanAt b n t b - meanAt b n x α := by
  refine drift_lower
    (show (t,b) ∈ domain from ⟨⟨by dsimp; linarith [ht.1], ht.2⟩, h.nonneg, h.subcritical⟩)
    (show (x,α) ∈ domain from ⟨abs_le.mp hx, ha.trans hα.1, hα.2.trans h.subcritical⟩)
    (sub_nonneg.mpr he) _ (fun i => Or.inr ⟨Real.rpow_pos_of_pos (by positivity) _, ?_⟩)
  have hu : cumulative (decay b) n i ≤ decay α (i.val + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (neg_le_neg hα.2)
  refine (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr he)).trans ?_
  rw [mul_sub]
  refine sub_le_sub ?_ le_rfl
  change decay α (i.val + 1) * floorPrice a b t n ≤ decay b (i.val + 1) * t
  rw [floorPrice, mul_left_comm, decay_factor b α, mul_comm (decay α _), mul_assoc]
  have hp : Real.exp (-uncertainty a b n) ≤ (↑(i.val+1) : ℝ) ^ (α-b) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp, uncertainty]
    have hh := mul_le_mul (show b - α ≤ b - a by linarith [hα.1])
      (Real.log_le_log (by positivity : 0 < (↑(i.val+1) : ℝ))
        (by exact_mod_cast i.isLt : (↑(i.val+1) : ℝ) ≤ n))
      (Real.log_nonneg (by norm_cast; omega)) (sub_nonneg.mpr (hα.1.trans hα.2))
    linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_right hp
    (mul_nonneg (by unfold decay; positivity : 0 ≤ decay α (i.val+1)) ht.1)]

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
