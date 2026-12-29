/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFittedRate

/-!
# A uniform error estimate for fitting the two forecasts

The fitted input bias only reduces the cross entropy. The
quadratic term for the fitted error rate will cost at most one
nat in expectation, uniformly in the requested fraction.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Fitted
open Real Set TwoReader Masks Rati.Learning Law ProbDist

variable {u c p t : ℝ}

theorem cross_best (hu : u ∈ Icc (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    crossEntropy u u ≤ crossEntropy u p := by
  have b : 0 < 1-p := sub_pos.mpr hp.2
  have l := sub_le_mul_log_div hu.1 hp.1.le (fun _ => hp.1.ne')
  have r := sub_le_mul_log_div (sub_nonneg.mpr hu.2) b.le (fun _ => b.ne')
  rcases hu.1.eq_or_lt with h|h
  · subst u
    simp [crossEntropy] at r ⊢
    linarith only [r,hp.1]
  rcases hu.2.eq_or_lt with k|k
  · subst u
    simp [crossEntropy] at l ⊢
    linarith only [l,hp.2]
  rw [log_div h.ne' hp.1.ne'] at l
  rw [log_div (sub_pos.mpr k).ne' b.ne'] at r
  unfold crossEntropy
  linarith only [r,l]

theorem cap_best_at (hp : p ∈ Ioc (0 : ℝ) (1 / 2)) (hu : u ∈ Icc (0 : ℝ) 1) :
    crossEntropy u (cap u) ≤ crossEntropy u p := by
  have hx : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1,by linarith only [hp.2]⟩
  rcases le_total u (1/2) with h|h
  · rw [cap,min_eq_left h]
    exact cross_best hu hx
  have q := cross_best (u:=1/2) (by norm_num) hx
  have gap : log p ≤ log (1-p) := log_le_log hp.1 (by linarith only [hp.2])
  have e := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr gap)
  rw [cap,min_eq_right h]
  unfold crossEntropy at *
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at q ⊢
  linarith only [q,e]

theorem cap_best (x : Noise) (hu : u ∈ Icc (0 : ℝ) 1) :
    crossEntropy u (cap u) ≤ crossEntropy u x.p :=
  cap_best_at ⟨x.pos,x.small.le⟩ hu

theorem level_eq (h : t ∈ Icc (0 : ℝ) 1) :
    Shell.level t = log 2 - binEntropy t := by
  rcases h.1.eq_or_lt with a|a
  · subst t
    simp [Shell.level]
  rcases h.2.eq_or_lt with b|b
  · subst t
    simp [Shell.level]
  rw [Shell.level,binEntropy,log_inv,log_inv,log_mul two_ne_zero a.ne',
    log_mul two_ne_zero (sub_pos.mpr b).ne']
  ring

def base (p c : ℝ) := log 2 + binEntropy p - 2*binEntropy (c*p)
def tangent (p c : ℝ) := log (1-p) - log p + 2*c*Shell.slope (c*p)

theorem price_bound (x : Noise) (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) (hu : u ∈ Icc (0 : ℝ) 1) :
    price u (c*u) ≤ base x.p c + (u-x.p) * tangent x.p c +
      2 * (c*u-c*x.p)^2 / (c*x.p*(1-c*x.p)) := by
  have hcp : c*x.p ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hc.1 x.pos,by nlinarith only [hc.1,hc.2,x.small]⟩
  have hcu : c*u ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hc.1.le hu.1,by nlinarith only [hc.1,hc.2,hu.2]⟩
  have v := Shell.level_bound hcp hcu
  rw [level_eq hcu,level_eq (Ioo_subset_Icc_self hcp)] at v
  have h := cap_best x hu
  rw [price,base,tangent,mul_div_assoc]
  conv_rhs => rw [binEntropy,log_inv,log_inv]
  unfold crossEntropy at h ⊢
  linarith only [h,v]

end Rati.Condensation.NoisyParity.Words.Fitted
