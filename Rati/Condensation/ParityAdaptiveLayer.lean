/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityAdaptiveCurve
import Rati.Condensation.ParityAdaptiveOne

/-!
# Choosing the cheaper trial from the disagreement count

At the boundary use a common bit. Strictly above it the
posterior over pairs of guesses is positive. If the error
allowance reaches one, even a verbatim copy fits the bound.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Adaptive
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Fitted

variable {n : ℕ} {c u : ℝ}

theorem full (hn : 0 < n) : Layer n 1 1 (Fitted.price 1 1) := by
  intro A _ μ z _
  refine ⟨z,(μ.H_card _).trans ?_,fun i => ?_⟩
  · have eq : Fitted.price 1 1 = log 4 := by
      norm_num [Fitted.price,cap,crossEntropy,four]
      rw [one_div,log_inv]
      ring
    rw [eq,Fintype.card_fun,Fintype.card_fin,show Fintype.card (Bool × Bool) = 4 by decide,
      Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact le_add_of_nonneg_right (fee_nonneg hn)
  simp [errors,bitLoss,miss,expect]

theorem layer (hn : 0 < n) (hc : c ∈ Ioc (1 / 2 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    Layer n u (c*u) (curve c u) := by
  intro A _ μ z hz
  have hb := join_mem hc
  rw [curve]
  split
  next le =>
    rcases hu.1.eq_or_lt with h|h
    · subst u
      have e : one c 0 = Fitted.price 0 0 := by norm_num [one,turn,Fitted.price,cap,crossEntropy]
      rw [e,mul_zero]
      exact exact_layer hn μ z hz
    have h' : u ∈ Ioc (0 : ℝ) (1 / 2) := ⟨h,le.trans hb.2⟩
    have t : (1-u)*turn c u + u*(1/2) = c*u := by
      rw [turn,mul_div_cancel₀ _ (by linarith only [h'.2] : 1-u ≠ 0)]
      ring
    rw [← t]
    exact trial_layer hn (turn_mem hc h') μ z hz
  next gt =>
    have pos : 0 < u := hb.1.trans (not_le.mp gt)
    have l : c*u ≤ u := mul_le_of_le_one_left hu.1 hc.2
    rcases (l.trans hu.2).eq_or_lt with e|e
    · have q := hu.2.antisymm (e.ge.trans l)
      rw [two,e,q]
      exact full hn μ z (fun a => (hz a).trans q)
    have cp : 0 < c := by linarith only [hc.1]
    have m : 2 * (c*u) * (1-c*u) < u := by
      apply sub_neg.mp
      rw [mix_eq hc]
      exact mul_neg_of_pos_of_neg (by positivity)
        (mul_neg_of_pos_of_neg (sq_pos_of_pos cp) (sub_neg.mpr (not_le.mp gt)))
    obtain ⟨g⟩ := fit_of_mix ⟨mul_pos cp pos,e⟩ l m
    exact g.layer hn μ z hz

end Rati.Condensation.NoisyParity.Words.Adaptive
