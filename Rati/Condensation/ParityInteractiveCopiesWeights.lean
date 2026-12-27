/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesPrior
import Rati.Condensation.ParityInteractiveCopiesLosses

/-!
# Directional losses as functions of the two state masses
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning

namespace Prior

variable {q a b : ℝ} {m k : Mode}
  (t : q ∈ Ioo (0 : ℝ) (1 / 2)) (x : 0 < a) (y : 0 < b)

include t x y in
theorem adjustment_pos (p : m ≠ .bit) (r : m ≠ .split) :
    0 < adjustment q a b m := by
  have u := t.1
  have v := sub_pos.mpr (t.2.trans (by norm_num : (1 : ℝ)/2 < 1))
  cases m <;> first
    | exact (p rfl).elim
    | exact (r rfl).elim
    | simp only [adjustment,Channel.alignment,Channel.guessScale,silencePair,silence,↓reduceIte,
        Bool.true_eq_false,Bool.false_eq_true]
      exact mul_pos (lt_min (div_pos x (by positivity)) (div_pos y (by positivity))) (by positivity)

include t x y in
theorem cost_zero (p : m ≠ .full) (r : k ≠ .full) :
    priorCost q a b m k = 0 ↔ m.covers k := by
  rw [priorCost,← penalty_zero t p r]
  refine ⟨fun h => ?_,fun h => by rw [h,mul_zero]⟩
  by_cases g : m = .bit
  · exact (penalty_zero t p r).mpr (by unfold Mode.covers; tauto)
  by_cases f : m = .split
  · exact (penalty_zero t p r).mpr (by unfold Mode.covers; tauto)
  exact (mul_eq_zero.mp h).resolve_left (adjustment_pos t x y g f).ne'

include t x y in
theorem cost_nonneg (p : m ≠ .full) (r : k ≠ .full) :
    0 ≤ priorCost q a b m k := by
  by_cases h : m = .bit ∨ m = .split
  · exact ((cost_zero t x y p r).mpr (by unfold Mode.covers; tauto)).ge
  push Not at h
  exact mul_nonneg (adjustment_pos t x y h.1 h.2).le (penalty_nonneg t.1.le _ _)

variable (a b : ℝ)
include t

theorem price_heavy :
    priorCost q a b .heavy .both = q^2 * min a (b*q) := by
  rw [priorCost,heavy_both t]
  simp only [adjustment,Channel.alignment,Channel.guessScale,silencePair,silence,
    ↓reduceIte,Bool.true_eq_false,Bool.false_eq_true,div_one,heavyLoss]
  have p := t.1
  rw [show min (a / q) b = min a (b*q) / q by
    rw [← min_div_div_right p.le,mul_div_cancel_right₀ _ p.ne']]
  field_simp

theorem price_rare :
    priorCost q a b .rare .both = q^2 * min a (b*(1-q)) := by
  rw [priorCost,rare_both t]
  simp only [adjustment,Channel.alignment,Channel.guessScale,silencePair,silence,
    ↓reduceIte,Bool.true_eq_false,Bool.false_eq_true,div_one,rareLoss]
  have p : 0 < 1-q := by linarith only [t.2]
  have u : 0 < 2-q := by linarith only [t.2]
  rw [show min (a / (1-q)) b = min a (b*(1-q)) / (1-q) by
    rw [← min_div_div_right p.le,mul_div_cancel_right₀ _ p.ne'],show 1+(1-q) = 2-q by ring]
  field_simp

theorem price_both :
    priorCost q a b .both .rare = q^2 * min (a*(1-q)) b := by
  rw [min_comm,← price_rare t b a,priorCost,priorCost,both_rare t,rare_both t]
  simp [adjustment,Channel.alignment,Channel.guessScale,silencePair,silence,add_comm,min_comm]

theorem price_stop :
    priorCost q a b .stop .both = q^2 * min a b := by
  rw [priorCost,stop_both t]
  simp [adjustment,Channel.alignment,Channel.guessScale,silencePair,silence,stopLoss]
  ring

theorem price_challenge :
    priorCost q a b .both .heavy = q * (1-q) * min (a*(1-q)) b := by
  have p := t.1
  have u : 0 < 1-q := by linarith only [t.2]
  have v : 0 < 2-q := by linarith only [t.2]
  have e : (1-q)*q ≤ 1 := by nlinarith only [t.2,sq_nonneg q]
  simp only [priorCost,adjustment,Channel.alignment,Channel.guessScale,penalty,silencePair,
    silence,↓reduceIte,Bool.true_eq_false,Bool.false_eq_true,div_one,mul_one,min_eq_right e]
  rw [show min a (b / (1-q)) = min (a*(1-q)) b / (1-q) by
    rw [← min_div_div_right u.le,mul_div_cancel_right₀ _ u.ne'],show 1-q+1 = 2-q by ring,
    show 1-q-(1-q)*q = (1-q)^2 by ring,max_eq_right (by positivity)]
  field_simp

theorem price_challenge_rare :
    priorCost q a b .rare .heavy = q * (1-2*q) * min (a/(1-q)) b := by
  have p := t.1
  have u : 0 < 1-2*q := by linarith only [t.2]
  have v : 0 < 2-q := by linarith only [t.2]
  have e : q ≤ 1-q := by linarith only [t.2]
  simp only [priorCost,adjustment,Channel.alignment,Channel.guessScale,penalty,silencePair,
    silence,↓reduceIte,Bool.true_eq_false,Bool.false_eq_true,div_one,one_mul,mul_one,min_eq_right e]
  rw [show 1+(1-q) = 2-q by ring,show 1-q-q = 1-2*q by ring,max_eq_right (by positivity)]
  field_simp

theorem price_challenge_stop :
    priorCost q a b .stop .heavy = q * (1-q) * min a b := by
  have p := t.1
  have e : q < 1 := t.2.trans (by norm_num)
  have u := sub_pos.mpr e
  simp [priorCost,adjustment,Channel.alignment,Channel.guessScale,penalty,silencePair,
    silence,min_eq_right e.le,max_eq_right (by positivity : 0 ≤ (1 - q) / (1 + 1))]
  ring

end Prior

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
