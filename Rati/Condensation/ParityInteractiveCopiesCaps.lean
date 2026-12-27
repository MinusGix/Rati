/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesUncertainty

/-!
# Two caps determine every binding reply loss
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

namespace Uncertain

variable {n : Noise} {t d q : ℝ} {m k : Mode}
  (x : 0 < t) (y : 0 < d)

include x y

theorem factor_pos (n : Noise) (a : m ≠ .bit) (b : m ≠ .split) :
    0 < factor (rate n) t d m := by
  obtain ⟨p,r,_⟩ := share n m a b
  exact lt_min x (div_pos (mul_pos (add_pos p r) y) p)

theorem cost_zero (a : m ≠ .full) (b : k ≠ .full) :
    cost (rate n) t d m k = 0 ↔ m.covers k := by
  rw [cost,← penalty_zero (rate_mem n) a b]
  refine ⟨fun h => ?_,by intro h; rw [h,mul_zero]⟩
  by_cases g : m = .bit ∨ m = .split
  · exact (penalty_zero (rate_mem n) a b).mpr (by unfold Mode.covers; tauto)
  push Not at g
  exact (mul_eq_zero.mp h).resolve_left (factor_pos x y _ g.1 g.2).ne'

theorem cost_nonneg (a : m ≠ .full) (b : k ≠ .full) :
    0 ≤ cost (rate n) t d m k := by
  by_cases g : m = .bit ∨ m = .split
  · exact ((cost_zero x y a b).mpr (by unfold Mode.covers; tauto)).ge
  push Not at g
  exact mul_nonneg (factor_pos x y _ g.1 g.2).le (penalty_nonneg (rate_mem n).1.le _ _)

omit x y in
theorem cost_all (n : Noise) (m k : Mode) :
    cost (rate n) 1 1 m k = penalty (rate n) m k := by
  by_cases g : m = .bit ∨ m = .split
  · rcases g with rfl|rfl <;> simp [cost,penalty,silencePair,silence]
  push Not at g
  obtain ⟨p,r,_⟩ := share n m g.1 g.2
  unfold cost factor
  dsimp only
  rw [min_eq_left,one_mul]
  rw [mul_one,le_div_iff₀ p,one_mul]
  exact le_add_of_nonneg_right r.le

/-- Each worst loss is capped twice. The first cap comes from
total row mass and the second from possible disagreement. -/
def heavyCap (q t d : ℝ) := min (t * heavyLoss q) (d * q^3)
def rareCap (q t d : ℝ) := min (t * rareLoss q) (d * (q^2 * (1-q)))
def bothCap (q t d : ℝ) := min (t * rareLoss q) (d * q^2)
def stopCap (q t d : ℝ) := min (t * stopLoss q) (d * q^2)

variable (u : q ∈ Ioo (0 : ℝ) (1 / 2))
include u

omit x y in
theorem directions :
    cost q t d .heavy .both = heavyCap q t d ∧ cost q t d .rare .both = rareCap q t d ∧
    cost q t d .both .rare = bothCap q t d ∧ cost q t d .stop .both = stopCap q t d := by
  obtain ⟨p,b,c⟩ := loss_order u
  have l := p.trans b
  have g := l.trans c
  have a := u.1
  have z : 0 < 1-q := by linarith only [u.2]
  have w : 0 < 2-q := by linarith only [u.2]
  simp only [cost,factor,silencePair,silence,↓reduceIte,Bool.true_eq_false,div_one,
    heavy_both u,rare_both u,both_rare u,stop_both u,min_mul_of_nonneg _ _ p.le,
    min_mul_of_nonneg _ _ l.le,min_mul_of_nonneg _ _ g.le,heavyCap,rareCap,bothCap,stopCap]
  rw [show 1+(1-q) = 2-q by ring,show 1-q+1 = 2-q by ring]
  refine ⟨congrArg (min _) ?_,congrArg (min _) ?_,congrArg (min _) ?_,congrArg (min _) ?_⟩ <;>
    simp only [heavyLoss,rareLoss,stopLoss] <;> field_simp
  ring

theorem order :
    0 < heavyCap q t d ∧ heavyCap q t d < rareCap q t d ∧ rareCap q t d < stopCap q t d ∧
    rareCap q t d ≤ bothCap q t d ∧ (bothCap q t d ≤ rareCap q t d ↔ t / (2-q) ≤ d) := by
  obtain ⟨p,b,c⟩ := loss_order u
  have a := u.1
  have r : 0 < 1-q := by linarith only [u.2]
  have s : 0 < 2-q := by linarith only [u.2]
  have g := mul_lt_mul_of_pos_left (show q < 1-q by linarith only [u.2]) (sq_pos_of_pos a)
  rw [← pow_succ] at g
  have f := mul_lt_mul_of_pos_left
    (mul_lt_of_lt_one_right (sq_pos_of_pos a) (sub_lt_self 1 a)) y
  refine ⟨lt_min (mul_pos x p) (mul_pos y (pow_pos a 3)),
    min_lt_min (mul_lt_mul_of_pos_left b x) (mul_lt_mul_of_pos_left g y),
    min_lt_min (mul_lt_mul_of_pos_left c x) f,min_le_min le_rfl f.le,?_⟩
  rw [bothCap,rareCap,le_min_iff,and_iff_right (min_le_left _ _),min_le_iff,or_iff_left f.not_ge,
    rareLoss,show t * (q^2 * (1-q) / (2-q)) = (t/(2-q)) * (q^2 * (1-q)) by ring]
  exact mul_le_mul_iff_left₀ (mul_pos (sq_pos_of_pos a) r)

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
