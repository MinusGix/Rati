/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesPenalty
import Rati.Condensation.ParityInteractiveCopiesInformation

/-!
# The three losses that distinguish the robust choices
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning

variable {q : ℝ} {m k : Mode}

theorem penalty_nonneg (a : 0 ≤ q) (m k : Mode) : 0 ≤ penalty q m k :=
  mul_nonneg a (le_max_left _ _)

theorem penalty_zero (a : q ∈ Ioo (0 : ℝ) (1 / 2)) (x : m ≠ .full) (y : k ≠ .full) :
    penalty q m k = 0 ↔ m.covers k := by
  let μ := coin q a.1 (a.2.trans (by norm_num))
  let i : Binary.Report := (false,true)
  have t : penalty q m k = (Dialogue.signal μ μ (record i m)).deficiency
      (Dialogue.signal μ μ (record i k)) := (penalty_eq (μ := μ) (i := i) x y).symm
  rw [t,Channel.deficiency_zero,record_order (show μ.p i.2 < 1 / 2 from a.2)]
  simp [y]

/-- Costs against the simultaneous marks. -/
def heavyLoss (q : ℝ) := q ^ 3 / (1 + q)
def rareLoss (q : ℝ) := q ^ 2 * (1 - q) / (2 - q)
def stopLoss (q : ℝ) := q ^ 2 / 2

variable (a : q ∈ Ioo (0 : ℝ) (1 / 2))
include a

theorem loss_order : 0 < heavyLoss q ∧ heavyLoss q < rareLoss q ∧ rareLoss q < stopLoss q := by
  have x := a.1
  have y := a.2
  have t : 0 < 2 - q := by linarith only [y]
  unfold heavyLoss rareLoss stopLoss
  refine ⟨by positivity,?_,?_⟩
  · rw [div_lt_div_iff₀ (by positivity) t]
    linarith only [mul_pos (sq_pos_of_pos x) (show 0 < 1 - 2*q by linarith only [y])]
  rw [div_lt_div_iff₀ t zero_lt_two]
  linarith only [pow_pos x 3]

theorem heavy_both : penalty q .heavy .both = heavyLoss q := by
  have p := a.1
  have e : q * (1 - q) ≤ 1 := by nlinarith only [a.2,sq_nonneg q]
  simp only [penalty,silencePair,silence,↓reduceIte,Bool.true_eq_false,one_mul,min_eq_left e]
  rw [show q - q * (1 - q) = q ^ 2 by ring,max_eq_right (by positivity),heavyLoss]
  ring

theorem rare_both : penalty q .rare .both = rareLoss q := by
  have p := a.1
  have z := sub_pos.mpr (a.2.trans (by norm_num : (1 : ℝ) / 2 < 1))
  have b := sub_le_self 1 p.le
  have e : (1 - q) * (1 - q) ≤ 1 := (mul_le_of_le_one_right z.le b).trans b
  simp only [penalty,silencePair,silence,↓reduceIte,Bool.true_eq_false,one_mul,min_eq_left e]
  rw [show 1-q - (1-q)*(1-q) = q * (1-q) by ring,max_eq_right (by positivity),rareLoss,
    show 1+(1-q) = 2-q by ring]
  ring

theorem both_rare : penalty q .both .rare = rareLoss q := by
  rw [← rare_both a]
  simp [penalty,silencePair,silence,add_comm,min_comm]

theorem stop_both : penalty q .stop .both = stopLoss q := by
  have p := a.1
  simp only [penalty,silencePair,silence,↓reduceIte,Bool.true_eq_false,one_mul,
    min_eq_left (sub_le_self 1 p.le),sub_sub_cancel]
  rw [max_eq_right (by positivity),stopLoss]
  ring

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
