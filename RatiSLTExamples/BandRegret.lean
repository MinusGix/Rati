/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.BandTest

/-!
# Choosing between a direct test and a reward estimate

Use a single count if the price-dependent uncertainty is small.
Otherwise estimate from two counts. When the safe cost is smaller
than the squared margin, simply take safety.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryDecision BinaryRegression Set

def decideAt (q : Target) (a b t : ℝ) (n : ℕ) (y : Fin n → Bool) :=
  if ambiguity a b t n ≤ load b n * noise b n then comparison q b t n y
  else choose (q.value (fit b n y) - t)

def takeSafe (a b t : ℝ) (n : ℕ) (y : Fin n → Bool) :=
  if t ≤ margin a b t n then 1 else decideAt .magnitude a b t n y

def signedRisk (t : ℝ) (n : ℕ) (r : (Fin n → Bool) → ℝ) (w : ℝ × ℝ) :=
  BinaryDecision.risk (law (predictor n w)) (w.1 - t) r

def safetyRisk (t : ℝ) (n : ℕ) (r : (Fin n → Bool) → ℝ) (w : ℝ × ℝ) :=
  BinaryDecision.risk (law (predictor n w)) (w.1 ^ 2 - t ^ 2) r

def safetyRate (a b t : ℝ) (n : ℕ) := t * min t (margin a b t n)

def decisionConst := max (Real.exp 12 / curvature ^ 2 + 2) (20 / separationConst ^ 2)

theorem decisionConst_pos : 0 < decisionConst :=
  lt_max_of_lt_left (by have := curvature_pos; positivity)

variable {n : ℕ} {a b t : ℝ} {w : ℝ × ℝ}

theorem deterministic (q : Target) (y : Fin n → Bool) :
    decideAt q a b t n y = 0 ∨ decideAt q a b t n y = 1 := by
  unfold decideAt
  split <;> exact choose_binary _

theorem safe_deterministic (y : Fin n → Bool) :
    takeSafe a b t n y = 0 ∨ takeSafe a b t n y = 1 := by
  unfold takeSafe
  split
  · exact Or.inr rfl
  · exact deterministic _ _

namespace Valid

variable (h : Valid b n)
include h

theorem regret_square (ha : 0 ≤ a) (hw : w ∈ band a b) (ht : t ∈ Icc 0 1) (q : Target) :
    (law (predictor n w)).expect
      (fun y => regret (q.value w.1 - t) (decideAt q a b t n y) ^ 2) ≤
      decisionConst * margin a b t n ^ 2 := by
  have hab := hw.2.1.trans hw.2.2
  have hp := h.noise_pos
  have he := h.ambiguity_nonneg hab ht.1
  by_cases hl : ambiguity a b t n ≤ load b n * noise b n
  · simp only [decideAt, ite_eq_left hl, margin, penalty, min_eq_left hl]
    refine (h.comparison_square ha hw ht q).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_left (Real.exp 12 / curvature ^ 2 + 2) _) (sq_nonneg _))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le (le_add_of_nonneg_right he) 2) (by positivity))
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ he (le_add_of_nonneg_left hp.le) 2) (by norm_num))
  have hu (y : Fin n → Bool) :
      regret (q.value w.1 - t) (decideAt q a b t n y) ^ 2 ≤ (fit b n y - w.1) ^ 2 := by
    rw [decideAt, ite_eq_right hl]
    have ht' := plugin (q.value w.1 - t) (q.value (fit b n y) - t)
    rw [sub_sub_sub_cancel_right] at ht'
    exact (pow_le_pow_left₀ (regret_nonneg _ (choose_mem _))
      (ht'.trans (q.contract _ _)) 2).trans_eq (sq_abs _)
  refine ((law _).expect_mono hu).trans ((h.fit_upper (band_mono ha hw)).trans ?_)
  rw [margin, penalty, min_eq_right (le_of_not_ge hl),
    show load b n ^ 2 / info b n = (load b n * noise b n) ^ 2 by
      rw [mul_pow, h.noise_sq, mul_one_div]]
  have hn := h.hp
  exact mul_le_mul (le_max_right _ _)
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hp.le) 2) (sq_nonneg _)
    decisionConst_pos.le

theorem signed_upper (ha : 0 ≤ a) (hw : w ∈ band a b) (ht : t ∈ Icc 0 1) :
    signedRisk t n (decideAt .signed a b t n) w ≤
      (1 + decisionConst) * margin a b t n :=
  (risk_bounds _ (deterministic _) (h.margin_pos (hw.2.1.trans hw.2.2) ht.1)
    (h.regret_square ha hw ht .signed)).1

theorem safety_upper (ha : 0 ≤ a) (hw : w ∈ band a b) (ht : t ∈ Icc 0 1) :
    safetyRisk t n (takeSafe a b t n) w ≤
      (2 + 3 * decisionConst) * safetyRate a b t n := by
  have hp := h.margin_pos (hw.2.1.trans hw.2.2) ht.1
  have hc := decisionConst_pos
  by_cases hl : t ≤ margin a b t n
  · simp only [safetyRisk, BinaryDecision.risk, takeSafe, ite_eq_left hl, ProbDist.expect_const,
      safetyRate, min_eq_left hl, regret, mul_one]
    have he : max (w.1 ^ 2 - t ^ 2) 0 ≤ w.1 ^ 2 :=
      max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
    linarith only [he, sq_nonneg t, mul_nonneg hc.le (sq_nonneg t)]
  have he := (risk_bounds _ (deterministic _) hp (h.regret_square ha hw ht .magnitude)).2
    (abs_nonneg _) ht.1
  simp only [Target.value, sq_abs] at he
  have heq : takeSafe a b t n = decideAt .magnitude a b t n :=
    funext fun _ => ite_eq_right hl
  rw [safetyRisk, heq, safetyRate, min_eq_right (le_of_not_ge hl)]
  have hl' := mul_le_mul_of_nonneg_right (le_of_not_ge hl) hp.le
  refine he.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hl' hc.le]

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
