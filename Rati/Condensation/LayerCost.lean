/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LayerSum
import Rati.Condensation.ViewSampleCost

/-!
# A stage costs at most an affine function of the log density ceiling
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r N M : ℕ} {U I B C x : ℝ}

private theorem sample_more (d : ℕ) (p : 0 < d) {a e u : ℝ}
    (h : 0 < e) (l : 1 ≤ u) (b : 0 < a) (w : a ≤ u * e) :
    Cover.sampleCost d e ≤ Cover.sampleCost d a + 2 * log u := by
  have g := zero_lt_one.trans_le l
  let y := 8 * (1 + log (2 * (d:ℝ)))
  have t : 1 ≤ (d:ℝ) := by exact_mod_cast p
  have k : 0 ≤ log (2 * (d:ℝ)) := log_nonneg (by linarith only [t])
  have m : 0 ≤ y := by unfold y; positivity
  change log (1 + y / e ^ 2) ≤ log (1 + y / a ^ 2) + _
  rw [← show log (u ^ 2) = 2 * log u by rw [log_pow]; norm_num,← log_mul (by positivity)
    (by positivity),add_mul,one_mul]
  apply log_le_log (by positivity)
  refine add_le_add (one_le_pow₀ l) ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc y (u ^ 2)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ b.le w 2).trans_eq (mul_pow _ _ _)) m

def tableFactor (N : ℕ) (C : ℝ) := log (sampleConstant N) + 11 + 4 * log C

theorem tableFactor_pos (N : ℕ) (c : 1 ≤ C) : 0 ≤ tableFactor N C := by
  unfold tableFactor
  linarith only [log_nonneg (sampleConstant_one N),log_nonneg c]

theorem Scale.sample_layer (s : Scale n r x) (c : 1 ≤ C) (m : 0 < N) (h : 1 ≤ U) :
    Cover.sampleCost (N ^ n) (accuracy r n C U) ≤
      tableFactor N C * (n * modulus x) + 2 * log 16 + 4 * log U := by
  have l := zero_lt_one.trans_le (lift_one (r := r) (n := n) c)
  have v := tolerance_pos h
  have e : 0 < accuracy r n C U := div_pos v l
  have b : 0 < precision r n C x := div_pos (half_pos s.mem.1) l
  have g : 1 ≤ 1 / tolerance U := by
    rw [one_le_div v,tolerance,div_le_one (by linarith only [h])]
    linarith only [h,(allowance_spec h).2.1]
  have w : precision r n C x ≤ 1 / tolerance U * accuracy r n C U := by
    rw [accuracy,← mul_div_assoc,div_mul_cancel₀ _ v.ne',precision]
    exact div_le_div_of_nonneg_right (by linarith only [s.le_one]) l.le
  have a := sample_more _ (pow_pos m n) e g b w
  rw [one_div,log_inv,tolerance_log h] at a
  unfold tableFactor
  linarith only [a,s.sample_le c m]

def firstCost (N n : ℕ) (I B C x : ℝ) :=
  log 2 + n * I + (1 + 2 * B ^ 2) * level C 1 * (n * √x) +
    tableFactor N C * (n * modulus x) + 2 * log 16

def costStep (n : ℕ) (B x : ℝ) := 2 * (1 + 2 * B ^ 2) * (n * √x) + 4

theorem Scale.first_nonneg (s : Scale n r x) (c : 1 ≤ C) (j : 0 ≤ I) :
    0 ≤ firstCost N n I B C x := by
  have a := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have b := log_nonneg (show (1:ℝ) ≤ 16 by norm_num)
  have d := tableFactor_pos N c
  have y := zero_le_one.trans s.one
  have m := zero_le_two.trans (level_two c le_rfl)
  unfold firstCost
  positivity

theorem Scale.stage_le (s : Scale n r x) (c : 1 ≤ C) (m : 0 < N) (i : 0 ≤ I) (h : 1 ≤ U) :
    stageCost N n r C U (threshold n I B C x U) ≤
      firstCost N n I B C x + costStep n B x * log U := by
  let a := (n:ℝ) * (I + deviation B (level C U * √x))
  have g : 0 ≤ a := by
    have l := zero_le_two.trans (level_two c h)
    unfold a deviation
    positivity
  have e : log (exp a + 1) ≤ log 2 + a := by
    nth_rw 2 [← log_exp a]
    rw [← log_mul two_ne_zero (exp_pos _).ne']
    exact log_le_log (by positivity) (by linarith only [one_le_exp g])
  have w := s.sample_layer c m h
  unfold stageCost threshold firstCost costStep
  unfold a deviation level at e
  simp only [deviation,level,log_one]
  linarith only [e,w]

end Rati.Condensation.Law.Marginal
