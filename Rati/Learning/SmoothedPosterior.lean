/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PosteriorGain
import Rati.Learning.BinaryEntropy

/-! # Smoothing the posterior for bounded log scores

Replace a reported state with a uniformly chosen different state
with probability ε. This keeps the score bounded and costs at most
−log(1 − ε) in expected log score. The range and the cost together
give the sharp q-ary entropy continuity bound.
-/

noncomputable section
namespace Rati.Learning.Channel
open Real (log)

variable {Θ X Y Z A : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {G : Channel Y Z ℝ}
  {p q : ProbDist Y ℝ} {π : ProbDist Θ ℝ}
open Set
variable {ρ : ProbDist Θ ℝ} {ε : ℝ} {H : Channel Θ Y ℝ}

theorem logScore_expect (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (D : Channel Y Θ ℝ) :
    logScore π K D = (K.joint π).expect (fun a => log (D a.2 a.1)) := by
  rw [ProbDist.expect, Fintype.sum_prod_type]
  rfl

theorem logScore_bayes (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) {D : Channel Y Θ ℝ}
    (hd : CoversPosterior π K D) : logScore π K D ≤ -condEntropy π K := by
  classical
  have h := logScore_le (G := Channel.id) (K := K) (D := D) (π := π)
    (by rwa [Channel.id_comp])
  rwa [Channel.id_comp] at h

theorem logScore_lower (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) {D : Channel Y Θ ℝ}
    {a : ℝ} (ha : 0 < a) (hd : ∀ y θ, a * K.reversal π y θ ≤ D y θ) :
    log a - condEntropy π K ≤ logScore π K D := by
  have he : log a - condEntropy π K = (K.joint π).expect (fun _ => log a) +
      logScore π K (K.reversal π) := by
    rw [ProbDist.expect_const, reversal_logScore, sub_eq_add_neg]
  rw [he, logScore_expect, logScore_expect]
  simp only [ProbDist.expect, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : K.joint π x = 0
  · rw [hx, zero_mul, zero_mul]
  have hp := covers_reversal π K x.1 x.2 hx
  have hu := ((K.reversal π x.2).nonneg x.1).lt_of_ne (Ne.symm hp)
  rw [← Real.log_mul ha.ne' hp]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos ha hu) (hd x.2 x.1))
    ((K.joint π).nonneg x)

theorem logScore_stability (K H : Channel Θ Y ℝ) (π ρ : ProbDist Θ ℝ)
    {D : Channel Y Θ ℝ} {a b : ℝ} (ha : 0 < a)
    (hd : ∀ y θ, D y θ ∈ Icc a b) :
    |logScore π K D - logScore ρ H D| ≤
      (log b - log a) * tvDist (K.joint π) (H.joint ρ) := by
  rw [logScore_expect, logScore_expect]
  exact abs_expect_sub_le_tvDist_of_bounds _ _ _
    (fun x => Real.log_le_log ha (hd x.2 x.1).1)
    (fun x => Real.log_le_log (ha.trans_le (hd x.2 x.1).1) (hd x.2 x.1).2)

variable (m : 2 ≤ Fintype.card Θ)
  (he : ε ∈ Icc (0 : ℝ) (1 - 1 / (Fintype.card Θ : ℝ)))

include m he in
theorem smoothing_bounds :
    let a := ε / (Fintype.card Θ - 1 : ℝ)
    0 ≤ a ∧ a ≤ 1 - ε ∧ 0 < 1 - ε := by
  have hn : (2 : ℝ) ≤ Fintype.card Θ := by exact_mod_cast m
  have hc : 0 < (Fintype.card Θ : ℝ) := by linarith
  have hd : 0 < (Fintype.card Θ - 1 : ℝ) := by linarith
  have h := (le_sub_comm.mp he.2)
  refine ⟨div_nonneg he.1 hd.le, (div_le_iff₀ hd).mpr ?_,
    (div_pos one_pos hc).trans_le h⟩
  linarith only [(div_le_iff₀ hc).mp h]

/-- Push a distribution through q-ary symmetric noise. -/
def smooth (p : ProbDist Θ ℝ) (m : 2 ≤ Fintype.card Θ)
    (he : ε ∈ Icc (0 : ℝ) (1 - 1 / (Fintype.card Θ : ℝ))) : ProbDist Θ ℝ where
  prob θ := ε / (Fintype.card Θ - 1 : ℝ) +
    (1 - ε - ε / (Fintype.card Θ - 1 : ℝ)) * p θ
  nonneg θ := add_nonneg (smoothing_bounds m he).1
    (mul_nonneg (sub_nonneg.mpr (smoothing_bounds m he).2.1) (p.nonneg _))
  sum_eq_one := by
    have hn : (2 : ℝ) ≤ Fintype.card Θ := by exact_mod_cast m
    have hd : 0 < (Fintype.card Θ - 1 : ℝ) := by linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, p.sum_eq_one, mul_one]
    linarith only [mul_div_cancel₀ ε hd.ne']

theorem smooth_bounds (p : ProbDist Θ ℝ) (θ : Θ) :
    smooth p m he θ ∈ Icc (ε / (Fintype.card Θ - 1 : ℝ)) (1 - ε) ∧
      (1 - ε) * p θ ≤ smooth p m he θ := by
  have h := smoothing_bounds m he
  let a := ε / (Fintype.card Θ - 1 : ℝ)
  change a + (1 - ε - a) * p θ ∈ Icc a (1 - ε) ∧
    (1 - ε) * p θ ≤ a + (1 - ε - a) * p θ
  have hp : 0 ≤ 1 - ε - a := sub_nonneg.mpr h.2.1
  refine ⟨⟨le_add_of_nonneg_right (mul_nonneg hp (p.nonneg θ)), ?_⟩, ?_⟩
  · linarith only [mul_le_of_le_one_right hp (p.le_one θ)]
  have ha : 0 ≤ a := h.1
  linarith only [mul_le_of_le_one_right ha (p.le_one θ)]

end Rati.Learning.Channel
