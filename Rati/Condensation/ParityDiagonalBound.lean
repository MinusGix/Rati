/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySilence

/-!
# Bounding residual information by the two diagonal entries

In a positively associated binary table, the off-diagonal terms
in the log-likelihood formula are nonpositive. Bounding the two
remaining terms by ignoring the off-diagonals gives an upper bound
that is exact for a noiseless pair.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

variable {a b c d t : ℝ}

private theorem on_diag (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (e : t = a + c + (b + d)) :
    a * (log a + log t - log (a + b) - log (a + c)) ≤ a * (log (a + d) - log a) := by
  subst t
  apply mul_le_mul_of_nonneg_left _ ha.le
  have k : a * a * (a + c + (b + d)) ≤ (a + d) * (a + b) * (a + c) := by
    linarith only [show 0 ≤ a * d * (b + c) + (a + d) * b * c by positivity]
  have q := log_le_log (by positivity) k
  rw [log_mul (by positivity) (by positivity),log_mul ha.ne' ha.ne',
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at q
  linarith only [q]

private theorem off_diag (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (det : a * d ≤ b * c) (e : t = a + c + (b + d)) :
    a * (log a + log t - log (a + b) - log (a + c)) ≤ 0 := by
  subst t
  have k : a * (a + c + (b + d)) ≤ (a + b) * (a + c) := by linarith only [det]
  have q := log_le_log (by positivity) k
  rw [log_mul ha.ne' (by positivity),log_mul (by positivity) (by positivity)] at q
  exact mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith only [q])

/-- A two-by-two information bound, with unnormalized masses. -/
theorem diagonal_bound (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (det : b * c ≤ a * d) :
    pairEntropy (a + c) (b + d) - pairEntropy a b - pairEntropy c d ≤ pairEntropy a d := by
  let t := a + c + (b + d)
  have l := on_diag ha hb hc hd (t := t) rfl
  have r := on_diag hd hc hb ha (t := t) (by unfold t; ring)
  have u := off_diag hb ha hd hc det (t := t) (by unfold t; ring)
  have v := off_diag hc hd ha hb (by linarith only [det]) (t := t) (by unfold t; ring)
  rw [add_comm d c,add_comm d b,add_comm d a] at r
  rw [add_comm b a] at u
  rw [add_comm c a] at v
  unfold pairEntropy
  simp only [negMulLog]
  unfold t at l r u v
  linarith only [l,r,u,v]

/-- On the silent rectangle only the residual fractions of the two
marked bits are needed in the bound. -/
theorem joint_diagonal_bound (n : Noise) {q r : ℝ} (h : q < 1) (k : r < 1) :
    2 * joint n.p q r ≤ (1 - n.p) * pairEntropy 1 ((1 - q) * (1 - r)) := by
  have p := n.pos
  have s : 0 < 1 - n.p := by linarith [n.small]
  have x := sub_pos.mpr h
  have y := sub_pos.mpr k
  have det : n.p * (1 - r) * ((1 - q) * n.p) ≤ (1 - n.p) * ((1 - q) * ((1 - n.p) * (1 - r))) := by
    linarith only [mul_nonneg (mul_pos x y).le (by linarith [n.small] : 0 ≤ 1 - 2 * n.p)]
  rw [joint_silence,rowGap,← scale_pair _ _ (1 - q),← scale_pair _ _ (1 - n.p),mul_one,
    show (1 - n.p) * ((1 - q) * (1 - r)) = (1 - q) * ((1 - n.p) * (1 - r)) by ring]
  exact diagonal_bound s (mul_pos p y) (mul_pos x p) (by positivity) det

end Rati.Condensation.NoisyParity.Masks.Priority
