/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySilenceRows
import Rati.Condensation.ParityFlagRectangle

/-!
# Departures from the silent rectangle have a positive cost

The correction for the total mass uses the tangent at the *ideal*
mass. It cancels the first-order cost of the missing cells without an
additive approximation error.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

private theorem entropy_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    negMulLog x + (1 + log y)*(x-y) ≤ negMulLog y := by
  rcases hx.eq_or_lt with e | pos
  · rw [← e,negMulLog_zero,negMulLog]
    linarith only [hy]
  have a := sub_le_mul_log_div hx hy.le (fun _ => hy.ne')
  rw [log_div pos.ne' hy.ne'] at a
  unfold negMulLog
  linarith only [a]

private theorem stray_price (h : High n) (s : E.size + E.swap.size ≤ 0.14) :
    1 + log (1-E.ideal.mass) + 0.02 + log (1 + corr n) ≤
      2*log 2 - 3/4 * (1 + corr n) * (E.size + E.swap.size) := by
  have a := log_le_sub_one_of_pos (show 0 < 1-E.ideal.mass by linarith only [E.ideal_small,s])
  have b := mul_le_mul_of_nonneg_right h.bound (add_nonneg E.size_nonneg E.swap.size_nonneg)
  have c := mul_le_mul_of_nonneg_right h.bound (mul_nonneg E.size_nonneg E.swap.size_nonneg)
  have g := mul_le_mul_of_nonneg_right s (add_nonneg E.size_nonneg E.swap.size_nonneg)
  linarith only [a,b,c,g,ln_two.1,h.log_plus,E.ideal_lower,
    sq_nonneg (E.size-E.swap.size),s]

private theorem cell_price (h : High n) (s : E.size + E.swap.size ≤ 0.14) (w : I × J) :
    (1-E.union w)*log (E.ratio w) +
      (1 + log (1-E.ideal.mass) + 0.02)*(E.d w * (1-E.union w)) -
      1/2*((1-E.d w)*E.union w) ≤
    (1-E.d w)*log (E.ratio w) + E.rowCredit w + E.swap.rowCredit w.swap := by
  have p := E.stray_price h s
  have q := log_le_log (E.ratio_pos w) (E.ratio_mem w).2
  simp only [rowCredit,hidden,Prod.fst_swap,Prod.snd_swap,E.ratio_swap,
    show E.swap.d w.swap = E.d w by rfl,show E.swap.swap = E by rfl,union]
  rcases E.majority_binary w.1 with a | a <;> rcases E.swap.majority_binary w.2 with b | b <;>
    rcases E.binary w with c | c <;> norm_num [a,b,c] <;>
    linarith only [p,q,h.log_plus,ln_two.2]

private theorem total_price (h : High n) (s : E.size + E.swap.size ≤ 0.14) :
    contribution E.ideal.retained + 0.02 * E.stray +
      (1/2 + log (1-E.ideal.mass)) * E.erasure ≤ contribution E.retained := by
  have a := E.row_credit h (by linarith only [s,E.size_nonneg])
  have b := E.swap.row_credit h (show E.size ≤ 0.14 by linarith only [s,E.swap.size_nonneg])
  rw [ideal_swap,mean_swap] at b
  have c := E.P.expect_mono (E.cell_price h s)
  simp only [ProbDist.expect_add,ProbDist.expect_sub,ProbDist.expect_const_mul] at c
  have t := entropy_tangent (show 0 ≤ 1-E.mass from E.retained_total ▸
    Finset.sum_nonneg (fun _ _ => E.retained_nonneg _))
    (show 0 < 1-E.ideal.mass by linarith only [s,E.ideal_small])
  rw [show 1-E.mass-(1-E.ideal.mass) = E.erasure-E.stray by linarith only [E.mass_split]] at t
  rw [E.retained_entropy,E.ideal.retained_entropy]
  change E.P.expect (fun w => (1-E.union w) * log (E.ratio w)) + E.ideal.rowEntropy +
    E.ideal.swap.rowEntropy - negMulLog (1-E.ideal.mass) + _ + _ ≤ _
  unfold stray erasure at *
  linarith only [a,b,c,t]

/-- The larger of the two error coefficients matters. Only erasures
can make the singleton budgets cheaper. -/
theorem silence_penalty (h : High n) (s : E.size + E.swap.size ≤ 0.14) :
    Priority.joint n.p (2*E.size) (2*E.swap.size) + 0.02 * E.stray +
      (1/2 + log (1-(E.size + E.swap.size))) * E.erasure ≤ contribution E.retained := by
  apply le_trans _ (E.total_price h s)
  have l := log_le_log (sub_pos.mpr (s.trans_lt (by norm_num)))
    (sub_le_sub_left E.ideal_small 1)
  exact add_le_add (add_le_add_left
    (E.ideal_joint (by linarith only [s,E.swap.size_nonneg])
      (by linarith only [s,E.size_nonneg])) _)
    (mul_le_mul_of_nonneg_right (by linarith only [l]) E.erasure_nonneg)

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
