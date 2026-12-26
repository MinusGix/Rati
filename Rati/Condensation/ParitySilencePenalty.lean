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

namespace Observation
variable {E} (f : E.Observation)

/-- Silence's contribution after separating the conditional entropy
of the label in each cell. -/
def silence :=
  E.P.expect (fun w => (1-f.d w) * log (E.ratio w)) +
    f.rowEntropy + f.swap.rowEntropy - negMulLog (1-f.mass)

private theorem cell_price (h : High n) (s : E.size + E.swap.size ≤ 0.14) (w : I × J) :
    (1-E.union w)*log (E.ratio w) +
      (1 + log (1-E.ideal.mass) + 0.02)*(f.d w * (1-E.union w)) -
      1/2*((1-f.d w)*E.union w) ≤
    (1-f.d w)*log (E.ratio w) + f.rowCredit w + f.swap.rowCredit w.swap := by
  have p := E.stray_price h s
  have q := log_le_log (E.ratio_pos w) (E.ratio_mem w).2
  simp only [rowCredit,hidden,Prod.fst_swap,Prod.snd_swap,E.ratio_swap,
    show f.swap.d w.swap = f.d w by rfl,show E.swap.swap = E by rfl,union]
  rcases E.majority_binary w.1 with a | a <;> rcases E.swap.majority_binary w.2 with b | b <;>
    norm_num [a,b] <;>
    linarith only [mul_le_mul_of_nonneg_left p (f.d_mem w).1,
      mul_le_mul_of_nonneg_left q (f.d_mem w).1,
      mul_le_mul_of_nonneg_left (show log (E.ratio w) ≤ 1 by
        linarith only [q,h.log_plus,ln_two.2]) (sub_nonneg.mpr (f.d_mem w).2),
      (f.d_mem w).2]

private theorem total_price (h : High n) (s : E.size + E.swap.size ≤ 0.14) :
    contribution E.ideal.retained + 0.02 * f.stray +
      (1/2 + log (1-E.ideal.mass)) * f.erasure ≤ f.silence := by
  have a := f.row_credit h (by linarith only [s,E.size_nonneg])
  have b := f.swap.row_credit h (show E.size ≤ 0.14 by linarith only [s,E.swap.size_nonneg])
  rw [ideal_swap,mean_swap] at b
  have c := E.P.expect_mono (f.cell_price h s)
  simp only [ProbDist.expect_add,ProbDist.expect_sub,ProbDist.expect_const_mul] at c
  have t := entropy_tangent (show 0 ≤ 1-f.mass from sub_nonneg.mpr
    ((E.P.expect_mono (fun w => (f.d_mem w).2)).trans_eq (E.P.expect_const 1)))
    (show 0 < 1-E.ideal.mass by linarith only [s,E.ideal_small])
  rw [show 1-f.mass-(1-E.ideal.mass) = f.erasure-f.stray by linarith only [f.mass_split]] at t
  rw [silence,E.ideal.retained_entropy]
  change E.P.expect (fun w => (1-E.union w) * log (E.ratio w)) + E.ideal.rowEntropy +
    E.ideal.swap.rowEntropy - negMulLog (1-E.ideal.mass) + _ + _ ≤ _
  unfold stray erasure at *
  linarith only [a,b,c,t]

/-- The larger of the two error coefficients matters. Only erasures
can make the singleton budgets cheaper. -/
theorem silence_penalty (h : High n) (s : E.size + E.swap.size ≤ 0.14) :
    Priority.joint n.p (2*E.size) (2*E.swap.size) + 0.02 * f.stray +
      (1/2 + log (1-(E.size + E.swap.size))) * f.erasure ≤ f.silence := by
  apply le_trans _ (f.total_price h s)
  have l := log_le_log (sub_pos.mpr (s.trans_lt (by norm_num)))
    (sub_le_sub_left E.ideal_small 1)
  exact add_le_add (add_le_add_left
    (E.ideal_joint (by linarith only [s,E.swap.size_nonneg])
      (by linarith only [s,E.size_nonneg])) _)
    (mul_le_mul_of_nonneg_right (by linarith only [l]) f.erasure_nonneg)

end Observation

/-- The larger of the two error coefficients matters. Only erasures
can make the singleton budgets cheaper. -/
theorem silence_penalty (h : High n) (s : E.size + E.swap.size ≤ 0.14) :
    Priority.joint n.p (2*E.size) (2*E.swap.size) + 0.02 * E.stray +
      (1/2 + log (1-(E.size + E.swap.size))) * E.erasure ≤ contribution E.retained := by
  rw [retained_entropy]
  exact E.observed.silence_penalty h s

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
