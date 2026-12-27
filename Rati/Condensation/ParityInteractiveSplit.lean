/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueCosts

/-!
# The exact price of splitting a mark across two turns
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Alternating
open Real Set Priority Local Parallel TwoReader

/-- Entropy of the distinction between the first and third marks,
weighted by their total probability. -/
def splitCost (a b : ℝ) := negMulLog a + negMulLog b - negMulLog (a+b)

theorem split_scale (t a b : ℝ) : splitCost (t*a) (t*b) = t * splitCost a b := by
  rw [splitCost,← mul_add,negMulLog_mul,negMulLog_mul,negMulLog_mul,splitCost]
  ring

theorem split_bit (t x : ℝ) :
    negMulLog (t*x) + negMulLog (t*(1-x)) = negMulLog t + t * binEntropy x := by
  rw [negMulLog_mul,negMulLog_mul,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

theorem split_eq {a b : ℝ} (h : a + b ≠ 0) :
    splitCost a b = (a+b) * binEntropy (a / (a+b)) := by
  have e := split_bit (a+b) (a / (a+b))
  rw [mul_one_sub,mul_div_cancel₀ _ h,add_sub_cancel_left] at e
  unfold splitCost
  linarith only [e]

/-- Compared with letting the second sender start, the first
sender pays less for the reply. The other singleton pays for the
extra split on a miss and the first mark even on a hit. -/
def surcharge (p a c b : ℝ) :=
  ((1-(1-p)*c)*splitCost a b + c * binEntropy ((1-p)*a)) / 2

def totalH (p a c b : ℝ) :=
  let m := second p a c
  let l := second p c b
  negMulLog (a/2) + negMulLog m + negMulLog l + negMulLog (1-a/2-m-l)

/-- The increase in transcript entropy exactly offsets the change
of the two singleton costs. The silent rectangle is unchanged. -/
theorem cancellation (p a c b : ℝ) :
    log 2 - binEntropy p + Priority.left p a c +
      (Priority.left p c (a+b) + surcharge p a c b) - totalH p a c b =
      joint p c (a+b) := by
  have e := split_bit (a/2) ((1-p)*c)
  have f := split_bit (c/2) ((1-p)*a)
  have k := split_scale ((1-(1-p)*c)/2) a b
  rw [show a/2*((1-p)*c) = c/2*((1-p)*a) by ring,
    show a/2*(1-(1-p)*c) = (1-(1-p)*c)/2*a by ring] at e
  rw [show c/2*(1-(1-p)*a) = second p a c by unfold second; ring] at f
  rw [splitCost,← mul_add,show (1-(1-p)*c)/2*b = second p c b by unfold second; ring,
    show (1-(1-p)*c)/2*(a+b) = second p c (a+b) by unfold second; ring] at k
  unfold joint entropy Priority.left side surcharge totalH
  dsimp only
  rw [show 1-a/2-second p a c-second p c b =
    1-c/2-second p c (a+b) by unfold second; ring]
  linarith only [e,f,k]

end Rati.Condensation.NoisyParity.Masks.Interactive.Alternating
