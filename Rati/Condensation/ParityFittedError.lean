/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFittedLaw
import Rati.Condensation.DecisionRows

/-!
# Exact error of the trial at each disagreement count

Both readers have the same error on any specified input pair.
Averaging the two kinds of input gives the target even when the
empirical disagreement rate exceeds one half.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Fitted
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Distortion

def bitLoss (i : Bool) (a b : BitPair) := miss (read i a) (read i b)

def atPair (a : BitPair) (x y : ℝ) := if a.1 = a.2 then x else y

namespace Fit

variable {u t : ℝ} (g : Fit u t)

def same := ((1-g.r)*t*t + g.r*t*(1-t)) / (1-cap u)
def diff := (g.r*t*t + (1-g.r)*t*(1-t)) / cap u

theorem error (a : BitPair) (i : Bool) :
    (g.row a).p.expect (bitLoss i a) = atPair a g.same g.diff := by
  have hp := g.hq.1.ne'
  have hn := (sub_pos.mpr g.hq.2).ne'
  obtain ⟨j,k⟩ := a
  cases i <;> cases j <;> cases k <;>
    norm_num [row,weight,atPair,bitLoss,miss,read,BitPair,Fintype.sum_prod_type,expect,
      Distortion.prior,blur,same,diff] <;> field_simp <;> ring

theorem weighted : (1-u)*g.same + u*g.diff = t := by
  unfold same diff
  have hp := g.hq.1.ne'
  have hn := (sub_pos.mpr g.hq.2).ne'
  rcases g.clipped with h|⟨h,e⟩
  · rw [h] at hp hn ⊢
    rw [mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hp]
    ring
  rw [h,e]
  ring

theorem blur_score (b a : Bool) :
    log (blur t b a) = log (1-t) + (log t-log (1-t)) * miss a b := by
  by_cases h : a = b
  · simp [blur,miss,h]
  simp [blur,miss,h,Ne.symm h]

theorem ratio (a b : BitPair) :
    log ((g.row a).p b) - log (g.guess.p b) =
      -log (Distortion.prior (cap u) a) + 2 * log (1-t) +
        (log t-log (1-t)) * (bitLoss false a b + bitLoss true a b) := by
  change log (g.weight a b) - log (Distortion.prior g.r b) = _
  have h₁ := g.blur_pos b.1 a.1
  have h₂ := g.blur_pos b.2 a.2
  have hr := prior_pos g.hr b
  rw [weight,log_div (mul_pos (mul_pos hr h₁) h₂).ne' (prior_pos g.hq a).ne',
    log_mul (mul_pos hr h₁).ne' h₂.ne',log_mul hr.ne' h₁.ne',blur_score,blur_score]
  simp only [bitLoss,read,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem charge (a : BitPair) :
    klDiv (g.row a).p g.guess.p =
      -log (Distortion.prior (cap u) a) + 2 * log (1-t) +
        (log t-log (1-t)) * (atPair a g.same g.diff + atPair a g.same g.diff) := by
  rw [kl_as_cost]
  simp_rw [ratio]
  rw [expect_add,expect_const,expect_const_mul,expect_add,error,error]

end Fit

end Rati.Condensation.NoisyParity.Words.Fitted
