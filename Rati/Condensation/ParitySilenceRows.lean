/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagDisagreement
import Rati.Condensation.ParitySilenceChord

/-!
# Accounting for silence one row at a time

Use the exact unnormalized entropy formula for each of the actual
and rectangular events. The row and column errors are charged to cells,
so the log likelihood can be used on either axis as needed.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

/-- Row part of the entropy of the retained law, relative to its
original row marginal. -/
def rowEntropy := E.x.marginal.p.expect (fun i => negMulLog (1 - E.freq i))

theorem retained_entropy :
    contribution E.retained =
      E.P.expect (fun w => (1-E.d w) * log (E.ratio w)) +
        E.rowEntropy + E.swap.rowEntropy - negMulLog (1-E.mass) := by
  rw [exact_contribution E.retained E.retained_nonneg _ _ E.x.marginal.pos E.y.marginal.pos,
    E.retained_total]
  have a (i : I) : row E.retained i / E.x.marginal.p i = 1 - E.freq i := by
    rw [retained_row,mul_div_cancel_left₀ _ (E.x.marginal.pos i).ne']
  have b (j : J) : col E.retained j / E.y.marginal.p j = 1 - E.swap.freq j := by
    rw [retained_col,mul_div_cancel_left₀ _ (E.y.marginal.pos j).ne']
  simp only [a,b]
  congr 3
  apply Finset.sum_congr rfl
  intro w _
  change _ = E.P w * ((1-E.d w) * log (E.ratio w))
  rcases E.binary w with d | d
  · rw [retained,d,sub_zero,mul_one,one_mul,P_eq,
      mul_div_cancel_left₀ _ (mul_pos (E.x.marginal.pos _) (E.y.marginal.pos _)).ne']
  simp [retained,d]

namespace Observation
variable {E} (f : E.Observation)

def rowEntropy := E.x.marginal.p.expect (fun i => negMulLog (1 - f.freq i))

/-- Per-cell lower bound for the change in row entropy from the ideal
rectangle. A row flag claims the log likelihood of all silent cells in
the row. -/
def rowCredit (w : I × J) :=
  (log 2 - 3/4 * (1 + corr n) * E.swap.size) * (f.d w * (1 - E.union w)) -
    f.hidden w + E.majority w.1 * ((1-f.d w) * (1/2 - log (E.ratio w)))

theorem unflagged_diff (i : I) (a : E.majority i = 0) :
    f.freq i - E.chance i =
      (E.cond i).expect (fun j => f.d (i,j) * (1-E.union (i,j))) -
      (E.cond i).expect (fun j => f.hidden (i,j)) := by
  rw [freq,chance,← ProbDist.expect_sub,← ProbDist.expect_sub]
  apply congrArg (E.cond i).expect
  funext j
  simp only [union,hidden,a]
  ring

private theorem quiet_row (h : High n) (hy : E.swap.size ≤ 0.14)
    (i : I) (lo : f.freq i < 1 / 2) :
    negMulLog (1-E.ideal.freq i) + (E.cond i).expect (fun j => f.rowCredit (i,j)) ≤
      negMulLog (1-f.freq i) := by
  have a : E.majority i = 0 := (f.flag _).trans (ite_eq_right (not_le.mpr lo))
  have b := (E.chance_mem i).2
  have u : E.chance i ≤ 1/5 := b.trans (by
    linarith only [hy,mul_le_mul_of_nonneg_right h.bound E.swap.size_nonneg])
  have nn : 0 ≤ (E.cond i).expect (fun j => f.d (i,j) * (1-E.union (i,j))) :=
    mean_nonneg _ fun j => mul_nonneg (f.d_mem _).1 (sub_nonneg.mpr (E.ideal.d_mem _).2)
  have g := quiet_chord ⟨E.chance_nonneg i,u⟩ ⟨(f.freq_mem i).1,lo.le⟩ nn
    (mean_nonneg _ (fun j => f.hidden_nonneg (i,j))) (f.unflagged_diff i a)
  rw [ideal_miss]
  simp only [rowCredit,a,sub_zero,one_mul,zero_mul,add_zero,ProbDist.expect_sub,
    ProbDist.expect_const_mul]
  linarith only [g,mul_le_mul_of_nonneg_right b nn]

private theorem flagged_row (i : I) (hi : 1 / 2 ≤ f.freq i) :
    negMulLog (1-E.ideal.freq i) + (E.cond i).expect (fun j => f.rowCredit (i,j)) ≤
      negMulLog (1-f.freq i) := by
  have a : E.majority i = 1 := (f.flag _).trans (ite_eq_left hi)
  have e (j : J) : f.rowCredit (i,j) =
      (1-f.d (i,j))/2 - (1-f.d (i,j))*log (E.ratio (i,j)) := by
    simp only [rowCredit,union,hidden,a]
    ring
  let c := (E.cond i).expect (fun j => (1-f.d (i,j))*log (E.ratio (i,j)))
  have avg : (E.cond i).expect (fun j => 1-f.d (i,j)) = 1-f.freq i := by
    rw [ProbDist.expect_sub,ProbDist.expect_const]
    rfl
  have l : (1-f.freq i) * log (1 - corr n) ≤ c := by
    rw [← avg,← ProbDist.expect_mul_const]
    exact (E.cond i).expect_mono (fun j => mul_le_mul_of_nonneg_left
      (log_le_log (sub_pos.mpr (corr_lt n)) (E.ratio_mem _).1) (sub_nonneg.mpr (f.d_mem _).2))
  have u : information n - f.freq i * log (1 + corr n) ≤ c := by
    rw [← cond_info E i,freq,← ProbDist.expect_mul_const,← ProbDist.expect_sub]
    apply ProbDist.expect_mono
    intro j
    linarith only [mul_le_mul_of_nonneg_left
      (log_le_log (E.ratio_pos (i,j)) (E.ratio_mem _).2) (f.d_mem (i,j)).1]
  rw [ideal_miss]
  simp only [e,a,sub_self,zero_mul,negMulLog_zero,zero_add,ProbDist.expect_sub,
    div_eq_mul_inv,ProbDist.expect_mul_const,avg]
  have g := flagged_chord ⟨sub_nonneg.mpr (f.freq_mem i).2,by linarith only [hi]⟩
    l (by rw [sub_sub_cancel]; exact u)
  unfold c at g
  linarith only [g]

theorem row_credit (h : High n) (hy : E.swap.size ≤ 0.14) :
    E.ideal.rowEntropy + E.P.expect f.rowCredit ≤ f.rowEntropy := by
  rw [mean_row]
  change E.x.marginal.p.expect (fun i => negMulLog (1-E.ideal.freq i)) + _ ≤ _
  rw [← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro i
  rcases lt_or_ge (f.freq i) (1/2) with a | a
  · exact f.quiet_row h hy i a
  exact f.flagged_row i a

end Observation

def rowCredit := E.observed.rowCredit

theorem unflagged_diff (i : I) (a : E.majority i = 0) :
    E.freq i - E.chance i =
      (E.cond i).expect (fun j => E.d (i,j) * (1-E.union (i,j))) -
      (E.cond i).expect (fun j => E.hidden (i,j)) := E.observed.unflagged_diff i a

theorem row_credit (h : High n) (hy : E.swap.size ≤ 0.14) :
    E.ideal.rowEntropy + E.P.expect E.rowCredit ≤ E.rowEntropy :=
  E.observed.row_credit h hy

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
