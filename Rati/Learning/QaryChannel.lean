/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Minimax
import Rati.Learning.BinaryEntropy

/-!
# Symmetric observations on arbitrary finite alphabets

Return the correct symbol with probability 1 − p. Spread the
remaining probability equally over the other symbols. Under the
uniform prior this channel realizes equality in Fano's inequality.
-/

noncomputable section
namespace Rati.Learning.Qary
open Real Set

variable {A : Type} [Fintype A] [DecidableEq A] {p q b : ℝ} (m : 2 ≤ Fintype.card A)

private theorem row_sum (i : A) (a b : ℝ) :
    (∑ j, if j = i then a else b) = a + (Fintype.card A - 1 : ℝ) * b := by
  have h (j) : (if j = i then a else b) = (if j = i then a - b else 0) + b := by
    split <;> ring
  simp_rw [h,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul]
  ring

include m in
omit [DecidableEq A] in
theorem denom_pos : 0 < (Fintype.card A - 1 : ℝ) := by
  have h : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast m
  linarith

def symmetric (m : 2 ≤ Fintype.card A) (hp : p ∈ Icc (0 : ℝ) 1) : Channel A A ℝ where
  kernel i := {
    prob j := if j = i then 1 - p else p / (Fintype.card A - 1 : ℝ)
    nonneg := fun j => by
      split
      · exact sub_nonneg.mpr hp.2
      exact div_nonneg hp.1 (denom_pos m).le
    sum_eq_one := by
      rw [row_sum,mul_div_cancel₀ _ (denom_pos m).ne',sub_add_cancel] }

theorem entry (hp : p ∈ Icc (0 : ℝ) 1) (i j : A) :
    symmetric m hp i j = if j = i then 1 - p else p / (Fintype.card A - 1 : ℝ) := rfl

theorem distance (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (i : A) :
    tvDist (symmetric m hp i) (symmetric m hq i) = |p-q| := by
  let d := (Fintype.card A - 1 : ℝ)
  have k (j : A) : |symmetric m hp i j - symmetric m hq i j| =
      if j = i then |p-q| else |p-q| / d := by
    rw [entry,entry]
    split
    · rw [sub_sub_sub_cancel_left,abs_sub_comm]
    rw [← sub_div,abs_div,abs_of_pos (denom_pos m)]
  rw [tvDist]
  simp_rw [k]
  rw [row_sum,mul_div_cancel₀ _ (denom_pos m).ne']
  ring

variable [Nonempty A]

theorem marginal (hp : p ∈ Icc (0 : ℝ) 1) :
    (symmetric m hp).marginal ProbDist.uniform = ProbDist.uniform := by
  ext j
  have h (i : A) : symmetric m hp i j = symmetric m hp j i := by
    rw [entry,entry]
    exact if_congr eq_comm rfl rfl
  simp only [Channel.marginal_apply,ProbDist.uniform_apply,h,← Finset.mul_sum,
    ProbDist.sum_eq_one,mul_one]

omit [Nonempty A] in
theorem row_entropy (hp : p ∈ Icc (0 : ℝ) 1) (i : A) :
    entropy (symmetric m hp i) = qaryEntropy (Fintype.card A) p := by
  let d := (Fintype.card A - 1 : ℝ)
  have k (j : A) : negMulLog (symmetric m hp i j) =
      if j = i then negMulLog (1-p) else negMulLog (p / d) := by
    rw [entry]
    split <;> rfl
  rw [entropy]
  simp_rw [k]
  rw [row_sum,qaryEntropy,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  push_cast
  rcases hp.1.eq_or_lt with e|e
  · simp [← e]
  unfold negMulLog d
  rw [log_div e.ne' (denom_pos m).ne']
  have := denom_pos m
  field_simp
  ring

theorem information (hp : p ∈ Icc (0 : ℝ) 1) :
    mutualInfo ProbDist.uniform (symmetric m hp) =
      log (Fintype.card A) - qaryEntropy (Fintype.card A) p := by
  let u : ProbDist A ℝ := ProbDist.uniform
  have a (i j : A) : u i * symmetric m hp i j / u j = symmetric m hp i j := by
    have k : 0 < (Fintype.card A : ℝ) := by positivity
    simp only [u,ProbDist.uniform_apply,mul_div_cancel_left₀ _ (inv_pos.mpr k).ne']
  rw [mutualInfo,entropy_uniform]
  apply congrArg (log (Fintype.card A) - ·)
  change condEntropy u (symmetric m hp) = _
  have l : (symmetric m hp).marginal u = u := marginal m hp
  rw [condEntropy,l,← Finset.sum_neg_distrib]
  refine Eq.trans ?_ (u.expect_const (qaryEntropy (Fintype.card A) p))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← row_entropy m hp i]
  simp only [a,entropy,negMulLog,Finset.mul_sum,mul_assoc,neg_mul,mul_neg,Finset.sum_neg_distrib]

end Rati.Learning.Qary
