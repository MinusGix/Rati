/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPayments
import Rati.Condensation.ParityRareStability

/-!
# A two-variable lower bound for arbitrary parity tables

Replace all rare labels by their union for singleton costs and keep
the conditional mutual information of the frequent label. The cost
dominates a linear combination of the two flag probabilities minus
a correction for their overlap. Only two possible densities enter.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

open Cells

/-- The joint cost can pay for two unmarked reports, a marked
report on either side, or an overlap at a bounded price. -/
structure Cover (p K U : ℝ) (A B : Side) : Prop where
  base : K + log (2 * (1 - p)) ≤ A.base + B.base
  nonneg : 0 ≤ U
  off : 2 * p * (K + log (2 * p) + A.off + B.off) ≤ U
  on : 2 * (1 - p) * (K + log (2 * (1 - p)) + A.on + B.on) ≤ U

variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)
    {θ K U : ℝ} {A B : Side}

theorem credit_swap (A : Side) (w : I × J) : credit E.swap A w.swap = credit E A w := by
  simp [credit,RareEvent.swap,eq_comm]

theorem overlap (h : Cover n.p K U A B) (w : I × J) :
    E.d w * (K + log (E.ratio w) + credit E A w + credit E B w) ≤ U / E.ratio w := by
  rcases E.binary w with d|d
  · rw [d,zero_mul]
    exact div_nonneg h.nonneg (E.ratio_pos _).le
  rw [d,one_mul,le_div_iff₀ (E.ratio_pos _),mul_comm]
  by_cases e : E.x.bit w.1 = E.y.bit w.2
  · have r : E.ratio w = 2 * (1 - n.p) := by simp [RareEvent.ratio,cell,e]; ring
    simp only [r,credit,e,↓reduceIte]
    exact h.on
  have r : E.ratio w = 2 * n.p := by simp [RareEvent.ratio,cell,e]; ring
  simp only [r,credit,e,↓reduceIte]
  exact h.off

def correction (θ U : ℝ) (w : I × J) :=
  mark E θ w.1 * mark E.swap θ w.2 * (U / E.ratio w)

theorem cell_price (h : Cover n.p K U A B) (θ : ℝ) (w : I × J) :
    log (E.ratio w) + K * E.d w - correction E θ U w ≤
      (1 - E.d w) * log (E.ratio w) + paid E θ K A B w + paid E.swap θ K B A w.swap := by
  have l : K + log (E.ratio w) ≤ A.base + B.base := by
    apply le_trans _ h.base
    apply add_le_add le_rfl
    exact log_le_log (E.ratio_pos _) ((E.ratio_mem _).2.trans (by unfold corr; linarith))
  have a := mul_le_mul_of_nonneg_left l (E.d_mem w).1
  have b := overlap E h w
  simp only [paid,correction,mark,credit_swap,RareEvent.ratio_swap,Prod.fst_swap,Prod.snd_swap,
    show E.swap.d w.swap = E.d w by rfl,show E.swap.swap = E by rfl]
  split_ifs <;> linarith only [a,b]

theorem mean_correction (θ U : ℝ) :
    E.P.expect (correction E θ U) = width E θ * width E.swap θ * U := by
  rw [ProbDist.expect,Fintype.sum_prod_type,width,width,ProbDist.expect,ProbDist.expect,
    Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [RareEvent.P_eq,correction]
  have r := E.ratio_pos (i,j)
  rw [show E.swap.x = E.y from rfl]
  field_simp

theorem total_payment (θ : ℝ) (h : Cover n.p K U A B) :
    information n + K * E.mass - width E θ * width E.swap θ * U ≤
    E.P.expect (fun w => (1 - E.d w) * log (E.ratio w)) +
      E.P.expect (paid E θ K A B) + E.swap.P.expect (paid E.swap θ K B A) := by
  have a := E.P.expect_mono (cell_price E h θ)
  rw [ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const_mul,E.mean_info,
    mean_correction,ProbDist.expect_add,ProbDist.expect_add] at a
  rw [RareEvent.mean_swap]
  exact a

/-- Tangent to the negative entropy of the silent mass, with a
nonnegative multiplier for the upper bound on exceptional mass. -/
theorem silent_bound {m cap M k μ : ℝ} (mass : m ≤ cap) (le : cap ≤ 1) (pos : 0 < M)
    (tangent : k ≤ 1 + log M) (price : 0 ≤ μ) :
    k - M - μ * cap ≤ (k - μ) * m - negMulLog (1 - m) := by
  have a : 0 ≤ 1 - m := sub_nonneg.mpr (mass.trans le)
  have h : (1 + log M) * (1 - m) - M ≤ -negMulLog (1 - m) := by
    rcases a.eq_or_lt with e|lt
    · rw [← e,negMulLog_zero]
      linarith only [pos]
    have b := sub_le_mul_log_div lt.le pos.le (fun _ => pos.ne')
    rw [log_div lt.ne' pos.ne'] at b
    unfold negMulLog
    linarith only [b]
  linarith only [h,mul_le_mul_of_nonneg_right tangent a,mul_le_mul_of_nonneg_left mass price]

/-- A lower bound using only two marginal flag masses and a
certificate of scalar inequalities. All alphabets are arbitrary. -/
theorem dual {D : ℝ} (ht : θ ∈ Icc n.p (1 - n.p))
    (s : D ≤ K * E.mass - negMulLog (1 - E.mass))
    (rows : Ready n.p θ K (width E.swap θ) A B)
    (cols : Ready n.p θ K (width E θ) B A)
    (h : Cover n.p K U A B) :
    information n + D + width E θ * A.lower + width E.swap θ * B.lower -
      width E θ * width E.swap θ * U ≤
    contribution E.retained + A.rate * E.singleton + B.rate * E.swap.singleton := by
  rw [RareEvent.retained_entropy]
  have c := axis_payment E.swap ht cols
  change width E.swap θ * B.lower + E.swap.P.expect (paid E.swap θ K B A) ≤
    E.swap.rowEntropy + B.rate * E.swap.singleton at c
  linarith only [s,total_payment E θ h,axis_payment E ht rows,c]

/-- The inequality that every cheap table must pass. -/
theorem necessary {D t : ℝ} (ht : θ ∈ Icc n.p (1 - n.p))
    (s : D ≤ K * E.mass - negMulLog (1 - E.mass))
    (rows : Ready n.p θ K (width E.swap θ) A B)
    (cols : Ready n.p θ K (width E θ) B A)
    (h : Cover n.p K U A B) (a : E.singleton ≤ t) (b : E.swap.singleton ≤ t)
    (c : contribution E.retained ≤ t) :
    information n + D + width E θ * A.lower + width E.swap θ * B.lower -
      width E θ * width E.swap θ * U ≤ (1 + A.rate + B.rate) * t := by
  linarith only [dual E ht s rows cols h,c,mul_le_mul_of_nonneg_left a rows.rate,
    mul_le_mul_of_nonneg_left b cols.rate]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
