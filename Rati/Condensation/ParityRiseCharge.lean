/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPoint

/-!
# Conditional surprise on agreements

Count marked and unmarked announcements separately. A single multiplier
per row pays both prices, even when all the marked columns agree with
the row's bit.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Rise
open Real Set Weak Weak.FlagBound Rati.Learning

/-- On an agreement in a quiet row, pay a for a rare outcome in
an unmarked column and b in a marked column. The marked columns
occupy at most a fraction z of agreements in any one row. -/
structure Rates (θ z g a b : ℝ) : Prop where
  size : z ∈ Icc (0 : ℝ) 1
  nonneg : 0 ≤ g
  plain : a ≤ g * -log θ
  mix : (1-z)*a + z*b ≤ g * -log θ
  binary : z*b ≤ g * binEntropy z

variable {θ z g a b d : ℝ}

private theorem binary_charge (hz : z ∈ Icc (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1) :
    binEntropy z ≤ z * -log d + (1-z) * -log (1-d) := by
  have x (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) : negMulLog u ≤ u * -log v + (v-u) := by
    rcases hu.eq_or_lt with e|pos
    · simpa [← e] using hv.le
    have h := sub_le_mul_log_div hu hv.le (fun _ => hv.ne')
    rw [log_div pos.ne' hv.ne'] at h
    unfold negMulLog
    linarith only [h]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith only [x z d hz.1 hd.1,x (1-z) (1-d) (sub_nonneg.mpr hz.2) (sub_pos.mpr hd.2)]

/-- A nonnegative multiplier for the cap on marked columns. The
inequalities respectively cover a marked announcement, an unmarked
announcement and silence. -/
theorem Rates.multiplier (r : Rates θ z g a b) (ht : θ ≤ 1) (hd : d ∈ Ico (0 : ℝ) θ) :
    ∃ k : ℝ, 0 ≤ k ∧
      (0 < d → b ≤ g * -log d + k * (1-z)) ∧
      (0 < d → a ≤ g * -log d - k * z) ∧ k * z ≤ g * -log (1-d) := by
  have nz := (sub_pos.mpr (hd.2.trans_le ht))
  have pos := mul_nonneg r.nonneg (neg_nonneg.mpr (log_nonpos nz.le (sub_le_self _ hd.1)))
  rcases hd.1.eq_or_lt with e|l
  · exact ⟨0,le_rfl,fun h => (h.ne e).elim,fun h => (h.ne e).elim,by simpa using pos⟩
  have h := mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log l hd.2.le)) r.nonneg
  have p := r.mix.trans h
  rcases le_or_gt b (g * -log d) with le|big
  · exact ⟨0,le_rfl,fun _ => by simpa using le,fun _ => by simpa using r.plain.trans h,
      by simpa using pos⟩
  have u : 0 < 1-z := sub_pos.mpr (r.size.2.lt_of_ne fun e => by
    rw [e] at p
    exact big.not_ge (by simpa using p))
  let k := (b - g * -log d) / (1-z)
  have eq : k*(1-z) = b - g * -log d := div_mul_cancel₀ _ u.ne'
  refine ⟨k,div_nonneg (sub_nonneg.mpr big.le) u.le,fun _ => by linarith only [eq],?_,?_⟩
  · intro _
    apply le_of_mul_le_mul_right _ u
    linarith only [p,congrArg (· * z) eq]
  apply le_of_mul_le_mul_right _ u
  have f := r.binary.trans (mul_le_mul_of_nonneg_left (binary_charge r.size
    ⟨l,hd.2.trans_le ht⟩) r.nonneg)
  linarith only [f,congrArg (· * z) eq]

variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

/-- The cost in a cell dominates the surprise of whether it is rare
given its row. Only the branch realized at that cell needs support. -/
def Pays (f : I × J → ℝ) : Prop :=
  ∀ w, let u := if E.d w = 1 then E.freq w.1 else 1 - E.freq w.1
       0 < u ∧ -log u ≤ f w

def agree (w : I × J) : ℝ := if E.x.bit w.1 = E.y.bit w.2 then 1 else 0

def bill (θ a b : ℝ) (w : I × J) :=
  if θ ≤ E.freq w.1 then 0 else
    agree E w * E.d w * (if θ ≤ E.swap.freq w.2 then b else a)

variable {f : I × J → ℝ}

theorem Pays.nonneg (h : Pays E f) (w : I × J) : 0 ≤ f w := by
  obtain ⟨pos,le⟩ := h w
  apply le_trans (neg_nonneg.mpr (log_nonpos pos.le ?_)) le
  split
  · exact (E.freq_mem _).2
  exact sub_le_self _ (E.freq_mem _).1

private theorem marked_share (i : I) (hy : 2 * width E.swap θ ≤ z) :
    (E.cond i).expect (fun j =>
      agree E (i,j) * FlagBound.mark E.swap θ j - agree E (i,j) * z) ≤ 0 := by
  have le : (E.cond i).expect (fun j => agree E (i,j) * FlagBound.mark E.swap θ j) ≤
      2 * (1-n.p) * width E.swap θ := by
    rw [width,← ProbDist.expect_const_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [RareEvent.cond_eq,show E.swap.x = E.y from rfl]
    simp only [agree]
    split
    · rename_i h
      rw [show E.ratio (i,j) = 2 * (1-n.p) by simp [RareEvent.ratio,cell,h]; ring]
      exact le_of_eq (by ring)
    rw [zero_mul,mul_zero]
    exact mul_nonneg (E.y.marginal.p.nonneg _)
      (mul_nonneg (by linarith only [n.small]) (mark_mem E.swap θ j).1)
  rw [ProbDist.expect_sub,ProbDist.expect_mul_const,
    show (E.cond i).expect (fun j => agree E (i,j)) = 1 - n.p from agreements E i]
  linarith only [le,mul_le_mul_of_nonneg_left hy (show 0 ≤ 1 - n.p by linarith [n.small])]

theorem row_bill (i : I) (r : Rates θ z g a b) (ht : θ ≤ 1)
    (hy : 2 * width E.swap θ ≤ z) (h : Pays E f) :
    (E.cond i).expect (fun j => bill E θ a b (i,j)) ≤
      g * (E.cond i).expect (fun j => agree E (i,j) * f (i,j)) := by
  rcases le_or_gt θ (E.freq i) with big|small
  · simp only [bill,big,↓reduceIte,ProbDist.expect_const]
    exact mul_nonneg r.nonneg (mean_nonneg _ fun j =>
      mul_nonneg (by unfold agree; split <;> norm_num) (h.nonneg E _))
  obtain ⟨k,nn,l,u,s⟩ := r.multiplier ht ⟨(E.freq_mem i).1,small⟩
  have each (j : J) : bill E θ a b (i,j) ≤
      g * (agree E (i,j) * f (i,j)) +
        k * (agree E (i,j) * FlagBound.mark E.swap θ j - agree E (i,j) * z) := by
    simp only [bill,small.not_ge,↓reduceIte,agree,FlagBound.mark]
    by_cases e : E.x.bit i = E.y.bit j
    · simp only [e,↓reduceIte,one_mul]
      rcases E.binary (i,j) with no|yes
      · have le := (h (i,j)).2
        simp only [no,zero_ne_one,↓reduceIte] at le
        have p := mul_le_mul_of_nonneg_left le r.nonneg
        rw [no,zero_mul]
        split <;> linarith only [p,s,nn]
      have pair := h (i,j)
      simp only [yes,↓reduceIte] at pair
      have p := mul_le_mul_of_nonneg_left pair.2 r.nonneg
      rw [yes,one_mul]
      split <;> linarith only [p,l pair.1,u pair.1]
    simp [e]
  have m := (E.cond i).expect_mono each
  rw [ProbDist.expect_add,ProbDist.expect_const_mul,ProbDist.expect_const_mul] at m
  exact m.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos nn
    (marked_share E i hy)))

theorem total_bill (r : Rates θ z g a b) (ht : θ ≤ 1)
    (hy : 2 * width E.swap θ ≤ z) (h : Pays E f) :
    E.P.expect (bill E θ a b) ≤ g * E.P.expect (fun w => agree E w * f w) := by
  rw [E.mean_row,E.mean_row,← ProbDist.expect_const_mul]
  exact E.x.marginal.p.expect_mono fun i => row_bill E i r ht hy h

end Rati.Condensation.NoisyParity.Masks.Rise
