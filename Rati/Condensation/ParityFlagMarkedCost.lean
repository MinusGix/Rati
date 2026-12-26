/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagAllocation

/-!
# Conditional costs on the marked rectangle

Use the actual report entropies, retaining the charge fraction and
its variance. The unmarked estimates are unchanged.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

namespace Marked

open Cells

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] {θ c : ℝ}
    (F : Marked n I J S θ c)

variable {K τ δ : ℝ} {A B : Side}

theorem avoidance (i : I) (l : S) (ne : l ≠ F.T.z) (hi : c < F.T.prob i l) :
    F.T.prob i F.T.z + F.T.prob i l + 2 * (1 - n.p) * F.y * F.share i ≤ 1 := by
  classical
  rw [← F.mass,Labeling.prob,Labeling.prob,Law.mass,Law.mass,ProbDist.expect,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← (F.T.cond i).p.sum_eq_one]
  apply Finset.sum_le_sum
  intro j _
  by_cases a : F.T.label i j = F.T.z
  · have k : F.asks i j = 0 := by
      rcases F.asks_binary i j with e|e
      · exact e
      have d := ((F.asks_one i j).mp e).1.1
      unfold Labeling.label at a
      simp [E,Labeling.E,RareEvent.away,a] at d
    simp [a,k,ne.symm]
  by_cases b : F.T.label i j = l
  · have k : F.asks i j = 0 := by
      rcases F.asks_binary i j with e|e
      · exact e
      have d := ((F.asks_one i j).mp e).2
      unfold Labeling.label at b
      rw [b] at d
      exact False.elim (hi.not_ge d)
    simp [b,k,ne]
  rw [ite_eq_right a,ite_eq_right b,zero_add,zero_add]
  exact mul_le_of_le_one_right ((F.E.cond i).nonneg j)
    ((mul_le_of_le_one_right (mark_mem F.E.swap θ j).1 (F.asks_mem i j).2).trans
      (mark_mem F.E.swap θ j).2)

theorem kept (i : I) (h : A.on ≤ A.off) :
    remaining n.p A.off A.on (1 - F.E.freq i) ≤
      (F.E.cond i).expect (fun j => F.E.d (i,j) * credit F.E A (i,j)) := by
  obtain ⟨u,hu,v,hv,e,cost⟩ := split_credit F.E i A
  have b : max (n.p - (1-F.E.freq i)) 0 ≤ u := max_le (by linarith only [e,hv.2]) hu.1
  rw [cost,remaining,← e]
  rw [← e] at b
  linarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h)]

variable [Finite S]

theorem row (ht : θ ∈ Icc n.p (1 - n.p)) (hc : c ∈ Icc (1 / 2 : ℝ) 1)
    (hd : 0 ≤ δ) (quiet : QuietSide n.p θ K F.y A B) (h : Rebate n.p θ c F.y τ δ A) (i : I) :
    mark F.E θ i * A.lower +
      mark F.E θ i * (F.y * (τ * F.share i + 2 * δ * (F.share i * (1 - F.share i)))) +
      (F.E.cond i).expect (fun j => paid F.E θ K A B (i,j)) ≤
    negMulLog (1 - F.E.freq i) + A.rate * (F.T.cond i).H (F.T.label i) := by
  have nn := n.pos.le.trans ht.1
  have bin := F.T.row_binary i
  rcases le_or_gt θ (F.E.freq i) with a|a
  · have silent : (F.T.cond i).mass (F.T.label i) F.T.z = 1 - F.E.freq i := F.T.prob_z i
    have b := h.row (F.T.cond i) (F.T.label i) F.T.z quiet.rate (by linarith only [n.small])
      F.right hd nn hc (F.share_mem i) (by rw [silent]; linarith only [a])
      (by rw [silent,binEntropy_one_sub]; exact bin) (F.avoidance i)
    rw [silent] at b
    have k := F.kept i h.order
    simp only [mark,paid,a,↓reduceIte,one_mul,ProbDist.expect,mul_neg,Finset.sum_neg_distrib]
      at k ⊢
    linarith only [b,k]
  have k := QuietSide.credit_bound F.E i a ⟨nn,by linarith [ht.2,n.pos]⟩ quiet
  rw [mark,ite_eq_right (not_le.mpr a),zero_mul,zero_mul,zero_add,zero_add]
  exact k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left bin quiet.rate))

theorem axis (ht : θ ∈ Icc n.p (1 - n.p)) (hc : c ∈ Icc (1 / 2 : ℝ) 1)
    (hd : 0 ≤ δ) (quiet : QuietSide n.p θ K F.y A B) (h : Rebate n.p θ c F.y τ δ A) :
    F.x * A.lower + (τ * F.billed + 2 * δ * F.spread) + F.E.P.expect (paid F.E θ K A B) ≤
      F.E.rowEntropy + A.rate * F.T.law.given F.T.s Prod.fst := by
  have a := F.T.x.marginal.p.expect_mono (F.row ht hc hd quiet h)
  simp only [ProbDist.expect_add,ProbDist.expect_mul_const,ProbDist.expect_const_mul] at a
  rw [← F.restrict_mean] at a
  simp only [ProbDist.expect_add,ProbDist.expect_const_mul] at a
  rw [RareEvent.mean_row,F.T.given_eq]
  unfold billed spread
  rw [show F.T.x.marginal.p.expect (mark F.E θ) = F.x from rfl] at a
  rw [show F.E.x = F.T.x from rfl]
  convert a using 1 <;> first | rfl | ring

end Marked

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
