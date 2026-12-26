/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCollisionEntropy
import Rati.Condensation.ParityCollisionTable

/-!
# Conditional entropy of an arbitrary label in one row

An unflagged row must report whether the other flag fires, up to a
small disagreement. In a flagged row use the collision chord, keeping
the positive cost of partial assignments.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace Labeling

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] (T : Labeling n I J S)

def part (i : I) :=
  (T.E.cond i).expect (fun j => T.E.swap.majority j * T.pay i j)

private theorem part_le (i : I) : T.part i ≤ T.E.chance i :=
  (T.E.cond i).expect_mono (fun j => mul_le_of_le_one_right
    (T.E.swap.majority_mem j).1 (T.pay_mem i j).2)

private theorem part_nonneg (i : I) : 0 ≤ T.part i :=
  mean_nonneg _ (fun j => mul_nonneg (T.E.swap.majority_mem j).1 (T.pay_mem i j).1)

private theorem cap (i : I) (small : T.E.chance i ≤ 1 / 2) (l : S) :
    T.prob i l ≤ 1 - T.part i := by
  rcases le_or_gt (T.prob i l) (1/2) with a|a
  · linarith only [a,small,T.part_le i]
  rw [le_sub_iff_add_le,prob,Law.mass,part,ProbDist.expect,← Finset.sum_add_distrib,
    ← (T.cond i).p.sum_eq_one]
  apply Finset.sum_le_sum
  intro j _
  by_cases e : T.label i j = l
  · have z : T.pay i j = 0 := ite_eq_right (by
      change ¬ T.prob i (T.label i j) ≤ 1/2
      rw [e]
      exact a.not_ge)
    simp [e,z]
  · rw [ite_eq_right e,zero_add]
    exact mul_le_of_le_one_right ((T.E.cond i).nonneg j)
      ((mul_le_of_le_one_right (T.E.swap.majority_mem j).1 (T.pay_mem i j).2).trans
        (T.E.swap.majority_mem j).2)

private theorem drift (i : I) (f : J → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (T.E.cond i).expect f ∈ Icc ((1-corr n)*T.y.marginal.p.expect f)
      ((1+corr n)*T.y.marginal.p.expect f) := by
  simp only [ProbDist.expect,Finset.mul_sum,RareEvent.cond_eq,mem_Icc,show T.E.y = T.y from rfl]
  constructor <;> apply Finset.sum_le_sum <;> intro j _
  · linarith only [mul_le_mul_of_nonneg_left (T.E.ratio_mem (i,j)).1
      (mul_nonneg (T.y.marginal.p.nonneg j) (hf j))]
  · linarith only [mul_le_mul_of_nonneg_left (T.E.ratio_mem (i,j)).2
      (mul_nonneg (T.y.marginal.p.nonneg j) (hf j))]

/-- Collision probabilities with respect to both the conditional and
the marginal law. -/
theorem part_bounds (i : I) (p : T.E.chance i ≤ 1 / 2) :
    (1-corr n)*(T.E.swap.size*T.fraction i) ≤ T.part i ∧
    (1-corr n)*(T.E.swap.size*(1-T.fraction i)) ≤ T.E.chance i - T.part i ∧
    T.E.chance i - T.part i ≤ (1+corr n)*(T.E.swap.size*(1-T.fraction i)) ∧
    binEntropy (T.part i) ≤ (T.cond i).H (T.label i) := by
  have a := T.drift i (fun j => T.E.swap.majority j * T.pay i j)
    (fun j => mul_nonneg (T.E.swap.majority_mem j).1 (T.pay_mem i j).1)
  have b := T.drift i (fun j => T.E.swap.majority j * (1-T.pay i j))
    (fun j => mul_nonneg (T.E.swap.majority_mem j).1 (sub_nonneg.mpr (T.pay_mem i j).2))
  have m : T.y.marginal.p.expect (fun j => T.E.swap.majority j * T.pay i j) =
      T.E.swap.size * T.fraction i := (T.swap.marked_mean (T.pay i)).symm
  simp only [mul_sub,mul_one,ProbDist.expect_sub,m] at b
  rw [m] at a
  have o : T.E.chance i - T.part i ∈ Icc
      ((1-corr n)*(T.E.swap.size*(1-T.fraction i)))
      ((1+corr n)*(T.E.swap.size*(1-T.fraction i))) := by
    simp only [mul_sub,mul_one]
    exact b
  exact ⟨a.1,o.1,o.2,entropy_floor (T.cond i) (T.label i)
    ⟨T.part_nonneg i,(T.part_le i).trans p⟩ (T.cap i p)⟩

theorem row_binary (i : I) : binEntropy (T.E.freq i) ≤ (T.cond i).H (T.label i) := by
  classical
  let u := fun j => decide (T.label i j = T.z)
  have e : (T.cond i).mass u true = T.prob i T.z := by simp [u,prob,Law.mass]
  have a : (T.cond i).H u ≤ (T.cond i).H (T.label i) :=
    (T.cond i).H_mono (fun _ _ eq => by simp [u,eq])
  rw [Law.H_binary,e,T.prob_z,binEntropy_one_sub] at a
  exact a

variable (h : VeryHigh n) (hy : Close n T.E.swap.size)
include h hy

private theorem flagged (i : I) :
    binEntropy (T.E.chance i) -
        (1-T.fraction i) * (T.E.swap.size * unitCost n T.E.swap.size) +
        5 * T.E.swap.size * T.fraction i * (1-T.fraction i) / 8 ≤
      (T.cond i).H (T.label i) := by
  have p : T.E.chance i ≤ 1/2 := (T.E.chance_upper h hy i).trans (by norm_num)
  obtain ⟨a,b,c,d⟩ := T.part_bounds i p
  exact (collision_chord h hy (T.fraction_mem i) (T.E.chance_mem i) a b c).trans d

private theorem unflagged (i : I) (off : T.E.freq i < 1 / 2) :
    binEntropy (T.E.chance i) - 4*depth n*T.E.localError i ≤ (T.cond i).H (T.label i) := by
  have a := T.row_binary i
  have r := T.E.chance_mem i
  have pos := hy.pos
  let q := T.E.chance i / T.E.swap.size
  have hit : q ∈ Icc (1 - corr n) (1 + corr n) :=
    ⟨(le_div_iff₀ pos).mpr r.1,(div_le_iff₀ pos).mpr r.2⟩
  have b := hy.scaled h hit
  rw [show q * T.E.swap.size = T.E.chance i from div_mul_cancel₀ _ pos.ne'] at b
  have lo := (half_pos (scale_mem n).1).trans_le b.1.1
  have hi : T.E.chance i ≤ 1/2 := (T.E.chance_upper h hy i).trans (by norm_num)
  have upper : binEntropy (T.E.chance i) ≤ 4*depth n*T.E.chance i := by
    refine (entropy_bounds ⟨lo.le,hi.trans (by norm_num)⟩).2.trans ?_
    rw [envelope_eq,mul_comm (T.E.chance i)]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [(abs_le.mp b.2).1,h.deep,h.weak]) lo.le
  have l := T.E.loss i (by linarith [h.deep] : 0 ≤ 4*depth n) lo hi upper (T.E.chance_le i)
  rw [show T.E.majority i = 0 from ite_eq_right off.not_ge,mul_zero,add_zero] at l
  linarith only [l,a]

theorem row_lower (i : I) :
    binEntropy (T.E.chance i) - T.E.majority i * (1-T.fraction i) *
        (T.E.swap.size * unitCost n T.E.swap.size) +
      T.E.majority i * (T.fraction i * (1-T.fraction i)) * (5*T.E.swap.size/8) -
        4*depth n*T.E.localError i ≤ (T.cond i).H (T.label i) := by
  rcases le_or_gt (1/2) (T.E.freq i) with k|k
  · have e : 0 ≤ T.E.localError i := mean_nonneg _ (fun j => abs_nonneg _)
    rw [show T.E.majority i = 1 from ite_eq_left k]
    linarith only [T.flagged h hy i,mul_nonneg (depth_pos n).le e]
  · rw [show T.E.majority i = 0 from ite_eq_right k.not_ge]
    simpa using T.unflagged h hy i k

/-- Singleton lower bound including the variance of the charge on the
intersection. A disagreement with the predicted silent event is paid
for at a logarithmic rate. -/
theorem singleton_lower [Finite S] :
    side n.p (2*T.E.swap.size) -
        (T.E.size*T.E.swap.size-T.charged)*unitCost n T.E.swap.size +
        5*T.variation/8 - 4*depth n*T.E.error ≤ T.law.given T.s Prod.fst := by
  rw [T.given_eq]
  have e := T.x.marginal.p.expect_mono (T.row_lower h hy)
  simp only [ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const_mul,
    ProbDist.expect_mul_const] at e
  have first := T.marked_mean (fun i => 1 - T.fraction i)
  rw [ProbDist.expect_sub,ProbDist.expect_const] at first
  have second := T.marked_mean (fun i => T.fraction i * (1-T.fraction i))
  have err : T.x.marginal.p.expect T.E.localError = T.E.error :=
    (T.E.mean_row (fun w => |T.E.d w - T.E.union w|)).symm
  rw [← first,← second,err] at e
  have l := T.E.flag_singleton h hy
  rw [show T.E.x = T.x from rfl] at l
  unfold charged variation
  linarith only [l,e]

end Labeling
end Rati.Condensation.NoisyParity.Masks.Weak
