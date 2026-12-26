/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryDetermined
import Rati.Condensation.ParityBinaryDrift
import Rati.Condensation.ParityBinaryHidden
import Rati.Condensation.ParityBinarySingle

/-!
# At equality the two marked reports have the same bit

Silence is precisely the remaining rectangle. Marking opposite bits
would strictly increase its joint contribution.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {x K α β : ℝ} {i : I} {j : J} {f : Bool}

open Priority.Diagonal

theorem Single.rate (l : T.Single x i) (h : T.size + T.swap.size ≤ 0.14) (b : Bool) :
    T.kept.rate b = if T.x.bit i = b then 2 * x else 0 := by
  classical
  have m (u : I) : T.kept.marked u = true ↔ u = i := by
    have a := T.tag_eq h u
    rw [RareEvent.majority_eq,tag,mark] at a
    rw [← l.only]
    split_ifs at a <;> simp_all only [Bool.false_eq_true,iff_self,one_ne_zero,zero_ne_one]
  unfold RareEvent.rate Local.rate Law.mass
  rw [Finset.sum_eq_single i]
  · simp only [Prod.mk.injEq,m,and_true,show T.kept.x = T.x from rfl]
    by_cases a : T.x.bit i = b <;> simp [a,l.weight]
  · intro u _ ne
    simp [m,ne]
  simp

namespace Tight

variable (t : T.Tight (bias n / 2) i j) (high : crossing.p ≤ n.p)
include t high

theorem small : T.size + T.swap.size ≤ 0.14 := by
  have h := (Anchor.ceiling high).trans Anchor.range.2
  rw [size,size,t.left.width,t.right.width]
  linarith only [h]

theorem silent_value : Cells.contribution T.kept.ideal.retained = value n := by
  have h := t.small high
  have e : T.kept.ideal = T.kept := by
    have a : T.kept.union = T.kept.d := by
      funext w
      rw [RareEvent.union,T.tag_eq h,T.col_eq h]
      rfl
    simp only [RareEvent.ideal,a]
  have q : T.reading h = T.kept.observed := by
    unfold reading RareEvent.observed
    congr 1
    exact t.support
  have k := T.reading_room h
  rw [q,t.room,add_zero,t.joint] at k
  rw [e,RareEvent.retained_entropy]
  exact k

theorem aligned : T.x.bit i = T.y.bit j := by
  have h := t.small high
  have r := t.silent_value high
  have u : T.kept.size < 1 / 2 := by rw [T.size_eq h]; linarith only [h,T.swap.size_nn]
  have v : T.kept.swap.size < 1 / 2 := by rw [T.col_size_eq h]; linarith only [h,T.size_nn]
  rw [T.kept.ideal_contribution,T.kept.ideal_log_of_small u v,← T.kept_swap] at r
  simp only [t.left.rate h,t.right.rate (t.flip.small high),show T.swap.x = T.y from rfl,
    show 2 * (bias n / 2) = bias n by ring] at r
  have a := Priority.joint_lt_opposite n (bias_mem n) (bias_mem n)
  rw [joint_bias n high] at a
  cases l : T.x.bit i <;> cases s : T.y.bit j <;> try rfl
  · simp only [l,s,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,sub_zero] at r
    rw [Local.rect_flip,Local.rect_joint] at r
    exact (a.ne r.symm).elim
  simp only [l,s,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,sub_zero] at r
  rw [Local.rect_swap,Local.rect_flip,Local.rect_joint] at r
  exact (a.ne r.symm).elim

/-- Even the marked line itself can convey no more entropy than
the opposite flag. -/
theorem line_entropy (cap : T.cost ≤ value n) :
    entropy (T.line i) ≤ binEntropy (T.grid.cond i j) := by
  have a := T.side_le_average (t.small high)
  rw [size,t.right.width,show 2 * (bias n / 2) = bias n by ring,side_bias] at a
  by_contra! lt
  have k : ∀ u, binEntropy (T.chance u) ≤ entropy (T.line u) := by
    intro u
    by_cases e : u = i
    · rw [e,t.right.chance]
      exact lt.le
    have h : T.freq u = T.chance u := by
      rw [← T.cond_d]
      apply congrArg (T.grid.cond u).expect
      funext v
      rw [t.support]
      change T.tag u + T.swap.tag v - T.tag u * T.swap.tag v = _
      rw [show T.tag u = 0 from ite_eq_right (e ∘ (t.left.only u).mp)]
      ring
    rw [← h]
    exact freq_le _ _
  have e := expect_tight T.x.marginal.p k (cap.trans a) (T.x.marginal.pos i)
  rw [t.right.chance] at e
  exact lt.ne e

end Tight

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
