/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinarySingle

/-!
# Equality at a cheap stochastic table

With two copies of the same coin, any table fitting the diagonal
budget has a single marked line on each axis and full joint cost.
In particular one of the coin's two atoms has exactly the required
probability.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

variable {T} {u x : ℝ}

namespace Contender
variable (a : T.Contender u)
include a

theorem exact_width (b : T.size ≤ u) (c : T.swap.size ≤ u) :
    T.size = u ∧ T.swap.size = u ∧ T.joint = side n.p (2 * u) := by
  have p := T.penalty a.cap a.high (c := 0) le_rfl
    (by
      have l := one_sub_inv_le_log_of_pos (by norm_num : 0 < (1:ℝ)-0.14)
      linarith only [l,log_le_log (by norm_num : 0 < (1:ℝ)-0.14) (sub_le_sub_left a.cap 1)])
  have g : Priority.joint n.p (2 * T.size) (2 * T.swap.size) ≤ T.joint :=
    by linarith only [p,T.room_nn]
  have m : 2 * u < 1 := by linarith only [a.center.2]
  have l := mul_le_mul_of_nonneg_left b zero_le_two
  have r := mul_le_mul_of_nonneg_left c zero_le_two
  have i := Priority.joint_strict_left n (r.trans_lt m)
  have j := Priority.joint_strict_right n m
  have d := i.antitoneOn (l.trans m.le) m.le l
  have e := j.antitoneOn (r.trans m.le) m.le r
  have q := le_antisymm (g.trans (a.budget.trans_eq a.tie.symm)) (e.trans d)
  refine ⟨b.eq_or_lt.resolve_right (fun k => ?_),c.eq_or_lt.resolve_right (fun k => ?_),
    le_antisymm a.budget (a.tie.symm.trans_le (q.symm.trans_le g))⟩
  · exact (e.trans_lt (i (l.trans m.le) m.le
      (mul_lt_mul_of_pos_left k two_pos))).ne q.symm
  exact ((j (r.trans m.le) m.le (mul_lt_mul_of_pos_left k two_pos)).trans_le d).ne q.symm

theorem no_flat (l : T.size = u) (r : T.swap.size = u) (f : T.Flat (1 / 2) true) : False := by
  have z : T.loss = 0 := by
    have h := a.credit (l.trans_le r.symm.le) r.symm.le
    rw [r] at h
    exact le_antisymm (by linarith only [h,T.room_nn]) T.loss_nn
  have m : 2 * u ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [a.center.1,a.center.2]
  have k := T.flag_cost a.cap a.high (a.center.1.trans_eq r.symm)
  have d (i : I) : T.chance i = u := (show T.chance i = T.swap.size from f rfl i).trans r
  have c : T.markedFlag = u * binEntropy u := by
    simp only [markedFlag,d,ProbDist.expect_mul_const]
    rw [← l]
    rfl
  rw [show T.averageFlag = binEntropy u by simp [averageFlag,d],c,z] at k
  have p := side_gain n m
  rw [mul_div_cancel_left₀ _ two_ne_zero] at p
  have v : side n.p (2*u) < (1-u) * information n := by
    linarith only [a.tie,joint_gain n m m,mul_pos (mul_pos (info_pos n) a.center.1)
      (show 0 < 1 - 2 * u by linarith only [a.center.2])]
  linarith only [k,a.left,T.markedCost_nn,mul_lt_mul_of_pos_left v a.center.1,
    mul_le_mul_of_nonneg_left p (show 0 ≤ 1-u by linarith only [a.center.2])]

end Contender

variable {T' : Channel n (Bool × Bool) (Bool × Bool) S} {μ : Law Bool}

private theorem ordered_le (a : T'.Contender u) (l : T'.x = Axis.ofMask μ)
    (r : T'.y = Axis.ofMask μ) (order : T'.size ≤ T'.swap.size) :
    T'.swap.size ≤ u := by
  by_contra! le
  have p := a.other_pos le
  have q := a.center.1.trans le
  obtain ⟨i,hi⟩ := exists_mark p
  have low : T'.x.marginal.p i ≤ T'.size := contains hi
  rw [axis_atom l] at low
  have x := a.small
  have sm : μ.p i.2 / 2 ≤ 0.11 := by linarith only [x,low,q]
  have d := shape_of_light (T' := T') (fun k h =>
    (contains h).trans_lt (by change T'.size < _; linarith only [x,q])) p l sm
  have e := shape_of_light (T' := T'.swap) (fun k h =>
    (contains h).trans_lt (by change T'.swap.size < _; linarith only [x,p])) q r sm
  rcases e with ⟨j,s⟩|both
  · rcases d with ⟨k,t⟩|both
    · exact le.not_ge (s.width.trans_le (a.single t s))
    have b : T'.size = 2 * (μ.p i.2 / 2) := both.width
    have g : T'.swap.size = μ.p i.2 / 2 := s.width
    linarith only [b,g,p,order]
  exact le.not_ge (a.flat order both.flat)

theorem Contender.widths (a : T'.Contender u) (l : T'.x = Axis.ofMask μ)
    (r : T'.y = Axis.ofMask μ) :
    T'.size = u ∧ T'.swap.size = u ∧ T'.joint = side n.p (2 * u) := by
  have b : T'.size ≤ u ∧ T'.swap.size ≤ u := by
    rcases le_total T'.size T'.swap.size with h|h
    · have e := ordered_le a l r h
      exact ⟨h.trans e,e⟩
    have e := ordered_le (T' := T'.swap) a.flip (μ := μ) r l
      (by rw [show T'.swap.swap = T' from rfl]; exact h)
    rw [show T'.swap.swap = T' from rfl] at e
    exact ⟨e,h.trans e⟩
  exact a.exact_width b.1 b.2

theorem Contender.one (a : T'.Contender u) (l : T'.x = Axis.ofMask μ)
    (r : T'.y = Axis.ofMask μ) : ∃ j, T'.swap.Single u j := by
  obtain ⟨x,y,_⟩ := a.widths l r
  have p := a.center.1.trans_eq y.symm
  obtain ⟨i,hi⟩ := exists_mark p
  have low : T'.y.marginal.p i ≤ T'.swap.size := contains hi
  rw [show T'.y.marginal.p i = μ.p i.2 / 2 from axis_atom (T' := T'.swap) r i] at low
  have sm : μ.p i.2 / 2 ≤ 0.11 := by
    linarith only [low,a.center.2,y]
  rcases shape_of_light (T' := T'.swap) (fun k h => (contains h).trans_lt
      (by change T'.swap.size < _; linarith only [y,a.center.2])) p r sm with ⟨k,g⟩|f
  · have e := g.width.symm.trans y
    exact ⟨k,e ▸ g⟩
  exact False.elim (a.no_flat x y f.flat)

theorem Contender.fit (a : T'.Contender u) (l : T'.x = Axis.ofMask μ)
    (r : T'.y = Axis.ofMask μ) :
    (∃ b, μ.p b = 2 * u) ∧ T'.joint = side n.p (2 * u) := by
  obtain ⟨j,t⟩ := a.one l r
  have e := (axis_atom (T' := T'.swap) r j).symm.trans t.weight
  exact ⟨⟨j.2,by linarith only [e]⟩,(a.widths l r).2.2⟩

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
