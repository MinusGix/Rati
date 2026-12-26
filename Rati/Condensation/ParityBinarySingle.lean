/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryFlat

/-!
# The price of one marked line on each axis

At width x use a singleton multiplier of 0.2 divided by the side
slope. Losing this entire singleton at the marked crossing would
already cost too much in the joint remainder.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

variable {T} {x u r δ : ℝ} {i : I} {j : J}

theorem Single.chance (s : T.swap.Single x j) (i : I) :
    T.chance i = T.grid.cond i j := by
  classical
  unfold Channel.chance ProbDist.expect tag mark
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left s.active,mul_one]
  · intro k _ ne
    rw [ite_eq_right (fun h => ne ((s.only k).mp h)),mul_zero]
  simp

namespace Contender

variable (a : T.Contender u)
include a

theorem small_side : side n.p (2 * u) ≤ information n := by
  have m : 2 * u ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [a.center.1,a.center.2]
  have k := joint_gain n m m
  exact le_of_sub_nonneg (by
    rw [← a.tie]
    exact le_trans (mul_nonneg (info_pos n).le
      (by nlinarith [m.1,m.2] : 0 ≤ (2 * u + 2 * u - 2 * u * (2 * u)) / 2)) k)

private theorem excess (l : T.Single x i) (s : T.swap.Single x j)
    (e : T.Corner x r i j) (le : u < x) (pos : 0 ≤ δ) (rate : δ * sideSlope n x = 0.2)
    (fund : x * δ * binEntropy (x * r) ≤ x * δ * entropy (T.line i) + T.room) : False := by
  have lx : T.size = x := l.width
  have sy : T.swap.size = x := s.width
  have bound : x ∈ Ioc (0 : ℝ) 0.05 :=
    ⟨e.pos,by linarith only [lx,sy,a.small]⟩
  have k := T.flag_cost a.cap a.high (e.pos.trans_eq sy.symm)
  have b : T.markedCost = x * entropy (T.line i) := l.sum _
  have c : T.markedFlag = x * binEntropy (x * r) := by
    unfold markedFlag tag
    rw [l.sum,s.chance i,e.cond]
  rw [b,c,sy] at k
  have m := T.side_le_average a.cap
  rw [sy] at m
  have g := side_secant n a.center.1 le.le (by linarith only [bound.2])
  have q : δ * lossFactor x ≤ 0.32 := by
    linarith only [rate,mul_le_mul_of_nonneg_left (middle_window.prices a.high bound).2.2 pos]
  have d := a.credit (lx.trans_le sy.symm.le) (le.le.trans sy.symm.le)
  rw [sy] at d
  have v := mul_le_mul_of_nonneg_left
    (show (x - u) * sideSlope n x + x * entropy (T.line i) ≤
      x * binEntropy (x * r) + lossFactor x * T.loss by
        linarith only [g,m,k,a.left]) pos
  linarith only [v,le,d,fund,T.loss_nn,mul_le_mul_of_nonneg_right q T.loss_nn,
    congrArg (fun t => (x - u) * t) rate]

theorem single (l : T.Single x i) (s : T.swap.Single x j) : x ≤ u := by
  by_contra! le
  let r := T.grid.ratio (i,j)
  have e : T.Corner x r i j := ⟨l.weight,s.weight,rfl⟩
  have lo := e.pos
  have lx : T.size = x := l.width
  have b : x ∈ Ioc (0 : ℝ) 0.05 :=
    ⟨lo,by linarith only [lx,T.swap.size_nn,a.small]⟩
  have m : T.mass ≤ 0.111 := by
    linarith only [T.mass_le_size a.high (a.left.trans a.small_side),lx,b.2]
  have cap : r ≤ 1.4 := (T.grid.ratio_mem _).2.trans (by linarith only [a.high.bound])
  have pos := mul_pos lo e.density_pos
  have hi : x * r ≤ 0.07 := by linarith only [b.2,mul_le_mul_of_nonneg_left cap lo.le]
  obtain ⟨p,_,q⟩ := middle_window.prices a.high b
  let δ := 0.2 / sideSlope n x
  have nn : 0 ≤ δ := div_nonneg (by norm_num) p.le
  have rate : δ * sideSlope n x = 0.2 := div_mul_cancel₀ _ p.ne'
  have fee : δ * binEntropy (x * r) ≤ 0.32 * (x * r) := by
    have g : binEntropy (x * r) ≤ x * r * lossFactor x := by
      have l := log_le_log (sub_pos.mpr (corr_lt n)) (T.grid.ratio_mem (i,j)).1
      apply (entropy_bounds ⟨pos.le,by linarith only [hi]⟩).2.trans
      rw [envelope_eq,lossFactor,log_mul lo.ne' e.density_pos.ne']
      exact mul_le_mul_of_nonneg_left (by unfold r; linarith only [l,a.high.log_minus]) pos.le
    linarith only [mul_le_mul_of_nonneg_left g nn,mul_le_mul_of_nonneg_right
      (show δ * lossFactor x ≤ 0.32 by linarith only [mul_le_mul_of_nonneg_left q nn,rate]) pos.le]
  have funding : 5.02 * T.mass ≤ (1 - x*r)*(1 - x*r) := by
    linarith only [m,mul_self_le_mul_self (by norm_num)
      (show 0.93 ≤ 1 - x*r by linarith only [hi])]
  rcases e.bill ⟨pos.le,by linarith only [hi]⟩ le_rfl nn (by linarith only [fee,pos])
      (by norm_num) funding (by linarith only [fee,mul_le_mul_of_nonneg_left cap lo.le,lo])
      l.quiet s.quiet with g|g
  · exact a.excess l s e le nn rate g
  exact a.flip.excess s l e.flip le nn rate (by rw [swap_room]; exact g)

end Contender

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
