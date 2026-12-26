/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPeak
import Rati.Condensation.ParityPinningPrices
import Rati.Condensation.ParityTrialMove

/-!
# A lower bound on priority costs before the peak

For marks in the half-square, a priority rule below the crossing
costs strictly more than the peak value. Transport a hypothetical
cheap rule to the crossing and raise both marks to at least the
crossing marks. Separate concavity bounds a weighted sum of the
three resulting costs by the values at four corners.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

namespace PeakFloor
open Rati.Condensation.Bracket

variable {n : Noise} {x y : ℝ}

private def low : Noise := ⟨0.15,by norm_num,by norm_num⟩
private def high : Noise := ⟨0.16,by norm_num,by norm_num⟩

private theorem up : star.p ≤ high.p :=
  star.noise.2.le.trans (by norm_num [pHi,high])

private theorem exact_rat (a : ℚ) : Holds ⟨a,a⟩ a := ⟨le_rfl,le_rfl⟩

private theorem cap : binEntropy star.p ≤ 0.44 := by
  have h := (binary_spec (show (0.16 : ℚ) ∈ Ioo 0 1 by decide +kernel)).lt
    (exact_rat 0.44) (by decide +kernel)
  norm_num at h
  exact (binEntropy_strictMonoOn.monotoneOn
    ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩ (by norm_num : (0.16 : ℝ) ∈ Icc 0 2⁻¹)
    up).trans (by norm_num; exact h.le)

private theorem floors : 0.5 ≤ binEntropy (1 / 5) ∧ 0.625 ≤ binEntropy (1 / 3) := by
  have a := (exact_rat 0.5).lt (binary_spec
    (show (1 / 5 : ℚ) ∈ Ioo 0 1 by decide +kernel)) (by decide +kernel)
  have b := (exact_rat 0.625).lt (binary_spec
    (show (1 / 3 : ℚ) ∈ Ioo 0 1 by decide +kernel)) (by decide +kernel)
  norm_num at a b ⊢
  exact ⟨a.le,b.le⟩

private theorem singles :
    0.29 ≤ side low.p (1 / 5) ∧ 0.33 ≤ left low.p (1 / 5) (1 / 3) := by
  obtain ⟨a,b,_⟩ := Trial.estimates 0.15 (1 / 5) (1 / 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have u := (exact_rat 0.29).lt b (by decide +kernel)
  have v := (exact_rat 0.33).lt a (by decide +kernel)
  norm_num [low] at u v ⊢
  exact ⟨u.le,v.le⟩

private theorem joints :
    0.205 ≤ joint high.p (1 / 5) 0.15 ∧ 0.18 ≤ joint high.p (1 / 5) (1 / 3) := by
  have hp : (0.16 : ℚ) ∈ Ioo 0 1 := by decide +kernel
  have step (y t : ℚ) (hy : y ∈ Ioo (0 : ℚ) 1)
      (test : (add (add ⟨t,t⟩ (Bracket.binary 0.16)) (Trial.totalB 0.16 (1 / 5) y)).hi <
        (add (add (ln 2) (Trial.firstB 0.16 (1 / 5) y)) (Trial.otherB 0.16 (1 / 5))).lo) :
      (t : ℝ) ≤ joint (0.16 : ℚ) (1 / 5 : ℚ) y := by
    obtain ⟨a,b,e,_⟩ := Trial.estimates 0.16 (1 / 5) y hp (by decide +kernel) hy
    have h := (((exact_rat t).add (binary_spec hp)).add e).lt ((Trial.two.add a).add b) test
    unfold joint
    linarith only [h]
  have u := step 0.15 0.205 (by decide +kernel) (by decide +kernel)
  have v := step (1 / 3) 0.18 (by decide +kernel) (by decide +kernel)
  norm_num [high] at u v ⊢
  exact ⟨u,v⟩

/-- A trial below a quarter of a nat has two small marks, as
long as both marks are on the increasing half of binary entropy. -/
private theorem small (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2))
    (h : cost n.p x y < 1 / 4) : x ≤ 1 / 5 ∧ y ≤ 1 / 3 := by
  have lower {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 2)) : binEntropy z ≤ 2 * side n.p z := by
    have t := Converse.concentrate strictConcave_binEntropy.concaveOn
      (a := 0) (b := z) (x := n.p*z) (y := (1-n.p)*z) le_rfl (by linarith [hz.2])
      (mul_nonneg n.pos.le hz.1) (mul_le_of_le_one_left hz.1 (by linarith [n.small])) (by ring)
    rw [binEntropy_zero] at t
    unfold side
    linarith
  rw [cost,max_lt_iff,max_lt_iff] at h
  have q : x ≤ 1 / 5 := by
    by_contra! e
    have k := binEntropy_strictMonoOn.monotoneOn (by norm_num)
      ⟨hx.1,by linarith [hx.2]⟩ e.le
    linarith only [floors.1,k,lower hx,h.1.2]
  refine ⟨q,?_⟩
  by_contra! e
  have k := binEntropy_strictMonoOn.monotoneOn (by norm_num)
    ⟨hy.1,by linarith [hy.2]⟩ e.le
  have a := (left_anti n q ⟨hy.1,by linarith [hy.2]⟩).trans_lt h.1.1
  have b := binEntropy_nonneg (mul_nonneg n.pos.le hy.1)
    ((mul_le_of_le_one_right n.pos.le (by linarith [hy.2] : y ≤ 1)).trans (by linarith [n.small]))
  have c := lower hy
  unfold left at a
  unfold side at c
  linarith only [floors.2,k,a,b,c]

private theorem segment_lower {f : ℝ → ℝ} {a b t : ℝ}
    (conc : ConcaveOn ℝ (Ioo (0 : ℝ) 1) f) (lo : 0 < a) (hi : b < 1)
    (hx : x ∈ Icc a b) (l : t ≤ f a) (r : t ≤ f b) : t ≤ f x := by
  have le := hx.1.trans hx.2
  rw [← segment_eq_Icc le] at hx
  obtain ⟨u,v,hu,hv,s,rfl⟩ := hx
  have h := conc.2 ⟨lo,le.trans_lt hi⟩ ⟨lo.trans_le le,hi⟩ hu hv s
  simp only [smul_eq_mul] at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_left l hu,mul_le_mul_of_nonneg_left r hv,
    congrArg (· * t) s]

private theorem prices :
    0.33 ≤ left star.p (1 / 5) (1 / 3) ∧ 0.29 ≤ side star.p (1 / 5) ∧
    0.18 ≤ joint star.p (1 / 5) (1 / 3) ∧ 0.205 ≤ joint star.p (1 / 5) star.r := by
  have b : 0.29 ≤ side star.p (1 / 5) := by
    have h := left_noise (n := low) (m := crossingNoise) star_ge
      (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 / 5 : ℝ) ∈ Icc 0 1)
    rw [left_zero,left_zero] at h
    exact singles.1.trans h
  have a : 0.33 ≤ left star.p (1 / 5) (1 / 3) :=
    singles.2.trans (left_noise (n := low) (m := crossingNoise) star_ge
      (by norm_num) (by norm_num))
  have j : 0.18 ≤ joint star.p (1 / 5) (1 / 3) :=
    joints.2.trans (joint_noise (n := crossingNoise) (m := high) up (by norm_num) (by norm_num))
  have k : 0.205 ≤ joint star.p (1 / 5) star.r := by
    apply le_trans (joints.1.trans
      (joint_noise (n := crossingNoise) (m := high) up (by norm_num) (by norm_num)))
    exact (joint_strict_right crossingNoise (by norm_num : (1 / 5 : ℝ) < 1)).antitoneOn
      (mem_Iic.mpr (by linarith [star.hr.2])) (mem_Iic.mpr (by norm_num))
      (by linarith [star.hr.2])
  exact ⟨a,b,j,k⟩

private theorem left_edge :
    9 / 10 * binEntropy star.p ≤ weighted crossingNoise (2 / 5) (2 / 5) star.q (1 / 3) := by
  have hq : star.q ≤ 1 / 5 := by linarith only [star.hq.2]
  have l := prices.1.trans (left_anti crossingNoise hq (by norm_num))
  have m := prices.2.2.1.trans ((joint_strict_left crossingNoise
    (by norm_num : (1 / 3 : ℝ) < 1)).antitoneOn
    (mem_Iic.mpr (by linarith only [hq])) (mem_Iic.mpr (by norm_num)) hq)
  dsimp only [weighted,crossingNoise] at l m ⊢
  linarith only [l,m,star.costs.2.1,cap]

private theorem right_edge :
    9 / 10 * binEntropy star.p ≤ weighted crossingNoise (2 / 5) (2 / 5) (1 / 5) star.r := by
  have hq : star.q ≤ 1 / 5 := by linarith only [star.hq.2]
  have l : binEntropy star.p / 2 - 0.026 ≤ left star.p (1 / 5) star.r := by
    have h := mul_le_mul_of_nonneg_left
      ((binEntropy_le_log_two (p := (1-star.p)*star.r)).trans Dilution.log_cap.le)
      (sub_nonneg.mpr hq)
    rw [← star.costs.1]
    unfold left
    linarith only [h,star.hq.1]
  dsimp only [weighted,crossingNoise]
  linarith only [l,prices.2.1,prices.2.2.2,cap]

/-- In the upper quadrant, the sum with prices 2, 2 and 5
is least at the exact pin. Only the other three corners
require estimates. -/
private theorem support (hx : x ∈ Icc star.q (1 / 5)) (hy : y ∈ Icc star.r (1 / 3)) :
    9 / 10 * binEntropy star.p ≤ weighted crossingNoise (2 / 5) (2 / 5) x y := by
  have q : 0 < star.q := by linarith only [star.hq.1]
  have r : 0 < star.r := by linarith only [star.hr.1]
  have price : (0 : ℝ) ≤ 2 / 5 := by norm_num
  have f := weighted_concave_left crossingNoise (by linarith only [hy.2] : y < 1) price price
  have g := weighted_concave_right crossingNoise (β := 2 / 5)
    (by linarith only [star.hq.2] : star.q < 1) price
  have k := weighted_concave_right crossingNoise (β := 2 / 5)
    (by norm_num : (1 / 5 : ℝ) < 1) price
  refine segment_lower (f := fun z => weighted crossingNoise (2 / 5) (2 / 5) z y)
    (x := x) (a := star.q) (b := 1 / 5) f q (by norm_num) hx
    (segment_lower g r (by norm_num) hy ?_ left_edge)
    (segment_lower k r (by norm_num) hy right_edge ?_)
  · dsimp only [weighted,crossingNoise]
    rw [star.costs.1,star.costs.2.1,star.costs.2.2]
    linarith only
  dsimp only [weighted,crossingNoise]
  linarith only [prices.1,prices.2.1,prices.2.2.1,cap]

/-- A mark below its crossing value can be raised at the expense of
capping its singleton from below. This can only help the joint term. -/
private theorem raise_marks (hx : x ∈ Icc (0 : ℝ) (1 / 5))
    (hy : y ∈ Icc (0 : ℝ) (1 / 3)) :
    9 / 10 * binEntropy star.p ≤ joint star.p x y +
      2 / 5 * (max (binEntropy star.p / 2) (left star.p x y) +
       max (binEntropy star.p / 2) (side star.p x)) := by
  let u := max star.q x
  let v := max star.r y
  have hu : u ∈ Icc star.q (1 / 5) :=
    ⟨le_max_left _ _,max_le (by linarith only [star.hq.2]) hx.2⟩
  have hv : v ∈ Icc star.r (1 / 3) :=
    ⟨le_max_left _ _,max_le (by linarith only [star.hr.2]) hy.2⟩
  have xu : x ≤ u := le_max_right _ _
  have yv : y ≤ v := le_max_right _ _
  have au : u < 1 := by linarith only [hu.2]
  have av : v < 1 := by linarith only [hv.2]
  have a : left star.p u v ≤ max (binEntropy star.p / 2) (left star.p x y) := by
    rcases max_choice star.r y with e|e
    · change v = star.r at e
      rw [e]
      exact le_max_of_le_left ((left_anti crossingNoise hu.1
        ⟨by linarith only [star.hr.1],by linarith only [star.hr.2]⟩).trans_eq star.costs.1)
    change v = y at e
    rw [e]
    exact le_max_of_le_right (left_anti crossingNoise xu ⟨hy.1,by linarith only [hy.2]⟩)
  have b : side star.p u ≤ max (binEntropy star.p / 2) (side star.p x) := by
    unfold u
    rcases max_choice star.q x with e|e
    · rw [e,star.costs.2.1]
      exact le_max_left _ _
    rw [e]
    exact le_max_right _ _
  have j : joint star.p u v ≤ joint star.p x y :=
    ((joint_strict_right crossingNoise au).antitoneOn
      (mem_Iic.mpr (yv.trans av.le)) (mem_Iic.mpr av.le) yv).trans
      ((joint_strict_left crossingNoise (yv.trans_lt av)).antitoneOn
        (mem_Iic.mpr (xu.trans au.le)) (mem_Iic.mpr au.le) xu)
  have h := support hu hv
  dsimp only [weighted,crossingNoise] at h
  linarith only [h,a,b,j]

/-- Moving a cheap priority rule to the peak costs less on the joint
term than it can gain on the two singletons, including their caps. -/
private theorem move {t : ℝ} (lo : n.p ≤ star.p)
    (hx : x ∈ Icc (0 : ℝ) (1 / 5)) (hy : y ∈ Icc (0 : ℝ) (1 / 3))
    (ht : binEntropy star.p / 2 ≤ t) (cheap : cost n.p x y ≤ t) :
    binEntropy star.p / 2 + (binEntropy star.p - binEntropy n.p) / 8 ≤ t := by
  let d := binEntropy star.p - binEntropy n.p
  have hd : 0 ≤ d := sub_nonneg.mpr (binEntropy_strictMonoOn.monotoneOn
    ⟨n.pos.le,by linarith [n.small]⟩ ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩ lo)
  obtain ⟨z,hz,a,b,j⟩ : ∃ z ∈ Icc (0 : ℝ) y,
      left star.p x z - left n.p x y ≤ y*d ∧ side star.p x - side n.p x ≤ x*d ∧
      joint star.p x z - joint n.p x y ≤ -(1-x-y)*d :=
    ⟨_,carry_trial (m := crossingNoise) lo ⟨hx.1,by linarith only [hx.2]⟩
      ⟨hy.1,by linarith only [hy.2]⟩⟩
  rw [cost,max_le_iff,max_le_iff] at cheap
  have h := raise_marks hx (show z ∈ Icc (0 : ℝ) (1 / 3) from ⟨hz.1,hz.2.trans hy.2⟩)
  have A : max (binEntropy star.p / 2) (left star.p x z) ≤ t + y*d :=
    max_le (ht.trans (le_add_of_nonneg_right (mul_nonneg hy.1 hd)))
      (by linarith only [a,cheap.1.1])
  have B : max (binEntropy star.p / 2) (side star.p x) ≤ t + x*d :=
    max_le (ht.trans (le_add_of_nonneg_right (mul_nonneg hx.1 hd)))
      (by linarith only [b,cheap.1.2])
  change binEntropy star.p / 2 + d / 8 ≤ t
  linarith only [hd,h,A,B,j,cheap.2,mul_le_mul_of_nonneg_right hx.2 hd,
    mul_le_mul_of_nonneg_right hy.2 hd]

end PeakFloor

variable {n : Noise} {x y : ℝ}

/-- Either a trial costs at least a quarter of a nat or its excess
above the peak is at least one eighth of the remaining entropy rise. -/
theorem cost_before_peak_or (lo : n.p ≤ star.p)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    1 / 4 ≤ cost n.p x y ∨
    binEntropy star.p / 2 + (binEntropy star.p - binEntropy n.p) / 8 ≤ cost n.p x y := by
  rcases le_or_gt (1 / 4) (cost n.p x y) with big|cheap
  · exact Or.inl big
  right
  obtain ⟨u,v⟩ := PeakFloor.small hx hy cheap
  have a : x ∈ Icc (0 : ℝ) (1 / 5) := ⟨hx.1,u⟩
  have b : y ∈ Icc (0 : ℝ) (1 / 3) := ⟨hy.1,v⟩
  rcases lo.eq_or_lt with e|lt
  · have h := (pinScore_pinned n e.ge).lower
      ⟨hx.1,by linarith only [u]⟩ ⟨hy.1,by linarith only [v]⟩
    rw [pinScore_before n lo,e] at h
    rwa [e,sub_self,zero_div,add_zero]
  have k := binEntropy_strictMonoOn
    ⟨n.pos.le,by linarith only [n.small]⟩
    ⟨by linarith only [star.hp.1],by linarith only [star.hp.2]⟩ lt
  have h := PeakFloor.move lo a b (le_max_left _ _) (le_max_right _ _)
  rcases le_max_iff.mp h with t|t
  · linarith only [k,t]
  exact t

/-- A uniform margin above the peak for priority trials on the low-noise side. -/
theorem cost_before_peak (lo : n.p ≤ star.p)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    binEntropy star.p / 2 + (binEntropy star.p - binEntropy n.p) / 16 ≤ cost n.p x y := by
  rcases cost_before_peak_or lo hx hy with big|h
  · have hn := binEntropy_nonneg n.pos.le (by linarith [n.small])
    linarith only [PeakFloor.cap,hn,big]
  have k := binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le,by linarith [n.small]⟩
    ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩ lo
  linarith only [h,k]

end Rati.Condensation.NoisyParity.Masks.Priority
