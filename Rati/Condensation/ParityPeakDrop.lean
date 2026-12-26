/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPeak
import Rati.Condensation.ParityTrialMove
import Rati.Condensation.ParityJointVariation

/-!
# An explicit rate of decrease from the peak

Above the crossing, the optimum falls by at least a third of the
increase in flip entropy. Close to the crossing subtract the entropy
increase from each of the two marks, then preserve the resulting
announcement law while raising the noise. Further away silence suffices.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

namespace PeakDrop
open Rati.Condensation.Bracket

variable {n : Noise} {x y z : ℝ}

private theorem exact_rat (a : ℚ) : Holds ⟨a,a⟩ a := ⟨le_rfl,le_rfl⟩

theorem at_fifth : binEntropy (1 / 5) ∈ Icc (0.5 : ℝ) 0.51 := by
  have h := binary_spec (show (1 / 5 : ℚ) ∈ Ioo 0 1 by decide +kernel)
  have a := (exact_rat 0.5).lt h (by decide +kernel)
  have b := h.lt (exact_rat 0.51) (by decide +kernel)
  norm_num at a b ⊢
  exact ⟨a.le,b.le⟩

theorem entropy_bounds : binEntropy star.p ∈ Icc (0.435 : ℝ) 0.439 := by
  have l := (exact_rat 0.435).lt (binary_spec (show pLo ∈ Ioo (0 : ℚ) 1 by decide +kernel))
    (by decide +kernel)
  have h := (binary_spec (show pHi ∈ Ioo (0 : ℚ) 1 by decide +kernel)).lt (exact_rat 0.439)
    (by decide +kernel)
  have u : star.p ∈ Icc (0 : ℝ) 2⁻¹ :=
    ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩
  have a := l.le.trans
    (binEntropy_strictMonoOn.monotoneOn (by norm_num [pLo]) u star.noise.1.le)
  have b := (binEntropy_strictMonoOn.monotoneOn u (by norm_num [pHi]) star.noise.2.le).trans h.le
  norm_num at a b ⊢
  exact ⟨a,b⟩

private theorem first : star.q ∈ Icc (0.12 : ℝ) 0.15 :=
  Icc_subset_Icc (by norm_num) (by norm_num) star.hq

private theorem next : star.r ∈ Icc (0.12 : ℝ) 0.15 :=
  Icc_subset_Icc (by norm_num) (by norm_num) star.hr

/-- Decrease both marks by the same absolute amount. The first
singleton uses this inequality with no preceding mark. -/
private theorem singleton (hx : x ∈ Icc (0 : ℝ) 0.15)
    (hy : y ∈ Icc (0.12 : ℝ) 0.15) (hz : z ∈ Icc (0 : ℝ) 0.1)
    {u : ℝ} (hu : u ∈ Icc (x - z) x) :
    left star.p u (y-z) + z / 2 ≤ left star.p x y := by
  have s (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) 1) :
      1.7 * p * z ≤ binEntropy (p*y) - binEntropy (p*(y-z)) := by
    have a := Dilution.slope (mul_pos hp.1 (by linarith only [hy.1,hz.2] : 0 < y-z))
      (mul_le_mul_of_nonneg_left (sub_le_self y hz.1) hp.1.le)
      ((mul_le_of_le_one_left (by linarith only [hy.1] : 0 ≤ y) hp.2).trans hy.2)
    linarith only [a]
  have p : star.p ∈ Ioc (0 : ℝ) 1 :=
    ⟨by linarith only [star.hp.1],by linarith only [star.hp.2]⟩
  have d : 1-star.p ∈ Ioc (0 : ℝ) 1 :=
    ⟨by linarith only [star.hp.2],by linarith only [star.hp.1]⟩
  have a := mul_le_mul_of_nonneg_left (s _ d) (by linarith only [hx.2] : 0 ≤ 1-x)
  have b : binEntropy ((1-star.p)*(y-z)) ≤ 0.44 := by
    have h := mul_le_of_le_one_left (by linarith only [hy.1,hz.2] : 0 ≤ y-z) d.2
    exact (binEntropy_strictMonoOn.monotoneOn
      ⟨mul_nonneg d.1.le (by linarith only [hy.1,hz.2]),by linarith only [h,hz.1,hy.2]⟩
      (by norm_num) (by linarith only [h,hz.1,hy.2])).trans Dilution.entropy_window.2.le
  have e := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hx.1 d.2).trans hx.2) hz.1
  unfold left
  linarith only [a,s _ p,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hu.2),e,hu.1,hz.1]

/-- Moving just one mark down by z raises the joint cost by at most
0.18 z. Here the existing marginal estimate uses unconditional widths,
which are half the conditional mark probabilities. -/
private theorem joint_loss (hx : x ∈ Ioc (0 : ℝ) 0.15)
    (hy : y ∈ Icc (0.12 : ℝ) 0.15) (hz : z ∈ Icc (0 : ℝ) 0.1) :
    joint star.p x (y-z) - joint star.p x y ≤ 0.18 * z := by
  have h := Weak.joint_move crossingNoise (x := x/2) (u := (y-z)/2) (v := y/2)
    (s := 0.075) (K := 1.2) ⟨half_pos hx.1,by linarith only [hx.2]⟩
    (by linarith only [hy.1,hz.2]) (by linarith only [hy.2]) (by linarith only [hz.1])
    (by norm_num) (by norm_num)
  rw [mul_div_cancel₀ _ two_ne_zero,mul_div_cancel₀ _ two_ne_zero,
    mul_div_cancel₀ _ two_ne_zero] at h
  have a : Weak.information crossingNoise ≤ 0.3 := by
    dsimp only [Weak.information,crossingNoise]
    linarith only [Dilution.log_cap,entropy_bounds.1]
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_right a hz.1])

private theorem shrink (hz : z ∈ Icc (0 : ℝ) 0.1) :
    left star.p (star.q-z) (star.r-z) + z / 2 ≤ binEntropy star.p / 2 ∧
    side star.p (star.q-z) + z / 2 ≤ binEntropy star.p / 2 ∧
    joint star.p (star.q-z) (star.r-z) ≤ binEntropy star.p / 2 + 0.36*z := by
  have q : 0 < star.q := by linarith only [first.1]
  have a := singleton ⟨q.le,first.2⟩ next hz (left_mem_Icc.mpr (sub_le_self _ hz.1))
  have b := singleton (by norm_num : (0 : ℝ) ∈ Icc 0 0.15) first hz
    (right_mem_Icc.mpr (sub_le_self _ hz.1))
  rw [left_zero,left_zero] at b
  refine ⟨a.trans_eq star.costs.1,b.trans_eq star.costs.2.1,?_⟩
  have h := joint_loss (x := star.q-z)
    ⟨by linarith only [first.1,hz.2],by linarith only [first.2,hz.1]⟩ next hz
  have k := joint_loss ⟨by linarith only [next.1],next.2⟩ first hz
  rw [joint_swap,joint_swap star.p star.r star.q] at k
  linarith only [h,k,star.costs.2.2]

private theorem rule (up : star.p ≤ n.p) (hz : z ∈ Icc (0 : ℝ) 0.1)
    (e : z = binEntropy n.p - binEntropy star.p) :
    pinScore n ≤ binEntropy star.p / 2 - z / 3 := by
  have small {u : ℝ} (h : u ∈ Icc (0.12 : ℝ) 0.15) : u - z ∈ Icc (0 : ℝ) 0.15 :=
    ⟨by linarith only [h.1,hz.2],by linarith only [h.2,hz.1]⟩
  have x := small first
  have y := small next
  obtain ⟨u,hu,a,b,j⟩ : ∃ u ∈ Icc (0 : ℝ) (star.r - z),
      left n.p (star.q-z) u - left star.p (star.q-z) (star.r-z) ≤ (star.r-z)*z ∧
      side n.p (star.q-z) - side star.p (star.q-z) ≤ (star.q-z)*z ∧
      joint n.p (star.q-z) u - joint star.p (star.q-z) (star.r-z) ≤
        -(1-(star.q-z)-(star.r-z))*z := by
    have h := carry_trial (n := crossingNoise) (m := n) up
      (show star.q-z ∈ Icc (0 : ℝ) (1 / 2) from ⟨x.1,by linarith only [x.2]⟩)
      (show star.r-z ∈ Icc (0 : ℝ) (1 / 2) from ⟨y.1,by linarith only [y.2]⟩)
    dsimp only [crossingNoise] at h
    rw [← e] at h
    exact ⟨_,h⟩
  have q : star.q-z ∈ Icc (0 : ℝ) 1 := ⟨x.1,by linarith only [x.2]⟩
  have r : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1,by linarith only [hu.2,y.2]⟩
  refine ((pinScore_pinned n up).lower q r).trans ?_
  rw [cost,max_le_iff,max_le_iff]
  have X := mul_le_mul_of_nonneg_right x.2 hz.1
  have Y := mul_le_mul_of_nonneg_right y.2 hz.1
  obtain ⟨A,B,J⟩ := shrink hz
  exact ⟨⟨by linarith only [a,A,Y,hz.1],by linarith only [b,B,X,hz.1]⟩,
    by linarith only [j,J,X,Y,hz.1]⟩

end PeakDrop

/-- On the decreasing side of the peak the optimum falls by at least
one third of the entropy increase measured from the crossing. -/
theorem pinScore_drop {n : Noise} (up : star.p ≤ n.p) :
    pinScore n ≤ binEntropy star.p / 2 - (binEntropy n.p - binEntropy star.p) / 3 := by
  have h : n.p ∈ Icc (0 : ℝ) 2⁻¹ := ⟨n.pos.le,by linarith [n.small]⟩
  rcases le_total n.p (1 / 5) with lo|hi
  · refine PeakDrop.rule up ⟨sub_nonneg.mpr (binEntropy_strictMonoOn.monotoneOn
      ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩ h up),?_⟩ rfl
    linarith only [binEntropy_strictMonoOn.monotoneOn h (by norm_num) lo,PeakDrop.at_fifth.2,
      PeakDrop.entropy_bounds.1]
  have b : pinScore n ≤ log 2 - binEntropy n.p :=
    ((pinScore_minimum n).2 (Or.inl rfl)).trans (min_le_right _ _)
  linarith only [b,Weak.ln_two.2,PeakDrop.entropy_bounds.1,PeakDrop.at_fifth.1,
    binEntropy_strictMonoOn.monotoneOn (by norm_num) h hi]

end Rati.Condensation.NoisyParity.Masks.Priority
