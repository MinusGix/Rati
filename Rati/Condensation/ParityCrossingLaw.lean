/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEnvelope

/-!
# A single three-label law separates the two noise regimes

Keep both announcement probabilities at their crossing values.
The first mark stays fixed and only the second mark changes with noise.
Measured against the gate budget, all three costs then decrease at least
a third as fast as the flip entropy increases.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

/-- Twice the probability of the second announcement at the crossing. -/
def crossingMass := (1 - (1 - star.p) * star.q) * star.r

/-- Compensate exactly for the changing frequency of simultaneous flags. -/
def crossingSecond (p : ℝ) := carried star.q crossingMass p

variable (n : Noise)

private theorem crossing_room : 0 < 1 - (1 - n.p) * star.q := by
  linarith only [star.hq.2, mul_nonneg n.pos.le (show 0 ≤ star.q by linarith [star.hq.1])]

theorem crossingFirst_range : star.q ∈ Ioo (0 : ℝ) (1 / 6) :=
  ⟨by linarith [star.hq.1],by linarith [star.hq.2]⟩

theorem crossingSecond_range : crossingSecond n.p ∈ Ioo (0 : ℝ) (1 / 6) := by
  have lo := crossing_room n
  have a : 0.1 ≤ (1 - star.p)*star.q := by
    nlinarith only [star.hp.2,star.hq.1]
  have b : 0 < 1 - (1 - star.p)*star.q := crossing_room crossingNoise
  have c : 0.87 ≤ 1 - (1 - n.p)*star.q := by
    linarith only [star.hq.2,mul_nonneg n.pos.le crossingFirst_range.1.le]
  unfold crossingSecond carried crossingMass
  refine ⟨div_pos (mul_pos b (by linarith [star.hr.1])) lo,(div_lt_iff₀ lo).mpr ?_⟩
  linarith only [c, mul_le_mul_of_nonneg_left star.hr.2 b.le,a]

theorem crossingSecond_at_star : crossingSecond star.p = star.r :=
  mul_div_cancel_left₀ _ (crossing_room crossingNoise).ne'

/-- The first label already has mass `star.q / 2`, so this fixes the
entire message distribution. -/
theorem crossing_second_mass : second n.p star.q (crossingSecond n.p) = crossingMass / 2 := by
  unfold second crossingSecond carried
  rw [mul_div_cancel₀ _ (crossing_room n).ne']

theorem crossing_growth {m : Noise} (up : n.p ≤ m.p) :
    let d := binEntropy m.p - binEntropy n.p
    left m.p star.q (crossingSecond m.p) - left n.p star.q (crossingSecond n.p) ≤ d / 6 ∧
    side m.p star.q - side n.p star.q ≤ d / 6 ∧
    joint m.p star.q (crossingSecond m.p) - joint n.p star.q (crossingSecond n.p) ≤
      -(2 * d / 3) := by
  have h := binEntropy_strictMonoOn.monotoneOn
    ⟨n.pos.le,by linarith [n.small]⟩ ⟨m.pos.le,by linarith [m.small]⟩ up
  have hi : m.p ≤ 1 / 2 := by linarith [m.small]
  have q := crossingFirst_range
  have r := crossingSecond_range n
  have A := carried_growth (a := star.q) ⟨q.1.le,by linarith [q.2]⟩ n.pos hi up
    (show crossingSecond n.p ∈ Ioc (0 : ℝ) (1 / 2) from ⟨r.1,by linarith [r.2]⟩)
  have mass : (1 - (1 - n.p) * star.q) * crossingSecond n.p = crossingMass :=
    mul_div_cancel₀ _ (crossing_room n).ne'
  rw [mass,← crossingSecond] at A
  have B := carried_growth (a := 0) (by norm_num) n.pos hi up
    (show star.q ∈ Ioc (0 : ℝ) (1 / 2) from ⟨q.1,by linarith [q.2]⟩)
  simp only [carried,mul_zero,sub_zero,one_mul,div_one,left_zero] at B
  have a := mul_le_mul_of_nonneg_right r.2.le (sub_nonneg.mpr h)
  have b := mul_le_mul_of_nonneg_right q.2.le (sub_nonneg.mpr h)
  dsimp only
  refine ⟨by linarith only [A,a],by linarith only [B,b],?_⟩
  rw [joint,joint,entropy,entropy,crossing_second_mass,crossing_second_mass]
  linarith only [A,B,a,b]

/-- Below the crossing, one pair puts all three costs above the gate.
The margin is explicit and vanishes exactly at the crossing. -/
theorem crossing_lower (lo : n.p ≤ star.p) :
    binEntropy n.p / 2 + (binEntropy star.p - binEntropy n.p) / 3 ≤
      minCost n.p star.q (crossingSecond n.p) := by
  have h := crossing_growth n (m := crossingNoise) lo
  have d := binEntropy_strictMonoOn.monotoneOn
    ⟨n.pos.le,by linarith [n.small]⟩
    ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩ lo
  dsimp only [crossingNoise] at h
  rw [crossingSecond_at_star,star.costs.1,star.costs.2.1,star.costs.2.2] at h
  rw [minCost,le_min_iff,le_min_iff]
  exact ⟨⟨by linarith only [h.1],by linarith only [h.2.1]⟩,by linarith only [d,h.2.2]⟩

/-- Above the crossing, the same announcement law puts all three costs
below the gate. The constant message can be cheaper at high noise. -/
theorem crossing_upper (hi : star.p ≤ n.p) :
    cost n.p star.q (crossingSecond n.p) ≤
      binEntropy n.p / 2 - (binEntropy n.p - binEntropy star.p) / 3 := by
  have h := crossing_growth crossingNoise (m := n) hi
  have d := binEntropy_strictMonoOn.monotoneOn
    ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩
    ⟨n.pos.le,by linarith [n.small]⟩ hi
  dsimp only [crossingNoise] at h
  rw [crossingSecond_at_star,star.costs.1,star.costs.2.1,star.costs.2.2] at h
  rw [cost,max_le_iff,max_le_iff]
  exact ⟨⟨by linarith only [h.1],by linarith only [h.2.1]⟩,by linarith only [d,h.2.2]⟩

private theorem trials :
    star.q ∈ Icc (0 : ℝ) 1 ∧ crossingSecond n.p ∈ Icc (0 : ℝ) 1 :=
  ⟨⟨crossingFirst_range.1.le,by linarith [crossingFirst_range.2]⟩,
    (crossingSecond_range n).1.le,by linarith [(crossingSecond_range n).2]⟩

/-- An inverse-free strict test below the crossing. Any witness works. -/
theorem below_iff_trial :
    n.p < star.p ↔ ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1,
      binEntropy n.p / 2 < minCost n.p x y := by
  constructor
  · intro h
    have a := binEntropy_strictMonoOn ⟨n.pos.le,by linarith [n.small]⟩
      ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩ h
    exact ⟨_,(trials n).1,_,(trials n).2,lt_of_lt_of_le (by linarith only [a])
      (crossing_lower n h.le)⟩
  rintro ⟨x,hx,y,hy,k⟩
  by_contra! hi
  exact k.not_ge (((pinScore_pinned n hi).sandwich hx hy).1.trans (pinScore_budget n).2)

/-- The reverse strict test uses the greatest of the same three costs. -/
theorem above_iff_trial :
    star.p < n.p ↔ ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1,
      cost n.p x y < binEntropy n.p / 2 := by
  constructor
  · intro h
    have a := binEntropy_strictMonoOn
      ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩
      ⟨n.pos.le,by linarith [n.small]⟩ h
    exact ⟨_,(trials n).1,_,(trials n).2,(crossing_upper n h.le).trans_lt
      (by linarith only [a])⟩
  rintro ⟨x,hx,y,hy,k⟩
  by_contra! lo
  have a := (trial_bracket n hx hy).2
  rw [upperEnd,optimum_eq_pinScore,pinScore_before n lo] at a
  exact k.not_ge (a.trans (min_le_right _ _))

/-- All three trial costs hit the gate together at just one point in the
full domain of noise and mark probabilities. -/
theorem crossing_iff_trial {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (left n.p x y = binEntropy n.p / 2 ∧ side n.p x = binEntropy n.p / 2 ∧
      joint n.p x y = binEntropy n.p / 2) ↔ n.p = star.p ∧ x = star.q ∧ y = star.r := by
  constructor
  · rintro ⟨a,b,j⟩
    have bound : cost n.p x y = binEntropy n.p / 2 := by
      rw [cost,a,b,j,max_self,max_self]
    have h : star.p ≤ n.p := le_of_not_gt fun lo => (lower_before n lo hx hy).ne bound.symm
    have root := pinScore_pinned n h
    have low : binEntropy n.p / 2 ≤ pinScore n := by
      have k := (root.sandwich hx hy).1
      rwa [a,b,j,min_self,min_self] at k
    have p : n.p = star.p := h.antisymm' (le_of_not_gt fun hi =>
      low.not_gt ((root.improves hi).trans_le (min_le_left _ _)))
    have eq := (root.optimal hx hy).mp (bound.trans_le low)
    rw [pinScore_before n p.le,(marks_at_star n p).1,(marks_at_star n p).2] at eq
    exact ⟨p,eq⟩
  rintro ⟨p,rfl,rfl⟩
  rw [p]
  exact star.costs

/-- A test of strict improvement using only the gate and the three
priority costs. The comparison uses the gate even where silence is cheaper. -/
theorem helps_iff_trial :
    Helps n ↔ ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1,
      cost n.p x y < binEntropy n.p / 2 :=
  (helps_iff n).trans (above_iff_trial n)

end Rati.Condensation.NoisyParity.Masks.Priority
