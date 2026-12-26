/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTransport

/-!
# Moving the three priority costs at fixed announcement probabilities
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

variable {n m : Noise} {x y : ℝ}

private theorem carry_single (up : n.p ≤ m.p)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    let z := carried x ((1-(1-n.p)*x)*y) m.p
    z ∈ Icc (0 : ℝ) y ∧
      left m.p x z - left n.p x y ≤ y * (binEntropy m.p - binEntropy n.p) := by
  rcases hy.1.eq_or_lt with h|h
  · simp [← h,carried,left]
  have room : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  exact ⟨Ioc_subset_Icc_self (carried_bounds room n.pos up ⟨h,hy.2⟩),
    carried_growth room n.pos (by linarith [m.small]) up ⟨h,hy.2⟩⟩

/-- Raise the noise at fixed announcement law. For each singleton the
growth is bounded by its own mark probability times the change in flip
entropy. The unused fraction bounds the fall in the joint term. -/
theorem carry_trial (up : n.p ≤ m.p)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    let z := carried x ((1-(1-n.p)*x)*y) m.p
    let d := binEntropy m.p - binEntropy n.p
    z ∈ Icc (0 : ℝ) y ∧
      left m.p x z - left n.p x y ≤ y*d ∧
      side m.p x - side n.p x ≤ x*d ∧
      joint m.p x z - joint n.p x y ≤ -(1-x-y)*d := by
  obtain ⟨hz,a⟩ := carry_single up hx hy
  have b := (carry_single up (by norm_num : (0 : ℝ) ∈ Icc 0 (1 / 2)) hx).2
  simp only [carried,mul_zero,sub_zero,one_mul,div_one,left_zero] at b
  refine ⟨hz,a,b,?_⟩
  have room : 0 < 1-(1-m.p)*x := by linarith only [hx.2,mul_nonneg m.pos.le hx.1]
  have same : second m.p x (carried x ((1-(1-n.p)*x)*y) m.p) = second n.p x y := by
    unfold second carried
    rw [mul_div_cancel₀ _ room.ne']
  rw [joint,joint,entropy,entropy,same]
  linarith only [a,b]

/-- For marks at most a half, even keeping the marks unchanged at higher
noise lowers the joint cost at least as much as the carried comparison. -/
theorem joint_noise_drop (up : n.p ≤ m.p)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    joint m.p x y ≤ joint n.p x y - (1-x-y)*(binEntropy m.p - binEntropy n.p) := by
  obtain ⟨hz,_,_,j⟩ := carry_trial up hx hy
  refine ((joint_strict_right m (by linarith [hx.2] : x < 1)).antitoneOn
    (mem_Iic.mpr (by linarith [hz.2,hy.2])) (mem_Iic.mpr (by linarith [hy.2])) hz.2).trans ?_
  linarith only [j]

theorem joint_noise (up : n.p ≤ m.p)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    joint m.p x y ≤ joint n.p x y := by
  have d := binEntropy_strictMonoOn.monotoneOn
    ⟨n.pos.le,by linarith [n.small]⟩ ⟨m.pos.le,by linarith [m.small]⟩ up
  exact (joint_noise_drop up hx hy).trans (sub_le_self _
    (mul_nonneg (by linarith [hx.2,hy.2]) (sub_nonneg.mpr d)))

end Rati.Condensation.NoisyParity.Masks.Priority
