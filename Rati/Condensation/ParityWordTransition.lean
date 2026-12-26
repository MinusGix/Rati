/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWordBand

/-!
# A sharp threshold even at the scale of the second term
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Silence
open Real Set TwoReader Masks Rati.Learning

open Weak Filter Topology

private def Rapid (f : ℕ → ℝ) :=
  ∀ d : ℕ, Tendsto (fun k : ℕ => (k:ℝ)^d * f k) atTop (𝓝 0)

variable {f g : ℕ → ℝ}

private theorem Rapid.add (a : Rapid f) (b : Rapid g) : Rapid (fun k => f k + g k) := by
  intro d
  simpa only [mul_add,zero_add] using (a d).add (b d)

private theorem Rapid.scale (a : Rapid f) (c : ℝ) : Rapid (fun k => c * f k) := by
  intro d
  simpa only [mul_zero,mul_left_comm c] using (a d).const_mul c

private theorem Rapid.index (a : Rapid f) : Rapid (fun k => k * f k) := by
  intro d
  simpa only [pow_succ,mul_assoc] using a (d+1)

private theorem Rapid.root (a : Rapid f) : Rapid (fun k => √(f k)) := by
  intro d
  have h : ∀ k : ℕ, (k:ℝ)^d * √(f k) = √((k:ℝ)^(d*2) * f k) := by
    intro k
    rw [sqrt_mul (by positivity),pow_mul,sqrt_sq (by positivity)]
  simp_rw [h]
  simpa only [sqrt_zero] using (a (d*2)).sqrt

private theorem Rapid.affine (a : Rapid f) : Rapid (fun k => (k*log 2 + 1) * f k) := by
  simpa only [add_mul,one_mul,mul_assoc] using (a.scale (log 2)).index.add a

private theorem mass_rapid : Rapid wordMass :=
  fun d => tendsto_pow_const_mul_const_pow_of_lt_one d (by norm_num) (by norm_num)

private theorem entropy_rapid : Rapid (fun k => binEntropy (wordMass k)) := by
  intro d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (mass_rapid.affine d) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact mul_nonneg (by positivity) (binEntropy_nonneg (mass_range hk).1.le
      (mass_range hk).2.le)
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact mul_le_mul_of_nonneg_left ((entropy_bounds hk).2.trans_eq (mul_comm _ _)) (by positivity)

private theorem slack_rapid : Rapid (fun k => slack k (wordMass k)) := by
  have a := (entropy_rapid.index.scale 2).root
  simpa only [slack,mul_assoc] using (a.root.add a).add (entropy_rapid.scale 3)

/-- The uncertainty about the normalized threshold shrinks faster
than any inverse power of the word length. -/
theorem width_rapid (d : ℕ) :
    Tendsto (fun k : ℕ => (k:ℝ)^d * width k) atTop (𝓝 0) :=
  (mass_rapid.add slack_rapid.affine) d

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  simpa only [pow_zero,one_mul] using width_rapid 0

/-- Thus the critical constant for k(2ᵏ I − log 2) is 1.
This applies even to a different source at every length. -/
theorem transition {n : ℕ → Noise} {c : ℝ}
    (lim : Tendsto (fun k => position (n k) k) atTop (𝓝 c)) :
    (c < 1 → ∀ᶠ k in atTop, blockValue (square (n k)) read k = k * information (n k)) ∧
    (1 < c → ∀ᶠ k in atTop, blockValue (square (n k)) read k < k * information (n k)) := by
  constructor
  · intro h
    have t := (lim.add width_zero).eventually (gt_mem_nhds (show c+0 < 1 by linarith))
    filter_upwards [t,eventually_gt_atTop 0] with k a hk
    exact (sharp_bracket (n k) hk).1 (lt_sub_iff_add_lt.mpr a)
  intro h
  filter_upwards [lim.eventually (lt_mem_nhds h),eventually_gt_atTop 0] with k a hk
  exact (sharp_bracket (n k) hk).2 (le_of_lt a)

end Rati.Condensation.NoisyParity.Words.Silence
