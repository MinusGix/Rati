/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelRare

/-!
# A single-atom test wherever silence is the unmasked choice
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader Words.Silence

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V}

private theorem half_mem : log 2 / 2 ∈ Ioo (0 : ℝ) (log 2) :=
  have h := log_pos (by norm_num : (1:ℝ) < 2)
  ⟨half_pos h,half_lt_self h⟩

/-- The unmasked benchmark changes from a bit to silence here. -/
def pivot : Noise := (noise_of_entropy half_mem).choose

theorem pivot_eq : binEntropy pivot.p = log 2 / 2 := (noise_of_entropy half_mem).choose_spec

theorem flip_lt (up : n.p < m.p) : binEntropy n.p < binEntropy m.p :=
  binEntropy_strictMonoOn ⟨n.pos.le,by linarith only [n.small]⟩
    ⟨m.pos.le,by linarith only [m.small]⟩ up

theorem flip_le (up : n.p ≤ m.p) : binEntropy n.p ≤ binEntropy m.p :=
  binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le,by linarith only [n.small]⟩
    ⟨m.pos.le,by linarith only [m.small]⟩ up

theorem plain_bit (lo : n.p ≤ pivot.p) : plain n = binEntropy n.p := by
  have h := (flip_le lo).trans_eq pivot_eq
  exact min_eq_left (by linarith only [h])

theorem plain_silence (hi : pivot.p ≤ n.p) : plain n = log 2 - binEntropy n.p := by
  have h := pivot_eq.symm.trans_le (flip_le hi)
  exact min_eq_right (by linarith only [h])

theorem threshold_lt_pivot : threshold.p < pivot.p := by
  apply (comparison pivot).1.mp
  exact (symmetric_info pivot).trans_eq (by linarith only [pivot_eq])

/-- Once silence is the unmasked optimum, marking the rarest
private atom at either end suffices whenever any pair can save. -/
theorem high_iff (hi : pivot.p ≤ n.p) :
    Wins n μ ν ↔ side n.p (leastAtom μ ν) < log 2 - binEntropy n.p := by
  refine ⟨fun h => (rare_necessary h).trans_eq (plain_silence hi),?_⟩
  intro h
  have small := least_range μ ν
  have j : joint n.p (leastAtom μ ν) 0 < log 2 - binEntropy n.p := by
    refine (joint_strict_left n zero_lt_one (mem_Iic.mpr zero_le_one)
      (mem_Iic.mpr small.2) small.1).trans_eq ?_
    simp [joint,Priority.left,entropy,second,side]
  have z : side n.p 0 < log 2 - binEntropy n.p := by
    rw [show side n.p 0 = 0 by simp [side]]
    exact (side_positive n small).trans h
  rw [Wins,Beats,plain_silence hi]
  rcases le_total (μ.p (smallest μ)) (ν.p (smallest ν)) with a|b
  · have eq : leastAtom μ ν = μ.p (smallest μ) := min_eq_left a
    rw [eq] at h j
    exact ⟨_,marks n (atom_hasEvent μ _) (Weak.HasEvent.empty ν),max_lt (max_lt z h) j⟩
  have eq : leastAtom μ ν = ν.p (smallest ν) := min_eq_right b
  rw [eq] at h j
  rw [joint_swap] at j
  exact ⟨_,marks n (Weak.HasEvent.empty μ) (atom_hasEvent ν _),max_lt (max_lt h z) j⟩

theorem side_mono (up : n.p ≤ m.p) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    side n.p q ≤ side m.p q := by
  simpa only [left_zero] using left_noise up (q := 0) ⟨le_rfl,zero_le_one⟩ hq

end Rati.Condensation.NoisyParity.Masks.Parallel
