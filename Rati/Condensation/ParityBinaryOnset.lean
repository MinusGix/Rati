/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryDrift

/-!
# Which fixed binary biases help immediately at the second crossing?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

open Diagonal
variable {n : Noise} {μ : Law Bool}

/-- Any saving near the threshold requires a mask atom close to
the optimal mark, with a penalty linear in the displacement. -/
theorem binary_stability (cap : n.p ≤ 0.16011) (win : Weak.CanSave n μ μ) :
    ∃ b, commonValue Bool n.p + |μ.p b - bias n| / 64 ≤ fixedValue n μ μ := by
  obtain ⟨_,_,_,_,_,s,_,push,_,eq⟩ := fixed_minimum n μ μ
  rw [raw_worst] at eq
  have high := (binary_canSave_iff n).mp ⟨μ,win⟩
  rw [binaryOnset_eq_crossing] at high
  have c := eq.trans_lt (fixed_lt_iff.mpr win)
  rw [binary_value cap,← eq]
  exact Binary.stability ⟨high.le,cap⟩ push c.le (Rise.heavy_of_lt push c)

/-- Uniform localization even if the bias and encoder vary with the
noise. The bound is in probability units on both axes. -/
theorem binary_location (cap : n.p ≤ 0.16011) (win : Weak.CanSave n μ μ) :
    ∃ b, |μ.p b - gateMark crossing| < 168 * (n.p - crossing.p) := by
  obtain ⟨b,z⟩ := binary_stability cap win
  have high := (binary_canSave_iff n).mp ⟨μ,win⟩
  rw [binaryOnset_eq_crossing] at high
  have band : Binary.Anchor.Band n := ⟨high.le,cap⟩
  have near := z.trans_lt (fixed_lt_iff.mpr win)
  rw [binary_value cap] at near
  refine ⟨b,(abs_sub_le (μ.p b) (bias n) (gateMark crossing)).trans_lt ?_⟩
  change _ + |bias n - Binary.Anchor.rate| < _
  rw [abs_of_nonpos (sub_nonpos.mpr (Binary.Anchor.ceiling high.le))]
  linarith only [near,band.saving,high,Binary.Anchor.bias_drop high.le]

/-- The same ordered tests with the same common atom work throughout
the interval, with no need to change the bias. -/
theorem critical_canSave (atom : ∃ b, μ.p b = gateMark crossing)
    (high : crossing.p < n.p) (cap : n.p ≤ 0.17) : Weak.CanSave n μ μ := by
  obtain ⟨b,e⟩ := atom
  have t := atom_hasEvent μ b
  rw [e] at t
  have growth : crossing.target < n.target := by
    rw [target_eq n cap,Binary.Anchor.gate]
    exact div_lt_div_of_pos_right (binEntropy_strictMonoOn
      ⟨crossing.pos.le,by linarith [crossing.small]⟩ ⟨n.pos.le,by linarith [n.small]⟩ high)
      (by norm_num)
  have pos : 0 < 1 - 2 * gateMark crossing := by linarith only [(gateMark_spec crossing).1.2]
  exact fixed_lt_iff.mp (sub_pos.mp
    ((mul_pos pos (sub_pos.mpr growth)).trans_le (critical_saving t t high.le cap)))

/-- Fixed common binary laws have their own exact onset test.
Only the critical bias and its complement pass. -/
theorem binary_onset_iff :
    (∀ ε : ℝ, 0 < ε → ∃ n : Noise, n.p ∈ Ioo crossing.p (crossing.p + ε) ∧
        Weak.CanSave n μ μ) ↔ ∃ b, μ.p b = gateMark crossing := by
  constructor
  · intro h
    by_contra! miss
    let d (b : Bool) := |μ.p b - gateMark crossing|
    have pos (b) : 0 < d b := abs_pos.mpr (sub_ne_zero.mpr (miss b))
    obtain ⟨b,hb⟩ := Finite.exists_min d
    obtain ⟨m,hm,k⟩ := h _ (lt_min (sub_pos.mpr Binary.Anchor.narrow.2)
      (div_pos (pos b) (by norm_num : (0:ℝ) < 168)))
    have high := lt_min_iff.mp (show m.p - crossing.p < _ from sub_lt_iff_lt_add'.mpr hm.2)
    obtain ⟨i,hi⟩ := binary_location (by linarith only [high.1]) k
    exact (hb i).not_gt (hi.trans (by linarith only [high.2]))
  intro atom ε pos
  obtain ⟨p,a,b⟩ := exists_between (lt_min (lt_add_of_pos_right crossing.p pos) before_17)
  obtain ⟨u,v⟩ := lt_min_iff.mp b
  let m : Noise := ⟨p,crossing.pos.trans a,by linarith⟩
  exact ⟨m,⟨a,u⟩,critical_canSave atom a v.le⟩

end Rati.Condensation.NoisyParity.Masks
