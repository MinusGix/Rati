/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelTransition
import Rati.Condensation.ParityTrialCosts

/-!
# Rational bounds for the separate-message transition

Below the transition both trial costs exceed the full-bit cost.
Above it both are smaller. The two signs suffice by monotonicity.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Rati.Condensation.Bracket

/-- A single candidate works for the two strict comparisons. -/
def low : ℚ := 0.089119332154477213
def high : ℚ := 0.089119332154477215
def trial : ℚ := 0.2222086992147942643

private theorem at_low {n : Noise} (p : n.p = low) : n.p < threshold.p := by
  have ok : trial ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  obtain ⟨_,s,j,_⟩ := Trial.cost_estimates p ok ok
  have t := binary_spec (Trial.noise_mem p)
  apply (comparison n).2.2.mp
  refine lt_of_lt_of_le ?_ (balanced_window n (q := trial) (by norm_num [trial])).1
  rw [p]
  exact lt_min (t.lt s (by decide +kernel)) (t.lt j (by decide +kernel))

private theorem at_high {n : Noise} (p : n.p = high) : threshold.p < n.p := by
  have ok : trial ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  obtain ⟨_,s,j,_⟩ := Trial.cost_estimates p ok ok
  have t := binary_spec (Trial.noise_mem p)
  apply (comparison n).1.mp
  refine lt_of_le_of_lt (balanced_window n (q := trial) (by norm_num [trial])).2 ?_
  rw [p]
  exact max_lt (s.lt t (by decide +kernel)) (j.lt t (by decide +kernel))

private def bottom : Noise := ⟨low,by norm_num [low],by norm_num [low]⟩
private def top : Noise := ⟨high,by norm_num [high],by norm_num [high]⟩

theorem bracket : threshold.p ∈ Ioo (low : ℝ) high :=
  ⟨at_low (n := bottom) rfl,at_high (n := top) rfl⟩

def costLo : ℚ := 0.300495530327994185
def costHi : ℚ := 0.300495530327994191

theorem cost_bracket : value threshold ∈ Ioo (costLo : ℝ) costHi := by
  rw [before le_rfl]
  have h (n : Noise) : n.p ∈ Icc (0 : ℝ) 2⁻¹ := ⟨n.pos.le,by linarith [n.small]⟩
  have l := binEntropy_strictMonoOn (h bottom) (h threshold) bracket.1
  have u := binEntropy_strictMonoOn (h threshold) (h top) bracket.2
  obtain ⟨lo,_⟩ := binary_spec (Trial.noise_mem (n := bottom) (p := low) rfl)
  obtain ⟨_,hi⟩ := binary_spec (Trial.noise_mem (n := top) (p := high) rfl)
  have a : (costLo : ℝ) < (Bracket.binary low).lo := Rat.cast_lt.mpr (by decide +kernel)
  have b : ((Bracket.binary high).hi : ℝ) < costHi := Rat.cast_lt.mpr (by decide +kernel)
  exact ⟨(a.trans_le lo).trans l,(u.trans_le hi).trans b⟩

def markLo : ℚ := 0.222208699214794262
def markHi : ℚ := 0.222208699214794267

theorem mark_bracket : balanced threshold ∈ Ioo (markLo : ℝ) markHi := by
  have l : markLo ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have h : markHi ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  obtain ⟨_,a,b,_⟩ := Trial.cost_estimates (n := top) (p := high) rfl l l
  obtain ⟨_,c,d,_⟩ := Trial.cost_estimates (n := bottom) (p := low) rfl h h
  refine ⟨lt_trans ?_ (balanced_strict threshold (m := top) bracket.2),
    lt_trans (balanced_strict bottom (m := threshold) bracket.1) ?_⟩
  · exact (balance_sign top (Trial.unit l)).1.mp (sub_neg.mpr (a.lt b (by decide +kernel)))
  exact (balance_sign bottom (Trial.unit h)).2.2.mp (sub_pos.mpr (d.lt c (by decide +kernel)))

end Rati.Condensation.NoisyParity.Masks.Parallel
