/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortionDominance
import Rati.Condensation.ParityBlockNumbers
import Rati.Condensation.ParityDistortionSplit

/-!
# Equal accuracy or equal cost at the one-pair crossing
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

open Rati.Condensation.Bracket Priority

private theorem binary_low {q v : ℚ} (h : q ∈ Ioo (0 : ℚ) 1 ∧ v < (binary q).lo) :
    (v : ℝ) < binEntropy q :=
  ((Rat.cast_lt (K := ℝ)).mpr h.2).trans_le (binary_spec h.1).1

private theorem binary_high {q v : ℚ} (h : q ∈ Ioo (0 : ℚ) 1 ∧ (binary q).hi < v) :
    binEntropy q < (v : ℝ) :=
  (binary_spec h.1).2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr h.2)

theorem gate_at_star :
    cost star.p (star.p/2) ∈ Ioo (0.16044187554685 : ℝ) 0.16044187554686 := by
  have a := binary_low (q := 0.07947784143705807) (v := 0.277492223419924) (by decide +kernel)
  have b := binary_high (q := 0.07947784143705808) (v := 0.277492223419926) (by decide +kernel)
  norm_num only [Rat.cast_ofScientific,Rat.cast_ofNat] at a b
  obtain ⟨m,p⟩ := Trial.peak_precise
  have mem : star.p/2 ∈ Icc (0 : ℝ) (2⁻¹) := by constructor <;> linarith only [p.1,p.2]
  have l := a.trans_le (binEntropy_strictMonoOn.monotoneOn (by constructor <;> norm_num)
    mem (by linarith only [p.1]))
  have r : binEntropy (star.p/2) < 0.277492223419926 := by
    norm_num
    refine lt_of_le_of_lt ?_ b
    exact binEntropy_strictMonoOn.monotoneOn mem (by constructor <;> norm_num)
      (by linarith only [p.2])
  change cost crossingNoise.p (crossingNoise.p/2) ∈ _
  rw [(at_gate crossingNoise).1,show crossingNoise.p = star.p from rfl]
  constructor <;> linarith only [m.1,m.2,l,r]

/-- At the optimal one-pair budget, this is the least achievable
limiting error of words. The decoder can only use the shared slot. -/
theorem error_at_star :
    ∃ t ∈ Ioo (0.0571195040112 : ℝ) 0.0571195040114,
      IsLeast {u | 0 ≤ u ∧ Predictable crossingNoise (optimum crossingNoise) u} t := by
  have a := binary_high (q := 0.0571195040112) (v := 0.2189670494832) (by decide +kernel)
  have b := binary_low (q := 0.0571195040114) (v := 0.2189670494836) (by decide +kernel)
  norm_num only [Rat.cast_ofScientific,Rat.cast_ofNat] at a b
  obtain ⟨m,p⟩ := Trial.peak_precise
  have pc : crossingNoise.p = star.p := rfl
  have fee : optimum crossingNoise = binEntropy star.p / 2 := by
    rw [optimum_eq_pinScore,pinScore_before crossingNoise pc.le,pc]
  obtain ⟨t,h,eq⟩ := intermediate_value_Ioo (by norm_num :
      (0.0571195040112 : ℝ) ≤ 0.0571195040114) (f := binEntropy) (by fun_prop)
      (show binEntropy star.p / 2 ∈ Ioo _ _ by constructor <;> linarith only [m.1,m.2,a,b])
  have mem : t ∈ Icc 0 crossingNoise.p := by constructor <;> linarith only [h.1,h.2,p.1,pc]
  have rate : cost crossingNoise.p t = optimum crossingNoise := by
    rw [low_cost crossingNoise (by linarith only [h.2,p.1,pc,(split_mem crossingNoise).1]),
      fee,pc,eq]
    ring
  refine ⟨t,h,⟨mem.1,(cost_iff crossingNoise mem.1).mpr rate.le⟩,?_⟩
  intro u hu
  by_contra! lt
  have up := (cost_iff crossingNoise hu.1).mp hu.2
  exact (falls crossingNoise ⟨hu.1,lt.le.trans mem.2⟩ mem lt).not_ge (up.trans_eq rate.symm)

end Rati.Condensation.NoisyParity.Words.Distortion
