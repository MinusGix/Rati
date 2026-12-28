/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.GainBalance

/-! # The unique saddle for unknown relative price

The robust budget maximizes twice the geometric mean of the two
gains. A single least favorable price witnesses sharpness against
all budgets. Equality in either direction identifies the optimizer.
-/

noncomputable section
namespace Rati.Learning
open Set Filter
open scoped Topology

variable {p m b z : ℝ}

variable (hp : 0 < p)
include hp

theorem leastGap_eq :
    bestGain (gainCurve p (balancedWeight p)) = leastGap p * rootMix (balancedWeight p) := by
  obtain ⟨hm, he⟩ := balancedWeight_spec hp
  exact (guarantee_eq_iff hp (Ioo_subset_Icc_self hm)
    (Ioo_subset_Icc_self (robustShare_mem hp))).mpr (sub_eq_zero.mp he)

theorem leastGap_le (hm : m ∈ Icc (0 : ℝ) 1) :
    leastGap p * rootMix m ≤ gainCurve p m (robustShare p) :=
  guarantee hp hm (Ioo_subset_Icc_self (robustShare_mem hp))

theorem leastGap_best (hm : m ∈ Icc (0 : ℝ) 1) :
    leastGap p * rootMix m ≤ bestGain (gainCurve p m) :=
  (leastGap_le hp hm).trans (((gain_family hp).best m).2
    (Ioo_subset_Icc_self (robustShare_mem hp)))

theorem robust_eq_iff (hm : m ∈ Icc (0 : ℝ) 1) :
    gainCurve p m (robustShare p) = leastGap p * rootMix m ↔ m = balancedWeight p := by
  refine ⟨fun he => ?_, fun he => by rw [he]; exact leastGap_eq hp⟩
  have hb := robustShare_mem hp
  have h₁ := (guarantee_eq_iff hp hm (Ioo_subset_Icc_self hb)).mp he
  have h₂ : (1 - balancedWeight p) * powerDeficit p (robustShare p) =
      balancedWeight p * Real.negMulLog (robustShare p) :=
    sub_eq_zero.mp (balancedWeight_spec hp).2
  apply mul_right_cancel₀ (add_pos (deficit_pos hp hb) (entropy_pos hb)).ne'
  linarith only [h₁, h₂]

theorem leastGap_best_iff (hm : m ∈ Icc (0 : ℝ) 1) :
    bestGain (gainCurve p m) = leastGap p * rootMix m ↔ m = balancedWeight p := by
  refine ⟨fun he => ?_, fun he => he.symm ▸ leastGap_eq hp⟩
  apply (robust_eq_iff hp hm).mp
  exact le_antisymm ((((gain_family hp).best m).2
    (Ioo_subset_Icc_self (robustShare_mem hp))).trans_eq he) (leastGap_le hp hm)

theorem leastGap_max (hb : b ∈ Icc (0 : ℝ) 1) : guaranteedGain p b ≤ leastGap p := by
  have hm := (balancedWeight_spec hp).1
  apply le_of_mul_le_mul_right _ (rootMix_pos hm)
  rw [← leastGap_eq hp]
  exact (guarantee hp (Ioo_subset_Icc_self hm) hb).trans (((gain_family hp).best _).2 hb)

theorem leastGap_max_iff (hb : b ∈ Icc (0 : ℝ) 1) :
    guaranteedGain p b = leastGap p ↔ b = robustShare p := by
  refine ⟨fun he => ?_, fun he => by rw [he]; rfl⟩
  have hm := Ioo_subset_Icc_self (balancedWeight_spec hp).1
  apply Eq.symm
  apply (gain_family hp).best_eq hm hb
  intro x hx
  have hl := guarantee hp hm hb
  rw [he, ← leastGap_eq hp] at hl
  exact (((gain_family hp).best _).2 hx).trans hl

theorem balance_unique (hm : m ∈ Icc (0 : ℝ) 1) :
    gainBalance p m = 0 ↔ m = balancedWeight p := by
  refine ⟨fun he => ?_, fun he => he.symm ▸ (balancedWeight_spec hp).2⟩
  have hb := ((gain_family hp).best m).1
  have hh := (guarantee_eq_iff hp hm hb).mpr (sub_eq_zero.mp he)
  apply (leastGap_best_iff hp hm).mp
  exact le_antisymm (hh.trans_le
    (mul_le_mul_of_nonneg_right (leastGap_max hp hb) (rootMix_mem hm).1)) (leastGap_best hp hm)

end Rati.Learning
