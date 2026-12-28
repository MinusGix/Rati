/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.GainSaddle

/-! # The saddle in units of relative price

The free choice of budget costs nothing at the least favorable price.
Conversely a single robust budget attains the game value against that
price and strictly exceeds it against every other positive price.
-/

noncomputable section
namespace Rati.Learning
open Set Filter
open scoped Topology

variable {p m b z : ℝ}
variable {k : ℝ}

def priceWeight (k : ℝ) := k ^ 2 / (1 + k ^ 2)

def priceGain (p k b : ℝ) := powerDeficit p b / k + k * Real.negMulLog b

def leastPrice (p : ℝ) :=
  Real.sqrt (balancedWeight p / (1 - balancedWeight p))

theorem priceWeight_mem (hk : 0 < k) : priceWeight k ∈ Ioo (0 : ℝ) 1 :=
  ⟨by unfold priceWeight; positivity,
    (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ zero_lt_one)⟩

theorem priceWeight_root (hk : 0 < k) : rootMix (priceWeight k) = k / (1 + k ^ 2) := by
  have hh := sub_pos.mpr (priceWeight_mem hk).2
  rw [rootMix, Real.sqrt_eq_iff_mul_self_eq
    (mul_nonneg (priceWeight_mem hk).1.le hh.le) (by positivity)]
  unfold priceWeight
  field_simp
  ring

theorem priceGain_eq (hk : 0 < k) (p b : ℝ) :
    priceGain p k b = gainCurve p (priceWeight k) b / rootMix (priceWeight k) := by
  rw [priceWeight_root hk, priceGain, gainCurve, priceWeight]
  field_simp
  ring

theorem priceWeight_injective {k' : ℝ} (hk : 0 < k) (hk' : 0 < k')
    (he : priceWeight k = priceWeight k') : k = k' := by
  rw [priceWeight, priceWeight, div_eq_div_iff (by positivity) (by positivity)] at he
  have hh : k ^ 2 = k' ^ 2 := by linarith only [he]
  exact le_antisymm ((sq_le_sq₀ hk.le hk'.le).mp hh.le) ((sq_le_sq₀ hk'.le hk.le).mp hh.ge)

variable (hp : 0 < p)
include hp

theorem leastPrice_pos : 0 < leastPrice p := by
  obtain ⟨hl, hr⟩ := (balancedWeight_spec hp).1
  exact Real.sqrt_pos.mpr (div_pos hl (sub_pos.mpr hr))

theorem leastPrice_weight : priceWeight (leastPrice p) = balancedWeight p := by
  obtain ⟨hl, hr⟩ := (balancedWeight_spec hp).1
  have hh := sub_pos.mpr hr
  rw [priceWeight, leastPrice, Real.sq_sqrt (div_pos hl hh).le, one_add_div hh.ne',
    sub_add_cancel, div_div_div_cancel_right₀ hh.ne', div_one]

theorem leastPrice_formula :
    leastPrice p = Real.sqrt (powerDeficit p (robustShare p) /
      Real.negMulLog (robustShare p)) := by
  have hm := sub_pos.mpr (balancedWeight_spec hp).1.2
  have hh := (entropy_pos (robustShare_mem hp)).ne'
  rw [leastPrice]
  congr 1
  rw [div_eq_div_iff hm.ne' hh, mul_comm (powerDeficit _ _)]
  exact (sub_eq_zero.mp (balancedWeight_spec hp).2).symm

theorem leastPrice_upper (hb : b ∈ Icc (0 : ℝ) 1) :
    priceGain p (leastPrice p) b ≤ leastGap p := by
  rw [priceGain_eq (leastPrice_pos hp), leastPrice_weight hp,
    div_le_iff₀ (rootMix_pos (balancedWeight_spec hp).1), ← leastGap_eq hp]
  exact ((gain_family hp).best _).2 hb

theorem leastPrice_upper_eq (hb : b ∈ Icc (0 : ℝ) 1) :
    priceGain p (leastPrice p) b = leastGap p ↔ b = robustShare p := by
  rw [priceGain_eq (leastPrice_pos hp), leastPrice_weight hp,
    div_eq_iff (rootMix_pos (balancedWeight_spec hp).1).ne', ← leastGap_eq hp]
  refine ⟨fun he => ?_, fun he => by rw [he]; rfl⟩
  apply Eq.symm
  exact (gain_family hp).best_eq (Ioo_subset_Icc_self (balancedWeight_spec hp).1) hb
    fun _ hx => (((gain_family hp).best _).2 hx).trans_eq he.symm

theorem robust_lower (hk : 0 < k) : leastGap p ≤ priceGain p k (robustShare p) := by
  rw [priceGain_eq hk, le_div_iff₀ (rootMix_pos (priceWeight_mem hk))]
  exact leastGap_le hp (Ioo_subset_Icc_self (priceWeight_mem hk))

theorem robust_lower_eq (hk : 0 < k) :
    priceGain p k (robustShare p) = leastGap p ↔ k = leastPrice p := by
  rw [priceGain_eq hk, div_eq_iff (rootMix_pos (priceWeight_mem hk)).ne',
    robust_eq_iff hp (Ioo_subset_Icc_self (priceWeight_mem hk)), ← leastPrice_weight hp]
  exact ⟨priceWeight_injective hk (leastPrice_pos hp), congrArg _⟩

theorem gain_saddle (hb : b ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    priceGain p (leastPrice p) b ≤ leastGap p ∧ leastGap p ≤ priceGain p k (robustShare p) :=
  ⟨leastPrice_upper hp hb, robust_lower hp hk⟩

/-- A scalar equation for computing the robust budget. -/
theorem robustShare_iff (hb : b ∈ Ioo (0 : ℝ) 1) :
    b = robustShare p ↔
      Real.negMulLog b * (1 - (p + 1) * b ^ p) +
        powerDeficit p b * (-Real.log b - 1) = 0 := by
  let d := powerDeficit p b
  let e := Real.negMulLog b
  let m := d / (d + e)
  have hd : 0 < d := deficit_pos hp hb
  have he : 0 < e := entropy_pos hb
  have hm : m ∈ Icc (0 : ℝ) 1 := ⟨by unfold m; positivity,
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right he.le)⟩
  have ht : (1 - m) * d = m * e := by unfold m; field_simp; ring
  have hh : gainSlope p m b = 0 ↔ e * (1 - (p + 1) * b ^ p) + d * (-Real.log b - 1) = 0 := by
    rw [gainSlope, show 1 - m = e / (d + e) by unfold m; field_simp; ring]
    unfold m
    field_simp
    rw [mul_zero]
  rw [← hh, ← best_iff_slope hp hm hb.1]
  constructor
  · intro h
    have hc := (robust_eq_iff hp hm).mp
      ((guarantee_eq_iff hp hm (Ioo_subset_Icc_self (robustShare_mem hp))).mpr
        (by rw [← h]; exact ht))
    rw [hc]
    exact h.symm
  intro h
  have hc := (balance_unique hp hm).mp (by
    simp only [gainBalance, h]
    exact sub_eq_zero.mpr ht)
  rw [hc] at h
  exact h.symm

end Rati.Learning
