/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ForwardEntropyUpper

/-! # The budget shortfall for deleting a spike

Removing the spike entirely costs −log(1−p). A candidate
with mass q saves at least q below that cost if q ≤ p.
For small p the saving is bounded above by a q + exp(−a)
for every a, even when q exceeds p.
-/

noncomputable section
namespace Rati.SLT.BinaryEntropy
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
variable {p q x y a t r : ℝ}

theorem deletion_identity (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    -log (1 - p) - divergence q p =
      q * (-log (1 - p) - log (q / p)) - (1 - q) * log (1 - q) := by
  rcases hq.2.eq_or_lt with h|h
  · rw [h, divergence, sub_self]
    ring
  rw [divergence, log_div (sub_pos.mpr h).ne' (sub_pos.mpr hp.2).ne']
  ring

theorem deletion_saving (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Icc 0 p) :
    q ≤ -log (1 - p) - divergence q p := by
  have hh := hq.2.trans_lt hp.2
  have h₁ : p ≤ -log (1 - p) - log (q / p) := by
    have he := log_nonpos (div_nonneg hq.1 hp.1.le) ((div_le_one hp.1).mpr hq.2)
    linarith only [he, log_le_sub_one_of_pos (sub_pos.mpr hp.2)]
  have h₂ : log (1 - q) ≤ -q := by
    linarith only [log_le_sub_one_of_pos (sub_pos.mpr hh)]
  rw [deletion_identity hp ⟨hq.1, hh.le⟩]
  nlinarith only [mul_le_mul_of_nonneg_left (hq.2.trans h₁) hq.1,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hh.le)]

theorem deletion_bound (hp : p ∈ Ioo (0 : ℝ) 1) (hh : p ≤ 1 / 2)
    (hq : q ∈ Icc (0 : ℝ) 1) (a : ℝ) :
    -log (1 - p) - divergence q p ≤ q * a + exp (-a) := by
  rcases hq.1.eq_or_lt with h|h
  · rw [← h, at_zero hp, sub_self, zero_mul, zero_add]
    exact (exp_pos _).le
  have hs := mass_log_lower hq.1 (exp_pos (-a))
  rw [log_div h.ne' (exp_pos _).ne', log_exp] at hs
  have hu := mass_log_lower (sub_nonneg.mpr hq.2) one_pos
  rw [div_one] at hu
  have he := log_le_log hp.1 (show p ≤ 1 - p by linarith)
  rw [deletion_identity hp hq, log_div h.ne' hp.1.ne']
  linarith only [hs, hu, mul_le_mul_of_nonneg_left he hq.1]

def deficit (p r : ℝ) := max (-log (1 - p) - r) 0

def lowerBound (p r a : ℝ) := max ((deficit p r - exp (-a)) / a) 0

theorem forward_lower (hp : p ∈ Ioo (0 : ℝ) 1) (hh : p ≤ 1 / 2)
    (hq : q ∈ Icc (0 : ℝ) 1) (h : divergence q p ≤ r) (ha : 0 < a) :
    lowerBound p r a ≤ q := by
  rw [lowerBound, max_le_iff, div_le_iff₀ ha, sub_le_iff_le_add]
  exact ⟨max_le ((sub_le_sub_left h _).trans (deletion_bound hp hh hq a))
    (add_nonneg (mul_nonneg hq.1 ha.le) (exp_pos _).le), hq.1⟩

theorem forward_reduce (hp : p ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r) :
    divergence (min p (deficit p r)) p ≤ r := by
  rcases le_total p (deficit p r) with h|h
  · rwa [min_eq_left h, at_center]
  rw [min_eq_right h]
  have he := deletion_saving hp ⟨show 0 ≤ deficit p r from le_max_right _ _, h⟩
  linarith only [le_max_left (-log (1 - p) - r) 0, show max (-log (1 - p) - r) 0 ≤ _
    from he]

end Rati.SLT.BinaryEntropy
