/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.DilatedSum
import RatiSLTExamples.PowerPanels

/-! # Keeping a fixed fraction of a power-law history

At each order, a fixed fraction of the periods holds a constant
fraction of the budget. A sufficiently high Taylor order makes
the sum of all squared approximation errors finite.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}
variable {α β : ℝ}

theorem PowerPanels.tail_order (h : PowerPanels S α β) (k : ℕ) :
    ∃ q > k, Summable (panelEnergy S α q) := by
  have hp := h.decay_pos
  obtain ⟨q, hq⟩ := exists_nat_gt (max (k : ℝ) ((1 + β) / (2 * α)))
  obtain ⟨hk, ht⟩ := max_lt_iff.mp hq
  rw [div_lt_iff₀ (by positivity)] at ht
  refine ⟨q, by exact_mod_cast hk, ?_⟩
  obtain ⟨L, _, hl⟩ := h.energy_comparison q
  have hs : Summable (fun i : ℕ => (i : ℝ) ^ (β - 2 * α * q)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact (((summable_nat_add_iff 1).mpr hs).mul_left L).of_nonneg_of_le
    (panelEnergy_nonneg _ _ _) fun i => (hl i).2

theorem PowerPanels.prefix (h : PowerPanels S α β) (k : ℕ) (hq : 0 < q) :
    ∃ K > (0 : ℝ), ∀ n, 1 + ∑ i ∈ Finset.range n, panelEnergy S α k i ≤
      K * (1 + ∑ i ∈ Finset.range (n / q), panelEnergy S α k i) := by
  obtain ⟨L, hL, hi⟩ := h.growth
  let r := 2 * q
  have hr : 0 < r := by unfold r; omega
  apply Rati.Math.dilated_sum_bound hq (panelEnergy_nonneg _ _ _)
    (show 0 < L * (r : ℝ) ^ β * L by positivity)
  intro i j hj
  have h₁ : r * i + j + 1 ≤ r * (i + 1) := by rw [Nat.mul_succ]; omega
  have h₂ : i ≤ r * i + j :=
    le_trans (le_mul_of_one_le_left (Nat.zero_le i) hr) (Nat.le_add_right _ _)
  have hs : (S.N (r * i + j) : ℝ) ≤ L * (r : ℝ) ^ β * L * S.N i := by
    apply (hi _).2.trans
    have hu := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((r * i + j + 1 : ℕ) : ℝ))
      (Nat.cast_le.mpr h₁) h.growth_nonneg
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] at hu
    rw [mul_assoc (L * _), mul_assoc L]
    exact mul_le_mul_of_nonneg_left (hu.trans
      (mul_le_mul_of_nonneg_left (hi i).1 (by positivity))) hL.le
  have hd : decay α (r * i + j + 1) ≤ decay α (i + 1) :=
    (strict_decay h.decay_pos).antitone h₂
  unfold panelEnergy
  rw [← mul_assoc]
  have hp := (decay_mem h.decay_pos (r * i + j)).1
  exact mul_le_mul hs (pow_le_pow_left₀ (pow_nonneg hp.le k)
    (pow_le_pow_left₀ hp.le hd k) 2) (sq_nonneg _) (by positivity)

end Rati.SLT.DiscountProbe.FreshPanel
