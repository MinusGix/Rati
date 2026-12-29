/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchMatching

/-! # Moment matching survives a shift of reference

For a reference tilt at most d in magnitude, each power lost in
the binomial expansion brings its own power of d. The bound is
uniform in the order after enlarging d by a constant factor.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {u v : ℝ}
variable {t C : ℝ}

theorem centered_expansion (t d : ℝ) (j : ℕ) (μ : Population) :
    centeredMoment t d j μ = (∑ l ∈ Finset.range (j+1),
      linkedMoment d l μ * (-tanh t)^(j-l) * j.choose l) * cosh t ^ j := by
  simp only [centeredMoment, centerLink, mul_pow, sub_eq_add_neg, add_pow]
  rw [integral_mul_const, integral_finsetSum _
    (fun l _ => ((linked_integrable d l μ).mul_const _).mul_const _)]
  simp_rw [integral_mul_const]
  rfl

private theorem shifted_power (hd : 0 < d) (hd' : d ≤ 1) (ht : |t| ≤ d)
    (hc : 0 ≤ C) {l : ℕ} (hl : l ≤ j) {z : ℝ} (hz : |z| ≤ C * d ^ max k l) :
    |z * (-tanh t) ^ (j-l)| ≤ C * d ^ max k j := by
  rw [abs_mul, abs_pow, abs_neg]
  refine (mul_le_mul hz (pow_le_pow_left₀ (abs_nonneg _)
    ((tanh_abs_le _).trans ht) _) (by positivity) (by positivity)).trans ?_
  rw [mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hd.le hd' (by omega)) hc

theorem centered_bound (hd : 0 < d) (hd' : d ≤ 1) (ht : |t| ≤ d) (ht' : cosh t ≤ 2)
    (hc : 0 ≤ C) (h : ∀ l, |linkedMoment d l μ - linkedMoment d l ν| ≤ C * d ^ max k l)
    (j : ℕ) :
    |centeredMoment t d j μ - centeredMoment t d j ν| ≤ C * (4*d) ^ max k j := by
  have hs : ∑ l ∈ Finset.range (j+1), (j.choose l : ℝ) = 2^j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [centered_expansion, centered_expansion, ← sub_mul, abs_mul, abs_pow,
    abs_of_pos (cosh_pos _), ← Finset.sum_sub_distrib]
  refine le_trans (b := (C * d ^ max k j * 2^j) * 2^j) ?_ ?_
  · refine mul_le_mul ?_ (pow_le_pow_left₀ (cosh_pos t).le ht' _) (by positivity)
      (by positivity)
    rw [← hs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    rw [← sub_mul, ← sub_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (j.choose l) : 0 ≤ (j.choose l : ℝ))]
    exact mul_le_mul_of_nonneg_right
      (shifted_power hd hd' ht hc (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) (h l))
      (Nat.cast_nonneg _)
  rw [mul_assoc _ (2^j), ← mul_pow, show (2:ℝ)*2 = 4 by norm_num,
    mul_pow, mul_comm ((4:ℝ) ^ max k j), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (le_max_right _ _)) (by positivity)

theorem MatchBelow.centered (h : MatchBelow k μ ν) :
    ∃ C > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ t, |t| ≤ d → ∀ j,
      |centeredMoment t d j μ - centeredMoment t d j ν| ≤ C * (4*d) ^ max k j := by
  obtain ⟨c, hc, hh⟩ := h.all_orders
  have hs : ∀ᶠ d in 𝓝 (0 : ℝ), cosh d < 2 :=
    (continuous_cosh.tendsto 0).eventually (gt_mem_nhds (by norm_num))
  refine ⟨c, hc, ?_⟩
  filter_upwards [hh, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hs,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with d hx hd he hd' t ht j
  exact centered_bound hd (le_of_lt hd') ht
    ((cosh_le_cosh.mpr (ht.trans (le_abs_self d))).trans he.le) hc.le hx j

end Rati.SLT.DiscountProbe.FreshPanel
