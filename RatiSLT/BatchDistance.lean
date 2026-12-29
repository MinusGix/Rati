/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchMatching

/-! # An order-k upper bound on single-record separation -/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

private theorem geometric_weight {B : ℝ} (hb : B ∈ Icc (0 : ℝ) (1 / 2)) (k j : ℕ) :
    B ^ max k j ≤ B ^ k * 2 ^ k * (1 / 2) ^ j := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (le_max_left k j)
  have hj := (le_max_right k j).trans_eq hl
  rw [hl, pow_add]
  calc
    _ ≤ B ^ k * (1 / 2) ^ l := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb.1 hb.2 l) (pow_nonneg hb.1 _)
    _ = B ^ k * 2 ^ k * (1 / 2) ^ (k + l) := by
      rw [pow_add, mul_assoc, ← mul_assoc ((2 : ℝ) ^ k) _ _, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
      (mul_nonneg (pow_nonneg hb.1 _) (by positivity))

private theorem single_term {C z : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hb : info m d ≤ 1 / 2) (hz : |z| ≤ C * d ^ max k j) :
    m.choose j * z ^ 2 ≤ C ^ 2 * (info m d ^ k * 2 ^ k) * (1 / 2) ^ j := by
  have h₁ : (m.choose j : ℝ) ≤ (m : ℝ) ^ max k j := by
    exact_mod_cast (Nat.choose_le_pow m j).trans (Nat.pow_le_pow_right hm (le_max_right k j))
  calc
    _ ≤ (m : ℝ) ^ max k j * (C * d ^ max k j) ^ 2 :=
      mul_le_mul h₁ (sq_le_sq.mpr (hz.trans (le_abs_self _))) (sq_nonneg _) (by positivity)
    _ = C ^ 2 * info m d ^ max k j := by
      rw [info, mul_pow, mul_pow, ← pow_mul, mul_comm (max k j) 2, pow_mul]
      ring
    _ ≤ _ := by
      rw [mul_assoc (C ^ 2)]
      exact mul_le_mul_of_nonneg_left (geometric_weight ⟨(info_pos hm hd).le, hb⟩ k j)
        (sq_nonneg _)

/-- Uniform summation whenever the order-j difference is bounded
by a constant times d to the larger of k and j. -/
theorem binomial_distance {z : ℕ → ℝ} {c : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hb : info m d ≤ 1 / 2) (hx : ∀ j, |z j| ≤ c * d ^ max k j) :
    ∑ j ∈ Finset.range (m+1), m.choose j * (z j)^2 ≤ c ^ 2 * 2 ^ k * 2 * info m d ^ k := by
  refine (Finset.sum_le_sum (s := Finset.range (m + 1))
    (fun j _ => single_term hm hd hb (hx j))).trans ?_
  rw [← Finset.mul_sum]
  have hs : ∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
    linarith [geom_sum_mul (1 / 2 : ℝ) (m + 1),
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m + 1)]
  have hp := info_pos hm hd
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

/-- The same constant works for every record length in the weak
regime, even when the number of actions diverges. -/
theorem MatchBelow.distance (h : MatchBelow k μ ν) :
    ∃ C > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ m : ℕ, 0 < m → info m d ≤ 1 / 2 →
      (fair m).referenceDistance ((records m d).population μ) ((records m d).population ν) ≤
        C * info m d ^ k := by
  obtain ⟨c, hc, ht⟩ := h.all_orders
  refine ⟨c ^ 2 * 2 ^ k * 2, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ht] with d hd hx m hm hb
  change 0 < d at hd
  rw [reference_expansion]
  exact binomial_distance hm hd hb hx

end Rati.SLT.DiscountProbe.FreshPanel
