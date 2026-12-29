/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchMoments

/-! # A uniform mean square bound for population moments

In the weak regime the kth population moment needs one factor of
the per-person information per order. Once that information is
large, the accuracy of sampling the population itself limits the rate.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k : ℕ} {d : ℝ}

variable {N : ℕ}

/-- The effective panel size for estimating moment k. -/
def effective (k m N : ℕ) (d : ℝ) := N * (min 1 (info m d)) ^ k

theorem info_pos (hm : 0 < m) (hd : 0 < d) : 0 < info m d := by
  unfold info
  positivity

theorem effective_pos (k : ℕ) (hm : 0 < m) (hN : 0 < N) (hd : 0 < d) :
    0 < effective k m N d :=
  mul_pos (by positivity) (pow_pos (lt_min one_pos (info_pos hm hd)) _)

theorem effective_le (k m N : ℕ) (d : ℝ) : effective k m N d ≤ N := by
  have : 0 ≤ info m d := by unfold info; positivity
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀
    (le_min zero_le_one this) (min_le_left _ _))

theorem block_size (hk : 0 < k) (hm : k ≤ m) :
    (m : ℝ) ≤ 2 * k * ((m / k : ℕ) : ℝ) := by
  have hh := Nat.mul_le_mul_left k (Nat.div_pos hm hk)
  rw [Nat.mul_one] at hh
  have : m ≤ 2 * k * (m / k) := by
    rw [mul_assoc]
    have hu := Nat.mod_add_div m k
    have hv := Nat.mod_lt m hk
    omega
  exact_mod_cast this

theorem block_noise (hk : 0 < k) (hm : k ≤ m) (hd : 0 < d) :
    (1 + (info (m / k) d)⁻¹) * min 1 (info m d) ≤ 1 + 2 * k := by
  have hp := info_pos (Nat.div_pos hm hk) hd
  rw [add_mul, one_mul]
  refine add_le_add (min_le_left _ _) ?_
  rw [inv_mul_le_iff₀ hp]
  refine (min_le_right _ _).trans ?_
  rw [info, info, mul_comm _ (2 * (k : ℝ)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (block_size hk hm) (sq_nonneg _)

/-- An unbiased table for the scaled response moment, with a
second-moment bound simultaneous over all populations. -/
theorem block_guarantee (hk : 0 < k) (hm : k ≤ m) (hd : 0 < d) :
    ∃ t : Row m → ℝ, (∀ x : Signal, ((records m d).law x).expect t = response d x ^ k) ∧
      ∀ μ : Population, ((records m d).population μ).expect (fun a => t a ^ 2) *
        min 1 (info m d) ^ k ≤ (1 + 2 * k) ^ k := by
  obtain ⟨t, ht⟩ := block_table hk hm hd
  refine ⟨t, fun x => (ht x).1, fun μ => ?_⟩
  let p := (records m d).population μ
  have hs : p.expect (fun a => t a ^ 2) ≤ (1 + (info (m / k) d)⁻¹) ^ k := by
    let f := fun x => ((records m d).law x).expect (fun a => t a ^ 2)
    have hi : Integrable f (μ : Measure Signal) :=
      integrable_finsetSum _ fun a _ => ((records m d).integrable _ a).mul_const _
    rw [show p = (records m d).average (μ : Measure Signal) from rfl, average_expect]
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hi (integrable_const _) (fun x => (ht x).2)
  have hp := info_pos (hk.trans_le hm) hd
  have hq := info_pos (Nat.div_pos hm hk) hd
  refine (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ min 1 (info m d) ^ k)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (block_noise hk hm hd) _

/-- The panel mean square error of the table t. -/
def risk (m N : ℕ) (d : ℝ) (μ : Population) (t : Row m → ℝ) (a : ℝ) :=
  (((records m d).population μ).iid N).expect
    (fun w => (ProbDist.sampleAverage t w - a) ^ 2)

theorem moment_score (hk : 0 < k) (hm : k ≤ m) (hd : 0 < d) (hN : 0 < N) :
    ∃ t : Row m → ℝ, ∀ μ : Population,
      risk m N d μ t (moment k μ) ≤
        (1 + 2 * k) ^ k / effective k m N d + (k * d ^ 2) ^ 2 := by
  obtain ⟨t, ht, hs⟩ := block_guarantee hk hm hd
  refine ⟨t, fun μ => ?_⟩
  let p := (records m d).population μ
  have hb : |p.expect t - moment k μ| ≤ k * d ^ 2 := by
    apply score_bias μ (power_integrable k μ)
    exact fun x => by rw [ht x]; exact power_bias hd x k
  refine (p.sample_mse t hN (moment k μ)).trans (add_le_add ?_
    (sq_le_sq.mpr (hb.trans (le_abs_self _))))
  have hn : (0 : ℝ) < N := by positivity
  rw [div_le_div_iff₀ hn (effective_pos k (hk.trans_le hm) hN hd), effective,
    mul_left_comm, mul_comm _ (N : ℝ)]
  exact mul_le_mul_of_nonneg_left (hs μ) hn.le

end Rati.SLT.DiscountProbe.FreshPanel
