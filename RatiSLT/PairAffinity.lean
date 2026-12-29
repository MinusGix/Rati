/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchDistance
import RatiSLT.CenteredMoments
import RatiSLT.RecordFloor

/-! # Upper bounds on separation for a fixed pair of populations

When the first k-1 moments match, the negative log affinity of one
record is at most a constant times the kth power of its information.
No common atom or lower bound on either mixing density is needed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {u v : ℝ}

def affinity (m : ℕ) (d : ℝ) (μ ν : Population) :=
  bhattacharyya ((records m d).population μ) ((records m d).population ν)

theorem affinity_pos (hd : |d| ≤ 1) (m : ℕ) (μ ν : Population) :
    0 < affinity m d μ ν :=
  (exp_pos _).trans_le (affinity_floor hd m μ ν)

theorem MatchBelow.weak_discrepancy (h : MatchBelow k μ ν) :
    ∃ C > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ m : ℕ, 0 < m → info m d ≤ 1 / 32 →
      exp (-1) * discrepancy m d μ ν ≤ C * info m d ^ k := by
  obtain ⟨c, hc, ht⟩ := h.centered
  refine ⟨c ^ 2 * 2 ^ k * 2 * 16 ^ k, by positivity, ?_⟩
  filter_upwards [ht, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with d h' hd hd' m hm hb
  change 0 < d at hd
  have hu := mean_signal_bound μ
  have hp (a : Row m) : exp (-1) * reference m d (moment 1 μ) a ≤
      (records m d).population μ a := by
    refine le_trans ?_ (centered_floor (by rw [abs_of_pos hd]; exact le_of_lt hd') μ a)
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (reference_pos _ _ _ _).le
  refine le_trans (ProbDist.affinity_deficit (q := (records m d).population ν)
    (reference_pos m d (moment 1 μ)) hp) ?_
  have hi : info m (4*d) = 16 * info m d := by unfold info; ring
  have hd'' : info m (4*d) ≤ 1/2 := by rw [hi]; linarith
  have hh := h' (d * moment 1 μ) (by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le hu)
  rw [reference, reference_expansion_at]
  refine (binomial_distance hm (by positivity) hd'' hh).trans_eq ?_
  simp only [hi, mul_pow, mul_assoc]

private theorem large_budget (hk : 0 < k) {b : ℝ} (hb : 1 / 32 ≤ b) :
    2 * b ≤ (2 * 32 ^ (k-1)) * b ^ k := by
  have hp : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hh := mul_le_mul_of_nonneg_left
    (one_le_pow₀ (by linarith : 1 ≤ 32 * b) (n := k-1)) (by positivity : 0 ≤ 2 * b)
  rw [mul_one, mul_pow] at hh
  refine hh.trans_eq ?_
  conv => rhs; rhs; rw [← Nat.sub_add_cancel hk, pow_succ]
  ring

private theorem small_affinity {A : Type*} [Fintype A] (p q : ProbDist A ℝ)
    (ha : exp (-1) ≤ bhattacharyya p q) :
    exp (-1) ^ 2 * (-log (bhattacharyya p q)) ≤ exp (-1) * p.hellingerSq q := by
  rw [sq, mul_assoc, ProbDist.hellingerSq]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (ProbDist.affinity_log_gap (exp_pos _) ha).trans
    (by linarith [bhattacharyya_le_one p q])

theorem MatchBelow.log_bound (h : MatchBelow k μ ν) (hk : 0 < k) :
    ∃ C > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ m : ℕ,
      -log (affinity m d μ ν) ≤ C * info m d ^ k := by
  obtain ⟨c, hc, ht⟩ := h.weak_discrepancy
  refine ⟨max (c / exp (-1) ^ 2) (2 * 32 ^ (k-1)), by positivity, ?_⟩
  filter_upwards [ht, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with d hh hd hd' m
  change 0 < d at hd
  have hd1 : |d| ≤ 1 := by rw [abs_of_pos hd]; exact le_of_lt hd'
  have hl : exp (-2 * info m d) ≤ affinity m d μ ν := affinity_floor hd1 _ _ _
  have hlog := Real.log_le_log (exp_pos _) hl
  rw [log_exp] at hlog
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [info, Nat.cast_zero, zero_mul, zero_pow hk.ne', mul_zero] at hlog ⊢
    exact neg_nonpos.mpr hlog
  have hp := info_pos hm hd
  rcases le_total (info m d) (1 / 32) with hB | hB
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    have he := (exp_le_exp.mpr (by linarith : -1 ≤ -2 * info m d)).trans hl
    exact (small_affinity _ _ he).trans (hh m hm hB)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact le_trans (by linarith) (large_budget hk hB)

end Rati.SLT.DiscountProbe.FreshPanel
