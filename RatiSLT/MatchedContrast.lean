/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordContrast
import RatiSLT.PooledSeparation

/-! # Uniform discrimination bounds for a moment-matched pair

Small mismatches use log affinity. Away from zero a nonempty
record contributes a positive amount to the capped budget, while
its triangular discrimination is at most two.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}

private theorem MatchBelow.small_record (h : MatchBelow k μ ν) (hk : 0 < k) :
    ∃ C ≥ (2 : ℝ), ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ m,
      recordContrast m d μ ν ≤ C * min 1 (info m d) ^ k := by
  obtain ⟨c, hc, he⟩ := h.log_bound hk
  refine ⟨2 + 4 * c, by linarith, ?_⟩
  filter_upwards [he] with d hd m
  rcases le_total (info m d) 1 with hb | hb
  · rw [min_eq_right hb]
    have hl : recordContrast m d μ ν ≤ 4 * -log (affinity m d μ ν) :=
      ProbDist.triangular_le_log _ _ (record_affinity_positive _ _ _ _)
    have hp : 0 ≤ info m d := by unfold info; positivity
    linarith only [hl, hd m, pow_nonneg hp k]
  rw [min_eq_left hb, one_pow, mul_one]
  exact (ProbDist.triangular_le_two _ _).trans (by linarith)

/-- A fixed pair matching the lower moments admits one comparison
constant for all record lengths and all real mismatches. -/
theorem MatchBelow.record_bound (h : MatchBelow k μ ν) (hk : 0 < k) :
    ∃ C > 0, ∀ m d, recordContrast m d μ ν ≤ C * min 1 (info m d) ^ k := by
  obtain ⟨c, hc, he⟩ := h.small_record hk
  obtain ⟨b, hb, ha⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  change 0 < b at hb
  let u := min 1 (b ^ 2)
  have hu : 0 < u := by unfold u; positivity
  let C := c + 2 / u ^ k
  have hC : 0 < C := by
    have : 0 < c := by linarith
    unfold C
    positivity
  refine ⟨C, hC, fun m d => ?_⟩
  have hp : 0 ≤ min 1 (info m d) ^ k := by unfold info; positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [recordContrast_empty]
    exact mul_nonneg hC.le hp
  rcases eq_or_ne d 0 with rfl | hd
  · rw [recordContrast_zero]
    exact mul_nonneg hC.le hp
  rcases lt_or_ge |d| b with ht | ht
  · have hf := ha (show |d| ∈ Ioo 0 b from ⟨abs_pos.mpr hd, ht⟩) m
    rw [recordContrast_abs, info, sq_abs] at hf
    exact hf.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp)
  have hl : u ≤ min 1 (info m d) := by
    apply min_le_min_left
    have hs := pow_le_pow_left₀ hb.le ht 2
    rw [sq_abs] at hs
    exact hs.trans (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hm))
  have hh := mul_le_mul (show 2 / u ^ k ≤ C from le_add_of_nonneg_left (by linarith))
    (pow_le_pow_left₀ hu.le hl k) (by positivity) hC.le
  rw [div_mul_cancel₀ _ (by positivity : u ^ k ≠ 0)] at hh
  exact (ProbDist.triangular_le_two _ _).trans hh

end Rati.SLT.DiscountProbe.FreshPanel
