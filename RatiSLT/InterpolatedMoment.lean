/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScaledResponses

/-! # Bounding moment gaps using several scales

Use a Vandermonde inverse on the Taylor polynomial of a short
record response. Its degree may exceed the moment of interest.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population}
open Real
variable {k j q m : ℕ} {d : ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {v : Fin q → ℝ}

def responseEnergy (v : Fin q → ℝ) (j : ℕ) (d : ℝ) (μ ν : Population) :=
  ∑ i, (linkedMoment (v i * d) j μ - linkedMoment (v i * d) j ν) ^ 2

theorem responseEnergy_nonneg (v : Fin q → ℝ) (j : ℕ) (d : ℝ) (μ ν : Population) :
    0 ≤ responseEnergy v j d μ ν := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem local_interpolation (hk : 0 < k) (hq : k < q)
    (hv : ∀ i, v i ∈ Ioc 0 1) (hi : Function.Injective v) :
    ∃ C > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ μ ν : Population,
      (moment k μ - moment k ν) ^ 2 * (d ^ k) ^ 2 ≤
        C * ((d ^ q) ^ 2 + responseEnergy v (width k) d μ ν) := by
  obtain ⟨p, hp, hne⟩ := width_coefficient hk
  obtain ⟨c, hc, he⟩ := scaled_responses hp hv
  obtain ⟨A, hA, hu⟩ := Rati.Math.vandermonde_stable hi ⟨k, hq⟩
  have hp' := sq_pos_of_ne_zero hne
  refine ⟨A * (1 + q * c ^ 2) / (p.coeff k) ^ 2, by positivity, ?_⟩
  filter_upwards [he] with d hd μ ν
  have h := hu (fun l => d ^ l.val * p.coeff l.val * (moment l.val μ - moment l.val ν))
    (fun i => linkedMoment (v i * d) (width k) μ - linkedMoment (v i * d) (width k) ν)
    (c * d ^ q) (hd μ ν)
  rw [div_mul_eq_mul_div, le_div_iff₀ hp']
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · dsimp
    ring
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  have hn := responseEnergy_nonneg v (width k) d μ ν
  unfold responseEnergy at *
  linarith only [sq_nonneg (d ^ q), mul_nonneg
    (show 0 ≤ (q : ℝ) * c ^ 2 by positivity) hn]

/-- No agreement of lower moments is required. The constant is
uniform in the mismatch and the populations. -/
theorem interpolated_moment (hk : 0 < k) (hq : k < q)
    (hv : ∀ i, v i ∈ Ioc 0 1) (hi : Function.Injective v) :
    ∃ C > 0, ∀ d ∈ Ioc (0 : ℝ) 1, ∀ μ ν : Population,
      (moment k μ - moment k ν) ^ 2 * (d ^ k) ^ 2 ≤
        C * ((d ^ q) ^ 2 + responseEnergy v (width k) d μ ν) := by
  obtain ⟨C, hC, he⟩ := local_interpolation hk hq hv hi
  obtain ⟨b, hb, ha⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  change 0 < b at hb
  refine ⟨C + 4 / (b ^ q) ^ 2, by positivity, fun d hd μ ν => ?_⟩
  have hn := responseEnergy_nonneg v (width k) d μ ν
  rcases lt_or_ge d b with h | h
  · exact (ha (show d ∈ Ioo 0 b from ⟨hd.1, h⟩) μ ν).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hl : (b ^ q) ^ 2 ≤ (d ^ q) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hb.le q) (pow_le_pow_left₀ hb.le h q) 2
  have ht : (moment k μ - moment k ν) ^ 2 ≤ 4 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (moment_gap_le k μ ν) 2).trans_eq (by norm_num)
  have hu := mul_le_of_le_one_right (sq_nonneg (moment k μ - moment k ν))
    (pow_le_one₀ (pow_nonneg hd.1.le k) (pow_le_one₀ hd.1.le hd.2) (n := 2))
  apply (hu.trans ht).trans
  have hh := mul_le_mul (le_add_of_nonneg_left hC.le) (hl.trans (le_add_of_nonneg_right hn))
    (sq_nonneg _) (show 0 ≤ C + 4 / (b ^ q) ^ 2 by positivity)
  rwa [div_mul_cancel₀ _ (by positivity : (b ^ q) ^ 2 ≠ 0)] at hh

end Rati.SLT.DiscountProbe.FreshPanel
