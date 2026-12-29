/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.VandermondeEstimate
import RatiSLT.ParityContrast

/-! # Reading a moment from a collection of weak responses

Odd moments occur with nonzero coefficients in the mean of one
sign, even moments in the mean product of two. Taylor expansion
at several scales isolates these coefficients uniformly over pairs.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population}
open Real
variable {k j q m : ℕ} {d : ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {v : Fin q → ℝ}

theorem width_coefficient (hk : 0 < k) :
    ∃ p : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesAt (fun z => tanh z ^ width k) p 0 ∧ p.coeff k ≠ 0 := by
  have hd : linkDeriv (width k) k ≠ 0 := by
    rcases Nat.even_or_odd k with he | ho
    · rw [width_even he]
      obtain ⟨r, hr⟩ := he
      rw [show k = 1 + 1 + 2 * (r - 1) by omega]
      exact right_ne_zero_of_mul (linkDeriv_sign (r - 1) 1).ne'
    rw [width_odd ho]
    obtain ⟨r, hr⟩ := ho
    rw [show k = 0 + 1 + 2 * r by omega]
    exact right_ne_zero_of_mul (linkDeriv_sign r 0).ne'
  have ha : AnalyticAt ℝ (fun z => tanh z ^ width k) 0 := (link_analytic 0).pow _
  obtain ⟨p, r, hp⟩ := ha
  refine ⟨p, ⟨r, hp⟩, fun h => hd ?_⟩
  rw [linkDeriv, iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul]
  change k.factorial • p.coeff k = 0
  rw [h, smul_zero]

theorem abs_moment_le_one (k : ℕ) (μ : Population) : |moment k μ| ≤ 1 := by
  have hh (x : Signal) : ‖x.val ^ k‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (signal_bound x)
  simpa only [moment, power, populationMean, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (μ : Measure Signal))
      (f := fun x => x.val ^ k) (.of_forall hh)

theorem moment_gap_le (k : ℕ) (μ ν : Population) : |moment k μ - moment k ν| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (abs_moment_le_one _ _) (abs_moment_le_one _ _)).trans_eq
    one_add_one_eq_two)

/-- The same polynomial coefficients serve all sampling nodes.
Only the evaluation points vary. -/
theorem scaled_responses (hp : HasFPowerSeriesAt (fun z => tanh z ^ j) p 0)
    (hv : ∀ i, v i ∈ Ioc 0 1) :
    ∃ c > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ μ ν : Population, ∀ i,
      |(∑ l : Fin q, v i ^ l.val *
        (d ^ l.val * p.coeff l.val * (moment l.val μ - moment l.val ν))) -
        (linkedMoment (v i * d) j μ - linkedMoment (v i * d) j ν)| ≤ c * d ^ q := by
  obtain ⟨c, hc, he⟩ := linked_taylor hp q
  obtain ⟨b, hb, hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨2 * c, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
    with d hd hd' μ ν i
  change 0 < d at hd
  have h := hi (show v i * d ∈ Ioo 0 b from
    ⟨mul_pos (hv i).1 hd, (mul_le_of_le_one_left hd.le (hv i).2).trans_lt hd'⟩)
  have h₁ := abs_le.mp (h μ)
  have h₂ := abs_le.mp (h ν)
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos (hv i).1 hd).le
    (mul_le_of_le_one_left hd.le (hv i).2) q) hc.le
  simp only [mul_pow, mul_assoc, Finset.sum_range] at h₁ h₂ hu
  simp only [mul_sub, mul_assoc, Finset.sum_sub_distrib, abs_le]
  constructor <;> linarith

end Rati.SLT.DiscountProbe.FreshPanel
