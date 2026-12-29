/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PairAffinity

/-! # Squared distances relative to a biased record law

The comparison holds at any reference signal. The loss from
changing the reference stays bounded while the total information
in an individual record stays bounded.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}
variable {t : ℝ}

theorem centeredMoment_bound (hd : 0 ≤ d) (ht : |t| ≤ d) (j : ℕ) (μ : Population) :
    |centeredMoment t d j μ| ≤ (2 * d * cosh d) ^ j := by
  have h : ∀ᵐ x ∂(μ : Measure Signal),
      ‖centerLink t (d * x.val) ^ j‖ ≤ (2 * d * cosh d) ^ j := by
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [centerLink, abs_mul, abs_of_pos (cosh_pos _)]
    refine mul_le_mul ?_ (cosh_le_cosh.mpr (ht.trans (le_abs_self _)))
      (cosh_pos _).le (by positivity)
    apply (abs_sub _ _).trans
    rw [two_mul]
    apply add_le_add _ ((tanh_abs_le t).trans ht)
    refine (tanh_abs_le _).trans ?_
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_of_le_one_right hd (signal_bound x)
  simpa only [centeredMoment, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const h

private theorem link_exponential (d : ℝ) :
    (2 * d * cosh d) ^ 2 + 1 ≤ exp (5 * d ^ 2) := by
  have he := pow_le_pow_left₀ (cosh_pos d).le (cosh_le_exp_half_sq d) 2
  rw [sq (exp _), ← exp_add, add_halves] at he
  calc
    _ ≤ 4 * d ^ 2 * exp (d ^ 2) + exp (d ^ 2) := by
      rw [mul_pow, mul_pow]
      exact add_le_add (by norm_num; gcongr) (one_le_exp (sq_nonneg _))
    _ = (4 * d ^ 2 + 1) * exp (d ^ 2) := by ring
    _ ≤ exp (4 * d ^ 2) * exp (d ^ 2) :=
      mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- A bound on the squared difference of record densities under any
reference tilt between the two extreme signals. -/
theorem reference_bound (m : ℕ) (hd : 0 ≤ d) (ht : |t| ≤ d) (μ ν : Population) :
    ((choice t).iid m).referenceDistance ((records m d).population μ)
      ((records m d).population ν) ≤ 4 * exp (5 * info m d) := by
  let L := 2 * d * cosh d
  calc
    _ ≤ 4 * (L ^ 2 + 1) ^ m := by
      rw [reference_expansion_at, add_pow, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hh : |centeredMoment t d j μ - centeredMoment t d j ν| ≤ 2 * L ^ j := by
        rw [two_mul]
        exact (abs_sub _ _).trans (add_le_add (centeredMoment_bound hd ht _ _)
          (centeredMoment_bound hd ht _ _))
      refine (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hh.trans (le_abs_self _)))
        (Nat.cast_nonneg _)).trans_eq ?_
      rw [one_pow, mul_one, mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2]
      ring
    _ ≤ 4 * exp (5 * d ^ 2) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (link_exponential d) m)
        (by norm_num)
    _ = _ := by rw [← exp_nat_mul, info]; congr 2; ring

/-- At weak signals we also keep the factor from matching the first
k-1 moments. The exponential controls any stronger records. -/
theorem MatchBelow.reference_bound (h : MatchBelow k μ ν) :
    ∃ C > (0 : ℝ), ∀ {m : ℕ}, 0 < m → ∀ {d : ℝ}, 0 < d → ∀ {t : ℝ}, |t| ≤ d →
      ((choice t).iid m).referenceDistance ((records m d).population μ)
        ((records m d).population ν) ≤ C * (exp (5 * info m d) * min 1 (info m d) ^ k) := by
  obtain ⟨c, hc, ht⟩ := h.centered
  obtain ⟨b, hb, ha⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  change 0 < b at hb
  let u := min (1 / 32) (b ^ 2)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 / 32 := min_le_left _ _
  let A := c ^ 2 * 2 ^ k * 2 * 16 ^ k
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max A (4 / u ^ k), by positivity, fun {m} hm {d} hd {t} ht => ?_⟩
  have hi := info_pos hm hd
  rcases lt_or_ge (info m d) u with hw | hw
  · have hdb : d < b := by
      have hh : d ^ 2 < b ^ 2 :=
        (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hm : 1 ≤ (m : ℝ))).trans_lt
          (hw.trans_le (min_le_right _ _))
      nlinarith only [hb, hh]
    have hh := ha (show d ∈ Ioo 0 b from ⟨hd, hdb⟩) t ht
    have he : info m (4 * d) = 16 * info m d := by unfold info; ring
    have hle : info m (4 * d) ≤ 1 / 2 := by rw [he]; linarith
    rw [reference_expansion_at, min_eq_right (by linarith : info m d ≤ 1)]
    refine (binomial_distance hm (by positivity) hle hh).trans ?_
    rw [he, mul_pow, ← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (le_max_left A _).trans (le_mul_of_one_le_right (by positivity)
      (one_le_exp (by positivity)))
  have hh : u ≤ min 1 (info m d) := le_min (by linarith) hw
  have hl := mul_le_mul (le_max_right A (4 / u ^ k))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hh k) (exp_pos (5 * info m d)).le)
    (by positivity) (by positivity)
  rw [mul_left_comm, div_mul_cancel₀ _ (by positivity : u ^ k ≠ 0), mul_comm _ 4] at hl
  exact (FreshPanel.reference_bound m hd.le ht μ ν).trans hl

end Rati.SLT.DiscountProbe.FreshPanel
