/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReports

/-!
# The first contrast never cancels for a mixed question

The two linked moments have disjoint Taylor supports. A question
with two nonzero coefficients therefore sees the first differing
moment of any two populations, no matter how late it occurs.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

variable {k j : ℕ} {μ ν : Population} {Q : Question}

theorem wrong_parity (h : Odd (k + j)) : linkDeriv j k = 0 := by
  induction k generalizing j with
  | zero =>
    obtain ⟨r, hr⟩ := h
    exact linkDeriv_below (by omega)
  | succ k ih =>
    cases j with
    | zero => simp [linkDeriv, iteratedDeriv_const]
    | succ j =>
      obtain ⟨r, hr⟩ := h
      rw [linkDeriv_step, ih (show Odd (k + j) from ⟨r-1, by omega⟩),
        ih (show Odd (k + (j+2)) from ⟨r, by omega⟩), sub_zero, mul_zero]

theorem mixed.derivative (h : mixed Q) (hk : 0 < k) :
    linear Q * linkDeriv 1 k + quadratic Q * linkDeriv 2 k ≠ 0 := by
  obtain ⟨j, ha, hb, hc⟩ := short_link_derivative hk
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have he : linkDeriv 1 k = 0 := wrong_parity ⟨r, by omega⟩
    have : j = 2 := by
      have : j ≠ 1 := by rintro rfl; contradiction
      omega
    subst j
    rw [he, mul_zero, zero_add]
    exact mul_ne_zero h.2 hc
  have he : linkDeriv 2 k = 0 := wrong_parity ⟨r+1, by omega⟩
  have : j = 1 := by
    have : j ≠ 2 := by rintro rfl; contradiction
    omega
  subst j
  rw [he, mul_zero, add_zero]
  exact mul_ne_zero h.1 hc

theorem linked_limit (h : MatchBelow k μ ν) (j : ℕ) :
    Tendsto (fun d => (linkedMoment d j μ - linkedMoment d j ν) / d ^ k)
      (𝓝[>] (0 : ℝ)) (𝓝 ((linkDeriv j k / k.factorial) * (moment k μ - moment k ν))) := by
  have ha : AnalyticAt ℝ (fun z => tanh z ^ j) 0 := (link_analytic 0).pow j
  obtain ⟨p, r, hp⟩ := ha
  obtain ⟨C, _, hc⟩ := h.contrast (p := p) (j := j) ⟨r, hp⟩
  have he : linkDeriv j k / k.factorial = p.coeff k := by
    rw [linkDeriv, iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul]
    change (k.factorial • p.coeff k) / _ = _
    rw [nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]
  rw [he, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun d => C * d) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hc] with d hd hh
    change 0 < d at hd
    rw [Real.norm_eq_abs, div_sub' (pow_ne_zero _ hd.ne'), abs_div, abs_of_pos (pow_pos hd _),
      div_le_iff₀ (by positivity), mul_assoc]
    rwa [pow_succ', mul_comm _ (d ^ k)] at hh
  have hh : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using hh.const_mul C

theorem mixed.limit (h : mixed Q) (hk : 0 < k)
    (ha : MatchBelow k μ ν) (hne : moment k μ ≠ moment k ν) :
    ∃ a : ℝ, a ≠ 0 ∧ Tendsto (fun d => (yes Q d μ true - yes Q d ν true) / d ^ k)
      (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have ht := ((linked_limit ha 1).const_mul (linear Q)).add
    ((linked_limit ha 2).const_mul (quadratic Q))
  refine ⟨_, ?_, ht.congr ?_⟩
  · rw [← mul_assoc, ← mul_assoc, ← add_mul, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact mul_ne_zero (div_ne_zero (h.derivative hk) (by positivity)) (sub_ne_zero.mpr hne)
  intro d
  rw [probability, probability]
  ring

theorem mixed.contrast (h : mixed Q) (hk : 0 < k)
    (ha : MatchBelow k μ ν) (hne : moment k μ ≠ moment k ν) :
    ∃ c > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), c * d ^ k ≤ |yes Q d μ true - yes Q d ν true| := by
  obtain ⟨a, hne', ht⟩ := h.limit hk ha hne
  have hp := abs_pos.mpr hne'
  refine ⟨|a| / 2, half_pos hp, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ht.abs.eventually (lt_mem_nhds (half_lt_self hp))]
    with d hd hh
  change 0 < d at hd
  rw [abs_div, abs_of_pos (pow_pos hd _), lt_div_iff₀ (pow_pos hd _)] at hh
  exact hh.le

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
