/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchKernel

/-! # Matching low moments in weak Boltzmann records

The observable mean is tanh(d x). Matching powers of x does not
exactly match powers of this mean. An analytic remainder estimate
controls this difference to the required order in d.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

/-- The populations agree on all orders strictly below k. -/
def MatchBelow (k : ℕ) (μ ν : Population) : Prop :=
  ∀ j < k, moment j μ = moment j ν

private theorem partial_sum (p : FormalMultilinearSeries ℝ ℝ ℝ) (k : ℕ) (d x : ℝ) :
    p.partialSum k (d * x) = ∑ j ∈ Finset.range k, (d ^ j * p.coeff j) * x ^ j := by
  unfold FormalMultilinearSeries.partialSum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_pow]
  ring

private theorem partial_mean (p : FormalMultilinearSeries ℝ ℝ ℝ) (k : ℕ) (d : ℝ)
    (μ : Population) :
    (∫ x, p.partialSum k (d * x.val) ∂(μ : Measure Signal)) =
      ∑ j ∈ Finset.range k, (d ^ j * p.coeff j) * moment j μ := by
  simp_rw [partial_sum]
  rw [integral_finsetSum _ (f := fun j (x : Signal) => (d ^ j * p.coeff j) * x.val ^ j)
    (fun j _ => (power_integrable j μ).const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  rfl

private theorem partial_bias (p : FormalMultilinearSeries ℝ ℝ ℝ) (j k : ℕ) (d b : ℝ)
    (μ : Population) (hh : ∀ x : Signal, |tanh (d * x.val) ^ j - p.partialSum k (d * x.val)| ≤ b) :
    |linkedMoment d j μ - ∑ l ∈ Finset.range k, (d ^ l * p.coeff l) * moment l μ| ≤ b := by
  have hi : Integrable (fun x : Signal => p.partialSum k (d * x.val)) (μ : Measure Signal) :=
    ((p.partialSum_continuous k).comp
    (continuous_const.mul (continuous_subtype_val (p := fun x => x ∈ ProductModel.unitInterval)) :
      Continuous (fun x : Signal => d * x.val))).integrable_of_hasCompactSupport
        (μ := (μ : Measure Signal)) (.of_compactSpace _)
  rw [linkedMoment, ← partial_mean, ← integral_sub (linked_integrable d j μ) hi, ← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (μ := (μ : Measure Signal))
    (f := fun x => tanh (d * x.val) ^ j - p.partialSum k (d * x.val))
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hh x))
  simpa using hb

/-- A Taylor approximation with one error bound for all populations. -/
theorem linked_taylor {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt (fun z => tanh z ^ j) p 0) (k : ℕ) :
    ∃ c > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ ρ : Population,
      |linkedMoment d j ρ - ∑ l ∈ Finset.range k, d ^ l * p.coeff l * moment l ρ| ≤
        c * d ^ k := by
  obtain ⟨c, hc, he⟩ := (hp.isBigO_sub_partialSum_pow k).exists_pos
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp he.bound
  refine ⟨c, hc, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with d hd hd'
  change 0 < d at hd
  have hh (x : Signal) : |tanh (d * x.val) ^ j - p.partialSum k (d * x.val)| ≤ c * d ^ k := by
    have hx : |d * x.val| ≤ d := by
      rw [abs_mul, abs_of_pos hd]
      exact mul_le_of_le_one_right hd.le (signal_bound x)
    have ht := hb (y := d * x.val) (by
      rw [dist_zero_right, Real.norm_eq_abs]; exact hx.trans_lt hd')
    simp only [zero_add, Real.norm_eq_abs, abs_pow, abs_abs] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) hc.le)
  exact fun ρ => partial_bias p j k d _ ρ hh

theorem MatchBelow.linked (h : MatchBelow k μ ν) (j : ℕ) :
    ∃ C > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ),
      |linkedMoment d j μ - linkedMoment d j ν| ≤ C * d ^ k := by
  have ha : AnalyticAt ℝ (fun z => tanh z ^ j) 0 := (link_analytic _).pow j
  obtain ⟨p, hp⟩ := ha
  obtain ⟨c, hc, he⟩ := linked_taylor hp k
  refine ⟨2 * c, by positivity, ?_⟩
  filter_upwards [he] with d hd
  have h₁ := hd μ
  have h₂ := hd ν
  have hx := Finset.sum_congr (rfl : Finset.range k = _) (fun l hl =>
    congrArg (fun a => (d ^ l * p.coeff l) * a) (h l (Finset.mem_range.mp hl)))
  rw [hx] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem linked_bound (hd : 0 < d) (j : ℕ) (μ : Population) :
    |linkedMoment d j μ| ≤ d ^ j := by
  have hh (x : Signal) : ‖tanh (d * x.val) ^ j‖ ≤ d ^ j := by
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((tanh_abs_le _).trans ?_) _
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le (signal_bound x)
  simpa only [linkedMoment, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (μ : Measure Signal))
      (f := fun x => tanh (d * x.val) ^ j) (.of_forall hh)

/-- Uniform in the order j, including orders above the matching
threshold. Only finitely many local Taylor estimates are needed. -/
theorem MatchBelow.all_orders (h : MatchBelow k μ ν) :
    ∃ C > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j : ℕ,
      |linkedMoment d j μ - linkedMoment d j ν| ≤ C * d ^ max k j := by
  choose c hc he using fun j : Fin k => h.linked j.val
  have hn : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => (hc j).le
  refine ⟨2 + ∑ j, c j, by linarith, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_all.mpr he] with d hd hh j
  change 0 < d at hd
  rcases lt_or_ge j k with hj | hj
  · rw [max_eq_left hj.le]
    refine (hh ⟨j, hj⟩).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (Finset.single_le_sum (fun i _ => (hc i).le) (Finset.mem_univ _)).trans
      (le_add_of_nonneg_left (by norm_num))
  rw [max_eq_right hj]
  refine (abs_sub _ _).trans ((add_le_add (linked_bound hd j μ) (linked_bound hd j ν)).trans ?_)
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hn) (by positivity)

end Rati.SLT.DiscountProbe.FreshPanel
