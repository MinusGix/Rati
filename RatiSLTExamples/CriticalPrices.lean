/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriceSeries
import RatiSLTExamples.MatchedPrices

/-! # Critical decay can separate matched prices

All nonzero corrections to the leading latent price give a sharp
contrast. Even if the disagreement share tends to zero on both
information clocks, its ordinary count can approach one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation ProbabilityTheory Local Real
variable {f g : ℝ → ℝ} {w Z A R : ℕ → ℝ} {a b : ℝ}
open Tube NormalBand
variable {J : ProbePlan} {C k m : ℕ} {T S : ℕ → ℝ}
variable {q : ℝ} {p : ℕ → Prop}

abbrev criticalPlan := powerPlan (1 / 2)

theorem critical_time (X : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) :
    criticalPlan.timePath X i ω = 2 + harmonic i := by
  rw [criticalPlan, power_time, strength_critical_cumulative]

theorem critical_step (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    criticalPlan.infoStep X ω i = 1 / (i + 1 : ℝ) := by
  change decay (1 / 2) (i + 1) ^ 2 = _
  rw [decay_sq]
  norm_num [rpow_neg_one, one_div]

theorem critical_gain (X : ℕ → Ω → Bool) (ω : Ω) :
    BoundedGain (fun i => criticalPlan.timePath X i ω) := by
  intro K
  refine ⟨K + 1, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with i hi
  rcases eq_or_ne K 0 with h | h
  · rw [h, zero_mul]
    exact (criticalPlan.time_mono X ω (Nat.zero_le i)).trans
      (le_add_of_nonneg_right (by positivity))
  rw [critical_time, critical_time, Nat.cast_add, Nat.cast_one]
  have hl : log i ≤ harmonic i := (log_le_log (Nat.cast_pos.mpr hi)
    (by exact_mod_cast Nat.le_succ i : (i : ℝ) ≤ ↑(i + 1))).trans (log_add_one_le_harmonic i)
  have hu := harmonic_le_one_add_log (K * i)
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at hu
  linarith only [hl, hu, log_le_self (Nat.cast_nonneg K)]

def DirectAlone (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) (y : ℕ → ℝ) :=
  AllFrequencies Occupation.count (fun i =>
    H.directPath X i ω < (1 + a ^ 2) / H.timePath X i ω ∧ y i < H.latentPath X i ω) ∧
  ∀ᶠ i in atTop, (1 + a ^ 2) / H.timePath X i ω ≤ H.directPath X i ω → y i < H.latentPath X i ω

def LatentAlone (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) (y : ℕ → ℝ) :=
  AllFrequencies Occupation.count (fun i =>
    (1 + a ^ 2) / H.timePath X i ω < H.directPath X i ω ∧ H.latentPath X i ω < y i) ∧
  ∀ᶠ i in atTop, H.directPath X i ω ≤ (1 + a ^ 2) / H.timePath X i ω → H.latentPath X i ω < y i

theorem SlowPath.series_direct (h : H.SlowPath X ω)
    (hg : BoundedGain (fun i => H.timePath X i ω)) (ha : 0 < a)
    (hb : 0 < logShift a ^ (k + 1)) :
    H.DirectAlone X ω a (fun i => priceSeries k (H.timePath X i ω) (logShift a)) := by
  have he := series_below h.lil.grow (by norm_num : (0 : ℝ) < 1 / 4) hb
  unfold DirectAlone
  constructor
  · simp_rw [direct_lt_level]
    exact h.counts_below hg ha (by constructor <;> norm_num) he
  simp_rw [← not_lt, direct_lt_level, not_lt]
  exact h.toTypical.ordered_below (by norm_num) he

theorem SlowPath.series_latent (h : H.SlowPath X ω)
    (hg : BoundedGain (fun i => H.timePath X i ω)) (ha : 0 < a)
    (hb : logShift a ^ (k + 1) < 0) :
    H.LatentAlone X ω a (fun i => priceSeries k (H.timePath X i ω) (logShift a)) := by
  have he := series_above h.lil.grow (by norm_num : (0 : ℝ) < 1 / 4) hb
  unfold LatentAlone
  constructor
  · simp_rw [lt_direct_level]
    exact h.counts_above hg ha (by constructor <;> norm_num) he
  simp_rw [← not_lt, lt_direct_level, not_lt]
  exact h.toTypical.ordered_above (by norm_num) he

theorem SlowPath.truncated (h : H.SlowPath X ω) (hg : BoundedGain (fun i => H.timePath X i ω))
    (ha : 0 < a) (hb : logShift a ≠ 0) :
    H.DirectAlone X ω a (fun i => latentPrice (H.timePath X i ω) (logShift a)) := by
  have he := h.series_direct hg ha (k := 1) (sq_pos_of_ne_zero hb)
  simpa only [priceSeries_one, latentPrice] using he

theorem CalibratedPath.split_rare (h : H.CalibratedPath X ω) :
    UniformRare (H.logStep X ω) (H.splitPrice X ω) := by
  intro ε he
  filter_upwards [h.matched ε he] with n hn a
  change fraction (H.logStep X ω) (fun i => H.splitPrice X ω a i) n < ε
  simp_rw [splitPrice_iff]
  simpa only [sq_abs, logShift_report.abs] using hn |a| (abs_nonneg a)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem critical_slow (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, criticalPlan.SlowPath X ω := by
  filter_upwards [(follows_fair hiid criticalPlan).ae_slow (power_bounded (by norm_num))]
    with ω h using h (power_grows le_rfl X ω)

theorem critical_series (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, ∀ a > (0 : ℝ), ∀ k : ℕ,
      let y := fun i => priceSeries k (criticalPlan.timePath X i ω) (logShift a)
      (0 < logShift a ^ (k + 1) → criticalPlan.DirectAlone X ω a y) ∧
      (logShift a ^ (k + 1) < 0 → criticalPlan.LatentAlone X ω a y) := by
  filter_upwards [critical_slow hiid] with ω h a ha k
  exact ⟨h.series_direct (critical_gain X ω) ha, h.series_latent (critical_gain X ω) ha⟩

/-- Same prices, same history, three clocks. The two weighted bounds
include all ties. Ordinary counts require strict disagreement. -/
theorem critical_prices (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P,
      let H := criticalPlan
      UniformRare (H.logStep X ω) (H.splitPrice X ω) ∧
      UniformRare (H.infoStep X ω) (H.splitPrice X ω) ∧
      ∀ a > (0 : ℝ), logShift a ≠ 0 →
        H.DirectAlone X ω a (fun i => latentPrice (H.timePath X i ω) (logShift a)) := by
  filter_upwards [critical_slow hiid, (follows_fair hiid criticalPlan).ae_matched
    (power_bounded (by norm_num))] with ω h he
  exact ⟨h.toCalibratedPath.split_rare, he h.lil.grow,
    fun _ ha hb => h.truncated (critical_gain X ω) ha hb⟩

/-- At the two-term mean price only about 62.48% of logarithmic
information favors latent deployment. Almost every record has long
prefixes where the direct learner is nearly always deploying alone. -/
theorem critical_mean (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∃ a > (0 : ℝ), logShift a = -eulerMascheroniConstant ∧
      ∀ᵐ ω ∂P,
        let H := criticalPlan
        let y := fun i => latentPrice (H.timePath X i ω) (-eulerMascheroniConstant)
        (∀ᶠ n in atTop, fraction (H.logStep X ω) (fun i => H.latentPath X i ω < y i) n ∈
          Ioo (0.624754 : ℝ) 0.624755) ∧ H.DirectAlone X ω a y ∧
        H.LatentAlone X ω a
          (fun i => priceSeries 2 (H.timePath X i ω) (-eulerMascheroniConstant)) := by
  have hl : logShift 0 < -eulerMascheroniConstant := by
    rw [logShift_zero]
    exact sub_lt_self _ (Real.log_pos one_lt_two)
  obtain ⟨a, ha, he⟩ := logShift_report.preimage hl.le
  have hp : 0 < a := lt_of_le_of_ne ha fun h => hl.ne (h.symm ▸ he)
  have hn : logShift a < 0 := by
    rw [he]
    linarith only [Real.one_half_lt_eulerMascheroniConstant]
  refine ⟨a, hp, he, ?_⟩
  filter_upwards [critical_slow hiid] with ω h
  have hd := h.truncated (critical_gain X ω) hp hn.ne
  have hu := h.series_latent (critical_gain X ω) hp (k := 2)
    (by rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn.ne) hn)
  rw [he] at hd hu
  exact ⟨h.toCalibratedPath.mean_frequency, hd, hu⟩

end Rati.SLT.DiscountProbe.ProbePlan
