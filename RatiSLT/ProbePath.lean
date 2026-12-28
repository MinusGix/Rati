/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeCrossing
import RatiSLT.ModerateCorrection
import RatiSLT.MomentFloor
import RatiSLT.LatentLimit

/-! # Learning zero reward on a single adaptive history

For each fixed bounded feedback rule there is one full-measure set
on which the information criterion and both posterior limits hold.
The set can depend on the rule. It is unnecessary to assume in
advance that the information diverges almost surely.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {H : ProbePlan} {u v c : ℝ} {n : ℕ}
open ProductModel Local

omit [MeasurableSpace Ω] in
def records (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) : Row n := history X n ω

def designs (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) : Design :=
  fun n => H.probes (history X n ω)

def signalLikelihood (H : ProbePlan) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  likelihood (H.designs X ω n) (records X ω n)

def directPath (H : ProbePlan) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  directCost (H.signalLikelihood X n ω)

def latentPath (H : ProbePlan) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  latentCost (H.signalLikelihood X n ω)

def Growing (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) :=
  Tendsto (fun n => H.timePath X n ω) atTop atTop

def standardized (H : ProbePlan) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  tilt (H.designs X ω n) (records X ω n)

omit [MeasurableSpace Ω] in
theorem standardized_sq (H : ProbePlan) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    H.standardized X n ω ^ 2 = H.scorePath 0 X n ω ^ 2 / H.timePath X n ω :=
  tilt_sq _ _

theorem Follows.ae_standardized (hx : Follows P H 0 X) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ c : ℝ, 2 < c →
      ∀ᶠ n in atTop, H.standardized X n ω ^ 2 ≤ c * Real.log (Real.log (H.timePath X n ω)) := by
  filter_upwards [hx.ae_lil_upper] with ω hω ht c hc
  filter_upwards [hω ht c hc] with n hn
  rw [standardized_sq, div_le_iff₀ (zero_lt_two.trans_le (H.time_ge X n ω)), mul_right_comm]
  exact hn

theorem Follows.ae_sublog (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → SublogScore (H.designs X ω) (records X ω) := by
  filter_upwards [hx.ae_standardized] with ω hω ht
  refine ⟨fun n => hb.probes_le _, ht, ?_⟩
  have he := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (Real.tendsto_log_atTop.comp ht)).const_mul 3
  simp only [Function.comp_apply, id_eq, mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hω ht 3 (by norm_num)] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_pow, sq_abs, abs_of_pos (log_pos _), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn (log_pos (H.designs X ω n)).le

private theorem growth_of_floor {t y : ℕ → ℝ} {C : ℝ}
    (hn : ∀ n, 0 ≤ y n) (hf : ∀ n, 1 ≤ (C + t n) * y n)
    (hy : Tendsto y atTop (𝓝 0)) : Tendsto t atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have he := hy.const_mul (C + b)
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with n hh
  exact le_of_not_gt fun h => hh.not_ge ((hf n).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl h.le) (hn n)))

omit [MeasurableSpace Ω] in
theorem growth_of_direct (ω : Ω)
    (hy : Tendsto (fun n => H.directPath X n ω) atTop (𝓝 0)) : H.Growing X ω := by
  refine growth_of_floor (C := 1) (fun n =>
    directCost_nonneg fun x => (likelihood_pos _ _ x).le) (fun n => ?_) hy
  change 1 ≤ (1 + (2 + strength (H.designs X ω n))) * _
  rw [← add_assoc, show (1 : ℝ) + 2 = 3 by norm_num]
  exact direct_floor _ _

omit [MeasurableSpace Ω] in
theorem Bounded.growth_of_latent (hb : H.Bounded) (ω : Ω)
    (hy : Tendsto (fun n => H.latentPath X n ω) atTop (𝓝 0)) : H.Growing X ω := by
  have hl (n) : 0 ≤ H.latentPath X n ω :=
    (latentCost_pos (continuous_likelihood _ _) (likelihood_pos _ _)).le
  refine growth_of_floor (C := latentConstant) hl (fun n => ?_) hy
  refine (probe_floor (hb.probes_le _) (records X ω n)).trans
    (mul_le_mul_of_nonneg_right ?_ (hl n))
  rw [latentConstant, add_right_comm _ (Real.log _)]
  exact add_le_add le_rfl (Real.log_le_self (zero_le_two.trans (H.time_ge X n ω)))

theorem Follows.ae_learn_iff (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, (Tendsto (fun n => H.directPath X n ω) atTop (𝓝 0) ↔ H.Growing X ω) ∧
      (Tendsto (fun n => H.latentPath X n ω) atTop (𝓝 0) ↔ H.Growing X ω) := by
  filter_upwards [hx.ae_sublog hb] with ω hω
  exact ⟨⟨growth_of_direct ω, fun ht => (hω ht).direct_zero⟩,
    ⟨hb.growth_of_latent ω, fun ht => (hω ht).latent_zero⟩⟩

/-- First and second terms on one history. The direct approximation
and the correction to the latent cost use the same realized score. -/
theorem Follows.ae_expansion (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      Tendsto (fun n => H.timePath X n ω * H.directPath X n ω -
        (1 + H.standardized X n ω ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun n => Real.log (H.timePath X n ω) * H.latentPath X n ω) atTop (𝓝 1) ∧
      Tendsto (fun n => Real.log (H.timePath X n ω) *
        (Real.log (H.timePath X n ω) * H.latentPath X n ω - 1) -
        logShift (H.standardized X n ω)) atTop (𝓝 0) := by
  filter_upwards [hx.ae_sublog hb] with ω hω ht
  exact ⟨(hω ht).square_error, (hω ht).latent_limit, (hω ht).risk_error⟩

theorem Follows.ae_direct_upper (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ c : ℝ, 2 < c →
      ∀ᶠ n in atTop, H.directPath X n ω <
        c * Real.log (Real.log (H.timePath X n ω)) / H.timePath X n ω := by
  filter_upwards [hx.ae_standardized, hx.ae_expansion hb] with ω hz he ht c hc
  obtain ⟨r, hr, hr'⟩ := exists_between hc
  have hl := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  filter_upwards [hz ht r hr, (he ht).1.eventually (gt_mem_nhds zero_lt_one),
    hl.eventually (eventually_gt_atTop (2 / (c - r)))] with n hn hu hv
  rw [lt_div_iff₀ (zero_lt_two.trans_le (H.time_ge X n ω)), mul_comm]
  have hh := (div_lt_iff₀ (sub_pos.mpr hr')).mp hv
  simp only [Function.comp_apply] at hh
  linarith only [hh, hu, hn]

end Rati.SLT.DiscountProbe.ProbePlan
