/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EvidenceLog
import RatiSLTExamples.HistoryInformation
import RatiSLTExamples.HistorySelection

/-!
# Two contributions to the log evidence of a retained history

At a true zero signal, the signal sublevel law is evaluated at the
information for the fastest allowed speed. A second factor from the
speed sublevel law is evaluated at log n, including at b = 1/2.
The error in the logarithm is bounded in mean absolute value.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter SingularLearningTheory BinaryEvidence UnknownSpeed
open scoped Topology ENNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} {S : Set U} {f : U → ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν] {b l m p q : ℝ}

def normalizer (μ : Measure U) (S : Set U) (f : U → ℝ) (ν : Measure ℝ) :=
  marginal (joint μ S ν) (curve f)

def evidenceScale (l m p q b : ℝ) (n : ℕ) :=
  laplaceScale l m (endpointStrength b n) * laplaceScale p q (Real.log n)

theorem log_n_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

variable (h : HasLLCExponentsOn μ S (fun w => f w ^ 2) l m) (hl : 0 < l)
  (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hf : Measurable f)
  (hν : HasLLCExponentsOn ν univ (speedGap b) p q) (hb : b ≤ 1 / 2)
  (hx : ∀ w ∈ S, |f w| ≤ 1) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b)

include h hl hS hμ hf hν hb

private theorem comparison {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ a > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ n in atTop,
      let M := mass (joint μ S ν)
        (nestedLoss (fun w => c * f w ^ 2) (fun α => d * speedGap b α)
          (endpointStrength b n) (Real.log n))
      a * evidenceScale l m p q b n ≤ M ∧ M ≤ B * evidenceScale l m p q b n := by
  have hk := h.mul_unit (u := fun _ => c) (fun _ _ => sq_nonneg _) hc hc
    (fun _ _ => ⟨le_rfl, le_rfl⟩)
  have hh := hν.mul_unit (u := fun _ => d) (fun _ _ => le_max_right _ _) hd hd
    (fun _ _ => ⟨le_rfl, le_rfl⟩)
  obtain ⟨a, ha, B, hB, ht⟩ := nested_laplace_bounds hk hl hS hμ (by fun_prop)
    (fun _ _ => mul_nonneg hc.le (sq_nonneg _)) hh (by unfold speedGap; fun_prop)
    (fun _ => mul_nonneg hd.le (le_max_right _ _))
  refine ⟨a, ha, B, hB, ?_⟩
  filter_upwards [(endpoint_atTop hb).eventually ht,
    log_n_atTop.eventually (eventually_ge_atTop 2)] with n hn hn' using hn _ hn'

include hx ha

theorem evidence_bounds :
    ∃ a > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ n in atTop,
      let r := evidenceScale l m p q b n
      let t := endpointStrength b n
      0 < r ∧ 0 < t ∧ a * r ≤ mass (joint μ S ν) (energy (curve f) n) ∧
        mass (joint μ S ν) (separation (curve f) (cumulative (decay b) n) t) ≤ B * r := by
  have h₁ := comparison h hl hS hμ hf hν hb (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (0 : ℝ) < 2)
  have hc := curvature_pos
  have h₂ := comparison h hl hS hμ hf hν hb (by positivity : 0 < curvature ^ 2 / 72)
    (by norm_num : (0 : ℝ) < 1)
  simp only [one_mul] at h₂
  obtain ⟨a, hA, _, _, ht⟩ := h₁
  obtain ⟨_, _, B, hB, hu⟩ := h₂
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  have hv : Measurable (curve f) := sequence_measurable (hf.comp measurable_fst) measurable_snd
  refine ⟨a, hA, B, hB, ?_⟩
  filter_upwards [ht, hu, (endpoint_atTop hb).eventually (eventually_gt_atTop 1),
    log_n_atTop.eventually (eventually_gt_atTop 1), eventually_ge_atTop 1,
    logSize_atTop.eventually (eventually_ge_atTop 4)] with n hlo hhi hE hL hn hls
  unfold joint at hlo hhi
  have hp := zero_lt_one.trans hE
  have hg : Measurable (speedGap b) := by unfold speedGap; fun_prop
  refine ⟨mul_pos (laplaceScale_pos hE) (laplaceScale_pos hL), hp,
    hlo.1.trans ?_, le_trans ?_ hhi.2⟩
  all_goals unfold joint
  · refine integral_mono_ae (integrable_nestedLoss hS hμ (by fun_prop)
      (fun _ _ => mul_nonneg (by norm_num) (sq_nonneg _)) (measurable_const.mul hg) hp.le _)
      (mass_integrable (energy_measurable hv _) (fun _ => by unfold energy; positivity)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ha] with z hz
    exact Real.exp_le_exp.mpr (neg_le_neg (energy_upper hn hz.2))
  · refine integral_mono_ae (mass_integrable (separation_measurable hv _ _)
      (fun _ => by unfold separation; positivity)) (integrable_nestedLoss hS hμ
        (by fun_prop) (fun _ _ => by positivity) hg hp.le _) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS),
      Measure.quasiMeasurePreserving_snd.ae ha] with z hz hz'
    exact Real.exp_le_exp.mpr (neg_le_neg (separation_lower hn hls hb hz' (hx _ hz)))

theorem evidence_log_rate :
    HasLogRate reference (normalizer μ S f ν) (evidenceScale l m p q b) := by
  obtain ⟨a, hA, B, hB, ht⟩ := evidence_bounds h hl hS hμ hf hν hb hx ha
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  have hv : Measurable (curve f) := sequence_measurable (hf.comp measurable_fst) measurable_snd
  refine log_rate (μ := (μ.restrict S).prod ν) hv (t := endpointStrength b)
    (D := cumulative (decay b)) hA hB ?_
  filter_upwards [ht] with n hn using ⟨hn.1, hn.2.1, le_rfl, hn.2.2⟩

theorem evidence_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Bool} (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    HasRateInProbability P (fun n ω => normalizer μ S f ν n (history X n ω))
      (evidenceScale l m p q b) :=
  history_rate hiid (evidence_log_rate h hl hS hμ hf hν hb hx ha)

end Rati.SLT.DiscountProbe.Ages
