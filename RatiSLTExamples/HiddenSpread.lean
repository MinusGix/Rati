/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledDiffuse
import RatiSLT.PairedRisk
import RatiSLT.TwoReportGates
import RatiSLTExamples.RetainedPanels

/-! # Almost every pair separates, yet one decision has positive risk

Sample a continuous weight t uniformly from [0,1]. Half the
population is a mixture of 0 and 1 with mean t. The other half
is either neutral or a symmetric pair of extremes, with equal
prior probability. With one sign per person, the mean t/2 can be
learned and the second moment retains an ambiguity of 1/2.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.HiddenSpread
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports
open scoped ENNReal Topology

variable {m k j : ℕ} {μ ν : Population} {S : Schedule}

def branch (μ : Population) :=
  path (equalPrior neutral μ) (equalPrior (point high) μ)

theorem branch_continuous (μ : Population) : Continuous (branch μ) :=
  continuous_path _ _

theorem neutral_moment (hk : 0 < k) : moment k neutral = 0 := by
  simp [neutral, zeroSignal, moment, populationMean, power, zero_pow hk.ne']

theorem branch_moment (hk : 0 < k) (μ : Population) (t : unitInterval) :
    moment k (branch μ t) = t.val / 2 + moment k μ / 2 := by
  have hp : moment k (point high) = 1 := by rw [point_moment]; simp [high]
  have hm (α β) : moment k (equalPrior α β) = 1/2 * moment k α + 1/2 * moment k β :=
    populationMean_mix α β _ _ _ (power_integrable _ _) (power_integrable _ _)
  rw [branch, path_moment, hm, hm, neutral_moment hk, hp]
  ring

theorem odd_moment (hk : Odd k) (t : unitInterval) :
    moment k (branch neutral t) = moment k (branch extremes t) := by
  have he : moment k extremes = 0 := by
    rw [extremes, moment,
      populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _)]
    simp [populationMean, point, high, low, power, hk.neg_one_pow]
  rw [branch_moment hk.pos, branch_moment hk.pos, neutral_moment hk.pos, he]

theorem single_law (hm : ∀ i, S.m i = 1) (n : ℕ)
    (t : unitInterval) : S.pooled n (branch neutral t) = S.pooled n (branch extremes t) := by
  have he (i) : S.experiments i (branch neutral t) = S.experiments i (branch extremes t) := by
    have hh : (records (S.m i) (S.d i)).population (branch neutral t) =
        (records (S.m i) (S.d i)).population (branch extremes t) := by
      rw [hm]
      by_cases hd : S.d i = 0
      · rw [hd]
        ext a
        change (∫ x : Signal, (choice (0 * x.val)).iid 1 a
          ∂(branch neutral t : Measure Signal)) = ∫ x : Signal,
            (choice (0 * x.val)).iid 1 a ∂(branch extremes t : Measure Signal)
        simp
      exact one_action_eq (fun _ hk => odd_moment hk t) hd
    exact congrArg (fun p => ProbDist.iid p (S.N i)) hh
  unfold Schedule.pooled accumulated
  simp_rw [he]

def prior := pairedPrior uniformWeight (branch neutral) (branch extremes)

theorem prior_apply {B : Set Population} (h : MeasurableSet B) :
    (prior : Measure Population) B =
      ENNReal.ofReal (1/2) * volume (branch neutral ⁻¹' B) +
        ENNReal.ofReal (1/2) * volume (branch extremes ⁻¹' B) := by
  change (ENNReal.ofReal (1/2) • (uniformWeight.map (branch neutral) : Measure Population) +
    ENNReal.ofReal (1/2) • (uniformWeight.map (branch extremes) : Measure Population)) B = _
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ProbabilityMeasure.map_apply' _ (branch_continuous neutral).measurable.aemeasurable h,
    ProbabilityMeasure.map_apply' _ (branch_continuous extremes).measurable.aemeasurable h]
  rfl

theorem mean_diffuse : NullSingletonClass ((prior : Measure Population).map (moment 1)) := by
  refine ⟨fun x => ?_⟩
  have hn (μ : Population) : (branch μ ⁻¹' (moment 1 ⁻¹' {x})).Subsingleton := by
    intro t ht s hs
    change moment 1 (branch μ t) = x at ht
    change moment 1 (branch μ s) = x at hs
    rw [branch_moment one_pos] at ht hs
    exact Subtype.ext (by linarith)
  have hm := (continuous_moment 1).measurable
  rw [Measure.map_apply hm (measurableSet_singleton _),
    prior_apply (hm (measurableSet_singleton _)), (hn _).measure_zero, (hn _).measure_zero]
  simp

theorem diffuse : NullSingletonClass (prior : Measure Population) :=
  Math.diffuse_of_map (continuous_moment _).measurable mean_diffuse

/-- The exception is null for independent pairs even though one
cannot make it disappear by removing a null set of populations. -/
theorem almost_every_pair (hs : Vanishing S) (hp : Pooled S 1) :
    ∀ᵐ z ∂(prior : Measure Population).prod (prior : Measure Population),
      Tendsto (fun n => 1 - tvDist (S.pooled n z.1) (S.pooled n z.2)) atTop (𝓝 0) := by
  filter_upwards [Math.diffuse_pairs (continuous_moment _).measurable mean_diffuse] with z hz
  exact (pooled_pair_iff hs).mpr ⟨1, one_pos, hp, hz⟩

/-- Midpoint of the two candidate second moments. -/
def center (μ : Population) := moment 1 μ + 1/4

theorem continuous_center : Continuous center :=
  (continuous_moment _).add continuous_const

theorem center_eq (t : unitInterval) :
    center (branch neutral t) =
      (moment 2 (branch neutral t) + moment 2 (branch extremes t)) / 2 ∧
    center (branch extremes t) = center (branch neutral t) := by
  simp only [center, branch_moment one_pos, branch_moment (by decide : 0 < 2),
    neutral_moment one_pos, neutral_moment (by decide : 0 < 2), extremes_mean, extremes_second]
  constructor
  · ring
  · trivial

theorem risk_identity (hm : ∀ i, S.m i = 1) (n : ℕ) :
    (S.pooledFamily n).bayesLoss (prior : Measure Population) (moment 2) =
      (S.pooledFamily n).bayesLoss (prior : Measure Population) center + 1/16 := by
  have h := (S.pooledFamily n).paired_bayesLoss
    (.of_continuous (continuous_moment 2)) (.of_continuous continuous_center)
    (branch_continuous neutral).measurable (branch_continuous extremes).measurable
    (single_law hm n) center_eq uniformWeight
  have he (t : unitInterval) :
      (moment 2 (branch neutral t) - moment 2 (branch extremes t)) ^ 2 / 4 = 1/16 := by
    rw [branch_moment (by decide), branch_moment (by decide), neutral_moment (by decide),
      extremes_second]
    ring
  simp_rw [he, integral_const, probReal_univ, one_smul] at h
  exact h

theorem risk_floor (hm : ∀ i, S.m i = 1) (n : ℕ) :
    1/16 ≤ (S.pooledFamily n).bayesLoss (prior : Measure Population) (moment 2) := by
  rw [risk_identity hm n]
  exact le_add_of_nonneg_left ((S.pooledFamily n).bayesLoss_nonneg _ _)

theorem risk_limit (hs : Vanishing S) (hm : ∀ i, S.m i = 1) (hp : Pooled S 1) :
    Tendsto (fun n => (S.pooledFamily n).bayesLoss (prior : Measure Population) (moment 2))
      atTop (𝓝 (1/16)) := by
  have hc : FromMoments (Pooled S) center := fun μ ν he => by
    rw [center, center, he 1 one_pos hp]
  have ht := (pooled_bayes_iff hs continuous_center).mpr hc (prior : Measure Population)
    inferInstance
  unfold VanishingRisk at ht
  simp_rw [risk_identity hm]
  simpa only [zero_add] using ht.add_const (1/16)

/-- Almost-sure separation under independent draws does not imply
identification on any one set of prior probability one. -/
theorem no_common_set (hs : Vanishing S) (hm : ∀ i, S.m i = 1) :
    ¬ AEDetermined (prior : Measure Population) S.features (moment 2) := by
  intro h
  have ht := (pooled_prior_iff hs (.of_continuous (continuous_moment 2))).mpr h
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/16))).exists
  exact hn.not_ge (risk_floor hm n)

/-- Any fixed choice of the background population allows learning
the second moment, since then it is a known shift of the mean. -/
theorem component_risk (hs : Vanishing S) (hp : Pooled S 1) (μ : Population) :
    VanishingRisk S.pooledFamily (uniformWeight.map (branch μ) : Measure Population)
      (moment 2) := by
  rw [pooled_prior_iff hs (.of_continuous (continuous_moment 2)), pooled_determined_iff]
  have hm := (isCompact_range (branch_continuous μ)).measurableSet
  refine ⟨range (branch μ), hm, ?_, ?_⟩
  · rw [ProbabilityMeasure.map_apply' _ (branch_continuous μ).measurable.aemeasurable hm.compl]
    simp
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ he
  have hh := he 1 one_pos hp
  rw [branch_moment one_pos, branch_moment one_pos] at hh
  rw [branch_moment (by decide), branch_moment (by decide)]
  linarith

/-- Just one sign per new person at the critical mean threshold. -/
theorem critical :
    let T := successivePowers 1 (1/2)
    NullSingletonClass (prior : Measure Population) ∧
    (∀ᵐ z ∂(prior : Measure Population).prod (prior : Measure Population),
      Tendsto (fun n => 1 - tvDist (T.pooled n z.1) (T.pooled n z.2)) atTop (𝓝 0)) ∧
    (∀ μ, VanishingRisk T.pooledFamily (uniformWeight.map (branch μ) : Measure Population)
      (moment 2)) ∧
    Tendsto (fun n => (T.pooledFamily n).bayesLoss (prior : Measure Population) (moment 2))
      atTop (𝓝 (1/16)) := by
  intro T
  have hs : Vanishing T := successivePowers_vanish _ (by norm_num)
  have hp : Pooled T 1 := (successivePowers_order _ _ _).mpr
    ⟨by decide, by norm_num⟩
  exact ⟨diffuse, almost_every_pair hs hp, component_risk hs hp,
    risk_limit hs (fun _ => rfl) hp⟩

end Rati.SLT.DiscountProbe.FreshPanel.HiddenSpread
