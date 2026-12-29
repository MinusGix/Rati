/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveHellinger
import RatiSLT.AdaptiveStream
import RatiSLT.PrefixDensity

/-! # The absolutely continuous and singular parts of feedback laws

The set of histories with finite predictable Hellinger sum is the
same for both experiments. On this set their stream laws have the
same null events and their relative density is the limiting record
likelihood ratio. The restriction to the complement is singular.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}

def overlapSet (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :=
  {s | Summable (H.hellinger u J v coord s)}

theorem overlapSet_comm (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    H.overlapSet u J v = J.overlapSet v H u := by
  ext s
  simp only [overlapSet, mem_ofPred_eq, hellinger_comm H u J v]

theorem measurable_overlapSet (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    MeasurableSet (H.overlapSet u J v) := by
  let f := H.hellinger u J v coord
  have he : H.overlapSet u J v =
      ⋃ k : ℕ, ⋂ n : ℕ, {s | ∑ i ∈ Finset.range n, f s i ≤ (k : ℝ)} := by
    ext s
    simp only [overlapSet, mem_ofPred_eq, mem_iUnion, mem_iInter]
    have hn (i : ℕ) : 0 ≤ f s i := Hellinger.gap_nonneg _ _
    constructor
    · intro hs
      obtain ⟨k, hk⟩ := exists_nat_gt (∑' i, f s i)
      exact ⟨k, fun n => (hs.sum_le_tsum _ (fun i _ => hn i)).trans hk.le⟩
    rintro ⟨k, hk⟩
    exact summable_of_sum_range_le hn hk
  rw [he]
  have hm (i : ℕ) : Measurable (fun s => f s i) :=
    (measurable_of_finite (fun a => Hellinger.gap (H.prediction u i a)
      (J.prediction v i a))).comp (continuous_history i).measurable
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    measurableSet_le (Finset.measurable_fun_sum _ (fun i _ => hm i)) measurable_const

def densityLimit (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :=
  prefixDensity (H.law u) (J.law v)

theorem measurable_densityLimit (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    Measurable (H.densityLimit u J v) :=
  measurable_prefixDensity _ _

theorem densityLimit_eq {s : Stream} {c : ℝ}
    (h : Tendsto (H.likelihoodRatio u J v coord s) atTop (𝓝 c)) :
    H.densityLimit u J v s = ENNReal.ofReal c :=
  (ENNReal.tendsto_ofReal h).liminf_eq

theorem densityLimit_le (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    (H.actionLaw u).withDensity (H.densityLimit u J v) ≤ J.actionLaw v :=
  HasRows.withDensity_le (D := H.law u) (E := J.law v) (H.follows_actionLaw u)
    (J.follows_actionLaw v) (fun _ => H.law_pos u)

theorem ae_densityLimit_pos (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    ∀ᵐ s ∂H.actionLaw u, 0 < H.densityLimit u J v s ↔ s ∈ H.overlapSet u J v := by
  filter_upwards [(H.follows_actionLaw u).ae_hellinger_limit J v] with s hs
  obtain ⟨c, _, ht, he⟩ := hs
  rwa [densityLimit_eq ht, ENNReal.ofReal_pos]

theorem ae_densityLimit_mul (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    ∀ᵐ s ∂H.actionLaw u, s ∈ H.overlapSet u J v →
      H.densityLimit u J v s * J.densityLimit v H u s = 1 := by
  filter_upwards [(H.follows_actionLaw u).ae_hellinger_limit J v] with s hs ha
  obtain ⟨c, hc, ht, he⟩ := hs
  have hp := he.mpr ha
  have hi : Tendsto (J.likelihoodRatio v H u coord s) atTop (𝓝 c⁻¹) :=
    (ht.inv₀ hp.ne').congr' (Eventually.of_forall fun n => likelihoodRatio_inv _ _ _ _ _ _ n)
  rw [densityLimit_eq ht, densityLimit_eq hi, ← ENNReal.ofReal_mul hc,
    mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one]

/-- The exact mass retained by the limiting likelihood ratio, on every event. -/
theorem withDensity_limit (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    (H.actionLaw u).withDensity (H.densityLimit u J v) =
      (J.actionLaw v).restrict (H.overlapSet u J v) := by
  refine reciprocal_density (measurable_densityLimit _ _ _ _) (measurable_densityLimit J v H u)
    (measurable_overlapSet _ _ _ _) (densityLimit_le _ _ _ _) (densityLimit_le _ _ _ _) ?_ ?_
  · filter_upwards [ae_densityLimit_pos H u J v] with s hs h
    exact hs.mp (pos_iff_ne_zero.mpr h)
  rw [overlapSet_comm]
  exact ae_densityLimit_mul _ _ _ _

theorem singular_compl (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    (H.actionLaw u).restrict (H.overlapSet u J v)ᶜ ⟂ₘ J.actionLaw v := by
  have hz : ∀ᵐ s ∂(H.actionLaw u).restrict (H.overlapSet u J v)ᶜ,
      Tendsto (H.likelihoodRatio u J v coord s) atTop (𝓝 0) := by
    rw [ae_restrict_iff' (measurable_overlapSet _ _ _ _).compl]
    filter_upwards [(H.follows_actionLaw u).ae_hellinger_zero J v] with s hs ha
    exact hs.mpr ha
  have hb := (J.follows_actionLaw v).ae_likelihoodRatio H u
  refine Measure.MutuallySingular.mk (ae_iff.mp hz) (ae_iff.mp hb) ?_
  intro s _
  apply or_iff_not_imp_left.mpr
  intro h
  have ht : Tendsto (H.likelihoodRatio u J v coord s) atTop (𝓝 0) := not_not.mp h
  rintro ⟨c, _, hc⟩
  have he (i : ℕ) : H.likelihoodRatio u J v coord s i * J.likelihoodRatio v H u coord s i = 1 := by
    rw [← likelihoodRatio_inv, inv_mul_cancel₀ (likelihoodRatio_pos _ _ _ _ _ _ _).ne']
  have hh := (ht.mul hc).congr' (Eventually.of_forall he)
  simpa using tendsto_nhds_unique hh tendsto_const_nhds


theorem actionLaw_decomposition (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    H.actionLaw u = (H.actionLaw u).restrict (H.overlapSet u J v)ᶜ +
      (J.actionLaw v).withDensity (J.densityLimit v H u) := by
  rw [withDensity_limit, overlapSet_comm J v H u, add_comm,
    Measure.restrict_add_restrict_compl (measurable_overlapSet _ _ _ _)]

theorem singularPart_actionLaw (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    (H.actionLaw u).singularPart (J.actionLaw v) =
      (H.actionLaw u).restrict (H.overlapSet u J v)ᶜ :=
  (Measure.eq_singularPart (measurable_densityLimit _ _ _ _)
    (singular_compl _ _ _ _) (actionLaw_decomposition _ _ _ _)).symm

theorem densityLimit_eq_rnDeriv (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    H.densityLimit u J v =ᵐ[H.actionLaw u] (J.actionLaw v).rnDeriv (H.actionLaw u) :=
  Measure.eq_rnDeriv (measurable_densityLimit _ _ _ _)
    (singular_compl _ _ _ _) (actionLaw_decomposition _ _ _ _)

theorem ae_likelihoodRatio_rnDeriv (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    ∀ᵐ s ∂H.actionLaw u, Tendsto (H.likelihoodRatio u J v coord s) atTop
      (𝓝 (((J.actionLaw v).rnDeriv (H.actionLaw u) s).toReal)) := by
  filter_upwards [densityLimit_eq_rnDeriv H u J v,
    (H.follows_actionLaw u).ae_likelihoodRatio J v] with s he hs
  obtain ⟨c, hc, ht⟩ := hs
  rwa [← he, densityLimit_eq ht, ENNReal.toReal_ofReal hc]

theorem actionLaw_ac_iff :
    H.actionLaw u ≪ J.actionLaw v ↔
      ∀ᵐ s ∂H.actionLaw u, Summable (H.hellinger u J v coord s) := by
  have : (H.actionLaw u).HaveLebesgueDecomposition (J.actionLaw v) :=
    ⟨⟨⟨_, _⟩, measurable_densityLimit _ _ _ _, singular_compl _ _ _ _,
      actionLaw_decomposition H u J v⟩⟩
  rw [← Measure.singularPart_eq_zero, singularPart_actionLaw, Measure.restrict_eq_zero]
  exact ae_iff.symm

theorem actionLaw_singular_iff :
    H.actionLaw u ⟂ₘ J.actionLaw v ↔
      ∀ᵐ s ∂H.actionLaw u, ¬ Summable (H.hellinger u J v coord s) := by
  rw [← Measure.singularPart_eq_self, singularPart_actionLaw]
  refine ⟨fun he => ?_, fun ha => Measure.restrict_eq_self_of_ae_mem ha⟩
  have hm := measurable_overlapSet H u J v
  have h0 : H.actionLaw u (H.overlapSet u J v) = 0 := by
    nth_rw 1 [← he]
    rw [Measure.restrict_apply hm, inter_compl_self, measure_empty]
  exact ae_iff.mpr (by simpa only [not_not, overlapSet] using h0)

theorem transfer_overlap {p : Stream → Prop} (he : ∀ᵐ s ∂J.actionLaw v, p s)
    (H : ProbePlan) (u : ℝ) :
    ∀ᵐ s ∂H.actionLaw u, Summable (H.hellinger u J v coord s) → p s := by
  have h : ∀ᵐ s ∂(J.actionLaw v).withDensity (J.densityLimit v H u), p s :=
    (withDensity_absolutelyContinuous (J.actionLaw v) (J.densityLimit v H u)).ae_le he
  rw [withDensity_limit, overlapSet_comm, ae_restrict_iff' (measurable_overlapSet _ _ _ _)] at h
  exact h

end Rati.SLT.DiscountProbe.ProbePlan
