/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreCriterion
import RatiSLTExamples.RewardPanel

/-! # Does the population mean reward require long records?

Any score on a fixed finite record has a bounded, real analytic
expectation in the reward at fixed amplitude. This obstructs even
the recovery of the mean when a slice of the parameter set is infinite.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open BinaryEvidence.HistoryModel ProbabilityTheory
open scoped ENNReal Topology

variable {K : Set (ℝ × ℝ)} {α : ℝ} {n N : ℕ → ℕ}
open LawFamily

private theorem analytic_choice (b : Bool) (z : ℝ) :
    AnalyticAt ℝ (fun x => choice x b) z := by
  let e := fun a x => Real.exp (1 * (sign a * x))
  have he (a) : AnalyticAt ℝ (e a) z := by
    unfold e
    exact AnalyticAt.rexp' (by fun_prop)
  simp only [choice, Rati.Irrationality.boltzPolicy_apply, Fintype.sum_bool]
  exact (he b).div ((he true).add (he false))
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

theorem analytic_expected_score (α y : ℝ) {k : ℕ} (t : Row k → ℝ) :
    AnalyticOnNhd ℝ (fun x => ((model α).rows k).law (x, y) |>.expect t) univ := by
  intro x _
  change AnalyticAt ℝ
    (fun z => (((powerPlan α).readout (response (z, y))).law 1 k).expect t) x
  simp only [ProbDist.expect, law_apply, likelihood, probes, readout, powerPlan, fixed, mul_one]
  apply Finset.analyticAt_fun_sum
  intro a _
  refine AnalyticAt.mul (g := fun _ => t a) ?_ analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  let d := decay α (i.val + 1)
  have hh : AnalyticAt ℝ (fun z => response (z, y) d) x := by
    unfold response curve
    exact AnalyticAt.div_const (by fun_prop)
  exact (analytic_choice (a i) _).comp hh

variable [CompactSpace K] {y : ℝ} {g : K → ℝ}

/-- Agreement on an infinite slice forces agreement on the whole
real line, where the expected score is bounded by its largest entry. -/
theorem no_unbiased_table (α : ℝ) (hi : {x | (x, y) ∈ K}.Infinite)
    {u : ℝ → ℝ} (hu : AnalyticOnNhd ℝ u univ) (hb : ∀ B, ∃ x, B < u x)
    (he : ∀ x (hx : (x, y) ∈ K), g ⟨(x, y), hx⟩ = u x) (k : ℕ) :
    ¬ ∃ t : Row k → ℝ, ∀ w, (((restricted α K).rows k).law w).expect t = g w := by
  rintro ⟨t, ht⟩
  have hk := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
  obtain ⟨x, _, hx⟩ := hi.exists_accPt_of_subset_isCompact (hk.image continuous_fst)
    (fun a ha => ⟨(a, y), ha, rfl⟩)
  have hh := (analytic_expected_score α y t).eq_of_frequently_eq hu
    ((accPt_iff_frequently_nhdsNE.mp hx).mono fun a ha => (ht ⟨(a, y), ha⟩).trans (he a ha))
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  obtain ⟨z, hz⟩ := hb (t a)
  let p := ((model α).rows k).law (z, y)
  have hp : p.expect t ≤ t a :=
    (p.expect_mono fun b => ha b (Finset.mem_univ b)).trans_eq (p.expect_const (t a))
  exact hz.not_ge ((congrFun hh z).symm.trans_le hp)

theorem panel_mean_iff (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2) (hg : Continuous g) :
    Panel.Identified (restricted α K).panel (populationMean g) ↔ RespectsZero g := by
  rw [← panel_feature_iff ha hy hg,
    mean_label_iff (continuous_coefficients.comp continuous_subtype_val) hg
      (restricted_laws ha hy),
    feature_identified_iff (continuous_coefficients.comp continuous_subtype_val) hg
      (restricted_laws ha hy)]

/-- Taking more actions and averaging a score of each person's
record learns every continuous population mean respecting the axes. -/
theorem mean_scores (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hg : Continuous g) (hz : RespectsZero g)
    (hn : Tendsto n atTop atTop) (hN : Tendsto N atTop atTop) :
    ∃ t : (i : ℕ) → Row (n i) → ℝ, Panel.Uniform (n := n) (N := N)
      (restricted α K).panel (populationMean g) (fun i => scoreMean (t i)) :=
  score_uniform (continuous_records α hy) hg (((panel_mean_iff ha hy hg).mpr hz).along hn) hN

/-- At any fixed positive power this includes mean reward and every
positive integer moment on an infinite fixed-amplitude slice. -/
theorem analytic_mean_iff (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2) (hg : Continuous g)
    (hi : {x | (x, y) ∈ K}.Infinite)
    {u : ℝ → ℝ} (hu : AnalyticOnNhd ℝ u univ) (hb : ∀ B, ∃ x, B < u x)
    (he : ∀ x (hx : (x, y) ∈ K), g ⟨(x, y), hx⟩ = u x) :
    (∃ R : Panel.Estimator Row ℝ n N,
      Panel.Consistent (restricted α K).panel (populationMean g) R) ↔
      RespectsZero g ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop := by
  have hc := continuous_records α hy
  have ham : Panel.Ambiguous (restricted α K).panel (populationMean g) := by
    intro k
    have h := no_unbiased_table α hi hu hb he k
    rw [unbiased_iff (hc k) hg] at h
    push Not at h
    obtain ⟨μ, ν, heq, hne⟩ := h
    exact ⟨μ, ν, hne, heq⟩
  rw [panel_resources hc (continuous_populationMean hg) ham, panel_mean_iff ha hy hg]

def rewardOn (K : Set (ℝ × ℝ)) (w : K) : ℝ := w.val.1

theorem mean_reward_iff (ha : 0 < α) (hy : ∀ w : K, 0 < w.val.2)
    (hi : {x | (x, y) ∈ K}.Infinite) :
    (∃ R : Panel.Estimator Row ℝ n N,
      Panel.Consistent (restricted α K).panel (populationMean (rewardOn K)) R) ↔
      Tendsto n atTop atTop ∧ Tendsto N atTop atTop := by
  have hg : Continuous (rewardOn K) := continuous_fst.comp continuous_subtype_val
  have hz : RespectsZero (rewardOn K) := by
    intro w v hw hv
    exact ((mul_eq_zero.mp hw).resolve_right (hy w).ne').trans
      ((mul_eq_zero.mp hv).resolve_right (hy v).ne').symm
  rw [analytic_mean_iff ha (fun w => (hy w).le) hg hi
    (u := id) (fun _ _ => analyticAt_id) (fun B => ⟨B + 1, lt_add_one _⟩) (fun _ _ => rfl),
    and_iff_right hz]

end Rati.SLT.DiscountProbe.Saturating
