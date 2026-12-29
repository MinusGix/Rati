/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountLaws
import Rati.Learning.RankEndpoint

/-! # Every empirical rank law at every current rank

The same history admits any prescribed weak limit for its empirical
rank distribution, independently of the rank at the next decision.
A subsequence chosen this way works for all continuous responses.
-/

noncomputable section
namespace Rati.Learning.NormalRank
open ProbabilityTheory MeasureTheory Filter Set Occupation Tube
open scoped ENNReal Topology

variable {q w T Z : ℕ → ℝ} {p r : ℝ} {φ : ℕ → ℕ}
  {μ : ProbabilityMeasure ℝ}

abbrev UnitLaw (μ : ProbabilityMeasure ℝ) := carried (Icc (0 : ℝ) 1) μ

def AllLaws (q : ℕ → ℝ) :=
  ∀ p ∈ Icc (0 : ℝ) 1, ∀ μ, UnitLaw μ → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (q ∘ φ) atTop (𝓝 p) ∧ Tendsto (countLaw q ∘ φ) atTop (𝓝 μ)

theorem all_laws (hz : PrefixSupport Z) (hs : Stable T q) (hc : Clock T)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (he : Tendsto (fun i => q i - rank (-Z i)) atTop (𝓝 0)) : AllLaws q := by
  intro p hp μ hμ
  let F := fun z => (μ : Measure ℝ).real (Iio (rank z))
  have hF : ShareCurve F := by
    refine ⟨fun x y hxy => measureReal_mono ?_, fun _ =>
      ⟨measureReal_nonneg, measureReal_le_one⟩⟩
    exact fun _ h => lt_of_lt_of_le h (strict.monotone hxy)
  obtain ⟨V, hv⟩ := target hp
  let D := fun (_ : Unit) (z : ℝ) (i : ℕ) => q i < rank z
  obtain ⟨φ, hφ, hl, ht⟩ := hz.neg.simultaneous_final (D := D)
    (fun _ => ThresholdFamily.of_strict strict he) hF (fun n => -V n)
  simp only [neg_sub_neg] at hl
  have hh : Tendsto (fun n => Z (φ n - 1) - V n) atTop (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using hl.neg
  refine ⟨φ, hφ, last_rank hs hc he hφ.tendsto_atTop hv hh,
    limit_of_fractions hφ.tendsto_atTop hq hμ fun x hx => ?_⟩
  obtain ⟨z, rfl⟩ := onto hx
  exact ht () z

theorem AllLaws.joint (h : AllLaws q) (hu : ∀ i, q i ∈ Icc (0 : ℝ) 1) :
    MapClusterPt (p, μ) atTop (fun n => (q n, countLaw q n)) ↔
      p ∈ Icc (0 : ℝ) 1 ∧ UnitLaw μ := by
  constructor
  · intro hh
    obtain ⟨φ, _, ht⟩ := hh.tendsto_subseq
    have hl : Tendsto (q ∘ φ) atTop (𝓝 p) := ht.fst_nhds
    have hr : Tendsto (countLaw q ∘ φ) atTop (𝓝 μ) := ht.snd_nhds
    exact ⟨isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall fun _ => hu _),
      (compact_carried isCompact_Icc).isClosed.mem_of_tendsto hr
        (Eventually.of_forall fun _ => countLaw_carried hu _)⟩
  rintro ⟨hp, hμ⟩
  obtain ⟨φ, hφ, hl, hr⟩ := h p hp μ hμ
  exact MapClusterPt.of_comp hφ.tendsto_atTop (hl.prodMk_nhds hr).mapClusterPt

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {X : ℕ → E} {f : ℝ → E} {a : E} {ν : ProbabilityMeasure E}

def project (x : ℝ) := max 0 (min x 1)

theorem project_mem (x : ℝ) : project x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem project_eq (hp : p ∈ Icc (0 : ℝ) 1) : project p = p :=
  (congrArg (max 0) (min_eq_left hp.2)).trans (max_eq_right hp.1)

omit [MeasurableSpace E] [BorelSpace E] in
theorem project_continuous (hf : ContinuousOn f (Icc 0 1)) : Continuous (f ∘ project) :=
  hf.comp_continuous (by unfold project; fun_prop) project_mem

omit [MetricSpace E] [BorelSpace E] in
theorem project_map (hμ : UnitLaw μ) (f : ℝ → E) : μ.map (f ∘ project) = μ.map f := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  exact Measure.map_congr (hμ.mono fun _ hx => congrArg f (project_eq hx))

/-- One subsequence of ranks determines every report law, including vector reports. -/
theorem Response.map_law (h : Response w q X f) (ht : Tendsto φ atTop atTop)
    (hμ : UnitLaw μ) (hl : Tendsto (countLaw q ∘ φ) atTop (𝓝 μ)) :
    Tendsto (countLaw X ∘ φ) atTop (𝓝 (μ.map f)) := by
  rw [← project_map hμ]
  apply limit_transfer ht (limit_map hl (project_continuous h.cont))
  simpa only [Function.comp_apply, project_eq (h.unit _)] using h.error

theorem Response.joint_laws [TopologicalSpace.SeparableSpace E] (h : Response w q X f)
    (ha : AllLaws q) :
    MapClusterPt (a, ν) atTop (fun n => (X n, countLaw X n)) ↔
      (∃ p ∈ Icc (0 : ℝ) 1, f p = a) ∧ (∃ μ, UnitLaw μ ∧ μ.map f = ν) := by
  constructor
  · intro hh
    obtain ⟨φ, hφ, ht⟩ := hh.tendsto_subseq
    have hx : Tendsto (X ∘ φ) atTop (𝓝 a) := ht.fst_nhds
    obtain ⟨μ, hμ, ψ, hψ, he⟩ := (compact_carried isCompact_Icc).tendsto_subseq
      (x := countLaw q ∘ φ) (fun _ => countLaw_carried h.unit _)
    have hv := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    exact ⟨(h.cluster _).mp (MapClusterPt.of_comp hφ.tendsto_atTop hx.mapClusterPt),
      μ, hμ, tendsto_nhds_unique (h.map_law hv hμ he) (ht.snd_nhds.comp hψ.tendsto_atTop)⟩
  rintro ⟨⟨p, hp, rfl⟩, μ, hμ, rfl⟩
  obtain ⟨φ, hφ, ht, hl⟩ := ha p hp μ hμ
  have hv := hφ.tendsto_atTop
  exact MapClusterPt.of_comp hv ((h.along hv hp ht).prodMk_nhds (h.map_law hv hμ hl)).mapClusterPt

omit [MeasurableSpace E] [BorelSpace E] in
/-- Change the parameter of a family of reports by a continuous rank transformation. -/
theorem Response.reindex {U : ℕ → ℝ} {g : ℝ → ℝ}
    (h : Response w q X f) (hr : Response w U q g) (hg : MapsTo g (Icc 0 1) (Icc 0 1)) :
    Response w U X (f ∘ g) := by
  refine ⟨hr.weights, hr.calibrated, hr.unit, h.cont.comp hr.cont hg, ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h.cont) _ (half_pos hε)
  filter_upwards [hr.error.eventually (gt_mem_nhds hd),
    h.error.eventually (gt_mem_nhds (half_pos hε))] with i hi hl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact (dist_triangle _ (f (q i)) _).trans_lt
    ((add_lt_add hl (hu _ (h.unit i) _ (hg (hr.unit i)) hi)).trans_eq (add_halves ε))

end Rati.Learning.NormalRank
