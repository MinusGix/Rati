/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RankLaws

/-! # Lifting arbitrary laws on a continuous response curve

A report may repeat at several ranks. Select the least such rank
by a Borel function. This gives an explicit lift of a probability
measure, without an injectivity condition or a density assumption.
-/

noncomputable section
namespace Rati.Learning.NormalRank
open ProbabilityTheory MeasureTheory Filter Set Occupation Tube
open scoped ENNReal Topology

variable {q w T Z : ℕ → ℝ} {p r : ℝ} {φ : ℕ → ℕ}
  {μ : ProbabilityMeasure ℝ}

variable {E : Type*} [MetricSpace E] {f : ℝ → E} {a : E} {X : ℕ → E}

def firstRank (f : ℝ → E) (a : E) := sInf (Icc (0 : ℝ) 1 ∩ f ⁻¹' {a})

theorem firstRank_right (hf : Continuous f) (ha : a ∈ f '' Icc (0 : ℝ) 1) :
    firstRank f a ∈ Icc (0 : ℝ) 1 ∧ f (firstRank f a) = a := by
  apply (isCompact_Icc.inter_right (isClosed_singleton.preimage hf)).sInf_mem
  obtain ⟨p, hp, rfl⟩ := ha
  exact ⟨p, hp, rfl⟩

omit [MetricSpace E] in
theorem firstRank_le (hp : p ∈ Icc (0 : ℝ) 1) (f : ℝ → E) : firstRank f (f p) ≤ p :=
  csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨hp, rfl⟩

omit [MetricSpace E] in
theorem firstRank_outside (ha : a ∉ f '' Icc (0 : ℝ) 1) : firstRank f a = 0 := by
  unfold firstRank
  have he : Icc (0 : ℝ) 1 ∩ f ⁻¹' {a} = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun p hp => ha ⟨p, hp.1, hp.2⟩
  rw [he, Real.sInf_empty]

variable [MeasurableSpace E] [BorelSpace E] {ν : ProbabilityMeasure E}

theorem firstRank_measurable (hf : Continuous f) : Measurable (firstRank f) := by
  apply measurable_of_Iic
  intro c
  let U := Icc (0 : ℝ) 1
  have he : firstRank f ⁻¹' Iic c =
      (f '' (U ∩ Iic c)) ∪ (if 0 ≤ c then (f '' U)ᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ f '' U
    · have h0 : x ∉ (if 0 ≤ c then (f '' U)ᶜ else ∅) := by
        split
        · exact fun h => h hx
        exact notMem_empty _
      rw [mem_union, or_iff_left h0]
      obtain ⟨h1, h2⟩ := firstRank_right hf hx
      refine ⟨fun h => ⟨_, ⟨h1, h⟩, h2⟩, ?_⟩
      rintro ⟨p, hp, rfl⟩
      exact (firstRank_le hp.1 f).trans hp.2
    have hn : x ∉ f '' (U ∩ Iic c) :=
      fun h => hx (image_mono inter_subset_left h)
    rw [mem_union, or_iff_right hn, mem_preimage, mem_Iic, firstRank_outside hx]
    split <;> simp_all only [mem_compl_iff, notMem_empty, not_false_eq_true, iff_self]
  rw [he]
  apply MeasurableSet.union ((isCompact_Icc.inter_right isClosed_Iic).image hf).measurableSet
  split
  · exact (isCompact_Icc.image hf).measurableSet.compl
  exact MeasurableSet.empty

theorem lift_law (hf : ContinuousOn f (Icc 0 1)) :
    (∃ μ, UnitLaw μ ∧ μ.map f = ν) ↔ carried (f '' Icc (0 : ℝ) 1) ν := by
  let U := Icc (0 : ℝ) 1
  let g := f ∘ project
  have hg : Continuous g := project_continuous hf
  have hi : f '' U = g '' U := image_congr (fun x hx => (congrArg f (project_eq hx)).symm)
  rw [hi]
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    rw [← project_map hμ f]
    change ∀ᵐ x ∂(μ : Measure ℝ).map g, x ∈ g '' U
    have hm : MeasurableSet (g '' U) := (isCompact_Icc.image hg).measurableSet
    exact (ae_map_iff hg.measurable.aemeasurable hm).mpr
      (hμ.mono fun _ hx => mem_image_of_mem g hx)
  intro hν
  have hm := firstRank_measurable hg
  have he := hν.mono fun _ hx => firstRank_right hg hx
  have hu : UnitLaw (ν.map (firstRank g)) := by
    change ∀ᵐ x ∂(ν : Measure E).map (firstRank g), x ∈ Icc (0 : ℝ) 1
    exact (ae_map_iff hm.aemeasurable measurableSet_Icc).mpr (he.mono fun _ hx => hx.1)
  refine ⟨_, hu, ?_⟩
  rw [← project_map hu]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, Measure.map_map
    hg.measurable hm, Measure.map_congr (show g ∘ firstRank g =ᵐ[(ν : Measure E)] id
      from he.mono fun _ hx => hx.2), Measure.map_id]

variable [TopologicalSpace.SeparableSpace E]

theorem Response.full_laws (h : Response w q X f) (ha : AllLaws q) :
    MapClusterPt (a, ν) atTop (fun n => (X n, countLaw X n)) ↔
      a ∈ f '' Icc (0 : ℝ) 1 ∧ carried (f '' Icc (0 : ℝ) 1) ν := by
  rw [h.joint_laws ha, lift_law h.cont]
  rfl

theorem Response.slow_laws (h : Response w q X f) (hs : Stable T q) (hc : Clock T)
    (hg : BoundedGain T) :
    MapClusterPt (a, ν) atTop (fun n => (X n, countLaw X n)) ↔
      a ∈ f '' Icc (0 : ℝ) 1 ∧ ν = pointLaw a := by
  constructor
  · intro hh
    obtain ⟨φ, hφ, ht⟩ := hh.tendsto_subseq
    have hx : Tendsto (X ∘ φ) atTop (𝓝 a) := ht.fst_nhds
    exact ⟨(h.cluster _).mp (MapClusterPt.of_comp hφ.tendsto_atTop hx.mapClusterPt),
      tendsto_nhds_unique ht.snd_nhds ((h.stable hs).law hc hg hφ.tendsto_atTop hx)⟩
  rintro ⟨ha, rfl⟩
  obtain ⟨φ, hφ, hl⟩ := ((h.cluster a).mpr ha).tendsto_subseq
  exact MapClusterPt.of_comp hφ.tendsto_atTop
    (hl.prodMk_nhds ((h.stable hs).law hc hg hφ.tendsto_atTop hl)).mapClusterPt

end Rati.Learning.NormalRank
