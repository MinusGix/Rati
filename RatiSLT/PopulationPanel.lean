/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PanelLimits
import RatiSLT.LawRank
import RatiSLT.HistoryModel

/-! # Independent panels of action histories

Each record starts a new parameter draw. Within a record the same
parameter applies throughout. No independence of actions inside
a record is assumed.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W X : Type*} [MeasurableSpace W] [MeasurableSpace X] (M : HistoryModel W)

/-- Use a known parameterization or restrict the allowed parameters. -/
def precomp (f : X → W) (hf : Measurable f) : HistoryModel X where
  rows n := ⟨(M.rows n).law ∘ f, fun a => ((M.rows n).measurable a).comp hf⟩
  stream := M.stream ∘ f
  prob x := M.prob (f x)
  hasRows x := M.hasRows (f x)

theorem precomp_law {f : X → W} (hf : Measurable f) (n : ℕ) (μ : ProbabilityMeasure X) :
    ((M.precomp f hf).rows n).population μ = (M.rows n).population (μ.map f) := by
  ext a
  exact (integral_map hf.aemeasurable ((M.rows n).measurable a).aestronglyMeasurable).symm

def takeRow {k n : ℕ} (h : k ≤ n) (a : Row n) : Row k := fun i => a (Fin.castLE h i)

theorem population_truncate {k n : ℕ} (h : k ≤ n) (μ : ProbabilityMeasure W) :
    ((M.rows n).population μ).map (takeRow h) = (M.rows k).population μ := by
  ext a
  let f (b : Row n) : ℝ := if takeRow h b = a then 1 else 0
  have he : ((M.rows n).population μ).map (takeRow h) a =
      ∫ p, f (history observations n p) ∂M.joint (μ : Measure W) := by
    rw [M.integral_prefix]
    simp [LawFamily.population, ProbDist.map_apply, f, mul_ite]
  rw [he]
  let g (b : Row k) : ℝ := if b = a then 1 else 0
  change (∫ p, g (history observations k p) ∂M.joint (μ : Measure W)) = _
  rw [M.integral_prefix]
  simp [LawFamily.population, g]

def panel : Panel.Design (ProbabilityMeasure W) Row where
  law n := (M.rows n).population
  take := takeRow
  truncate := M.population_truncate

theorem panel_ambiguous [MeasurableSingletonClass W] [Infinite W] {D : Type*}
    {F : ProbabilityMeasure W → D} (hf : Function.Injective F) : Panel.Ambiguous M.panel F := by
  intro n
  by_contra! h
  exact (M.rows n).population_noninjective fun {x y} he =>
    hf (by_contra fun hn => h x y hn he)

/-- A population sharing half its mass with each of two others. -/
def halfMix (μ ν : ProbabilityMeasure W) : ProbabilityMeasure W :=
  ⟨(2 : ℝ≥0∞)⁻¹ • ((μ : Measure W) + (ν : Measure W)), ⟨by
    rw [smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
      one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by simp)]⟩⟩

theorem halfMix_apply {A : Type*} [Fintype A] (P : LawFamily W A)
    (μ ν : ProbabilityMeasure W) (a : A) :
    P.population (halfMix μ ν) a = (P.population μ a + P.population ν a) / 2 := by
  change (∫ w, P.law w a ∂((2 : ℝ≥0∞)⁻¹ • ((μ : Measure W) + (ν : Measure W)))) = _
  rw [integral_smul_measure, integral_add_measure (P.integrable _ a) (P.integrable _ a)]
  simp [LawFamily.population, LawFamily.average_apply, div_eq_mul_inv, mul_comm]

private theorem overlap_half {A : Type*} [Fintype A] (p q r : ProbDist A ℝ)
    (h : ∀ a, r a = (p a + q a) / 2) : 1/2 ≤ 1 - tvDist p r := by
  rw [← sum_min_eq_one_sub_tvDist]
  have he : ∑ a, p a / 2 = 1/2 := by rw [← Finset.sum_div, p.sum_eq_one]
  rw [← he]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [h]
  exact le_min (by linarith [p.nonneg a]) (by linarith [q.nonneg a])

/-- Estimating any nonconstant functional over all populations
requires replication. At least one of the original two populations
has a different target from the midpoint. -/
theorem panel_persistent {D : Type*} {F : ProbabilityMeasure W → D}
    {μ ν : ProbabilityMeasure W} (hne : F μ ≠ F ν) : Panel.PersistentPair M.panel F := by
  by_cases he : F μ = F (halfMix μ ν)
  · refine ⟨ν, halfMix μ ν, fun h => hne (he.trans h.symm), 1/2, by constructor <;> norm_num,
      fun n => overlap_half _ ((M.rows n).population μ) _ ?_⟩
    exact fun a => (halfMix_apply _ _ _ a).trans (by rw [add_comm]; rfl)
  exact ⟨μ, halfMix μ ν, he, 1/2, by constructor <;> norm_num, fun n =>
    overlap_half _ ((M.rows n).population ν) _ (halfMix_apply _ _ _)⟩

/-- Even to recover only the distribution of a feature with infinite
range, no one finite horizon suffices. Restrict to a countable set
where the feature takes distinct values. -/
theorem feature_ambiguous [MeasurableSingletonClass X] {D : Type*}
    {f : W → X} (hf : Measurable f) (hi : (range f).Infinite)
    {F : ProbabilityMeasure W → D}
    (hs : ∀ μ ν, F μ = F ν → μ.map f = ν.map f) : Panel.Ambiguous M.panel F := by
  let e := hi.natEmbedding _
  choose g hg using fun i => (e i).property
  have hfg : MeasurableEmbedding (f ∘ g) := by
    refine ⟨?_, measurable_of_countable _, fun s _ => ((to_countable s).image _).measurableSet⟩
    intro i j he
    exact e.injective (Subtype.ext ((hg i).symm.trans (he.trans (hg j))))
  have hm := measurable_of_countable g
  let L := M.precomp g hm
  intro k
  obtain ⟨μ, ν, hne, he⟩ := L.panel_ambiguous Function.injective_id k
  refine ⟨μ.map g, ν.map g, ?_, ?_⟩
  · intro heq
    have h := congrArg ProbabilityMeasure.toMeasure (hs _ _ heq)
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hf hm] at h
    exact hne (ProbabilityMeasure.toMeasure_injective (hfg.map_injective h))
  exact (M.precomp_law hm k μ).symm.trans (he.trans (M.precomp_law hm k ν))

end Rati.SLT.BinaryEvidence.HistoryModel
