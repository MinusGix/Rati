/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationScalar
import Rati.Learning.AffineScores
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.Convex.Integral

/-!
# Affine statistics of a population are ordinary means

A continuous affine statistic on probability measures on a compact
metric space is the expectation of its values at point masses. Work
in finite projections of the graph, which are compact and convex.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Experiments MeasureTheory.LevyProkhorov

variable {W D : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    {v : ProbabilityMeasure W → ℝ} [MetricSpace D] {F : ProbabilityMeasure W → D}

/-- Hit the desired barycenter exactly on any finite family of
continuous tests, including the statistic itself. -/
theorem finite_barycenter (hc : Continuous v) (ha : (mixtures W).Affine v)
    {I : Type*} [Finite I] (f : I → W → ℝ) (hf : ∀ i, Continuous (f i))
    (μ : ProbabilityMeasure W) :
    ∃ ν : ProbabilityMeasure W, (∀ i, populationMean (f i) ν = populationMean (f i) μ) ∧
      v ν = populationMean (v ∘ diracProba) μ := by
  let := Fintype.ofFinite I
  let E (ν : ProbabilityMeasure W) (i : I) := populationMean (f i) ν
  let K := range fun ν => (E ν, v ν)
  have c : Continuous E := continuous_pi fun i => continuous_populationMean (hf i)
  have hk : IsClosed K := (isCompact_range (c.prodMk hc)).isClosed
  have cv : Convex ℝ K := BinaryLink.convex_affine_graph ha fun i =>
    affine_mean fun _ => (hf i).integrable_of_hasCompactSupport (.of_compactSpace _)
  let u (w : W) (i : I) := f i w
  let g := v ∘ diracProba
  have hu : Integrable u (μ : Measure W) :=
    (continuous_pi hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg : Integrable g (μ : Measure W) :=
    (hc.comp continuous_diracProba).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmem (w : W) : (u w, g w) ∈ K := by
    refine ⟨diracProba w, Prod.ext (funext fun i => ?_) rfl⟩
    exact integral_dirac (f i) w
  have h := cv.integral_mem hk (.of_forall hmem) (hu.prodMk hg)
  rw [integral_pair hu hg] at h
  obtain ⟨ν, he⟩ := h
  refine ⟨ν, fun i => ?_, congrArg Prod.snd he⟩
  have hi := congrFun (congrArg Prod.fst he) i
  exact hi.trans ((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).integral_comp_comm hu).symm

/-- Values on point masses determine every continuous affine statistic. -/
theorem affine_eq_mean (hc : Continuous v) (ha : (mixtures W).Affine v) :
    v = populationMean (v ∘ diracProba) := by
  funext μ
  by_contra he
  let f (g : BoundedContinuousFunction W ℝ) := populationMean g
  have hf (g) : Continuous (f g) := continuous_populationMean g.continuous
  have hd (ρ ν) (h : ∀ g, f g ρ = f g ν) : v ρ = v ν := congrArg v
    (ProbabilityMeasure.toMeasure_injective
      (ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => h g))
  obtain ⟨s, r, hr, hs⟩ := finite_tests hf hc hd (dist_pos.mpr he)
  obtain ⟨ν, hν, hν'⟩ := finite_barycenter hc ha
    (fun j : s => (j.val : W → ℝ)) (fun j => j.val.continuous) μ
  have hx : (fun j : s => f j.val ν) = (fun j : s => f j.val μ) := funext hν
  have hy := hs μ ν (by rw [hx, dist_self]; positivity)
  rw [hν'] at hy
  exact lt_irrefl _ hy

variable {p q : ProbabilityMeasure W}

/-- A mean that preserves the target, with its origin and scale fixed. -/
def Reads (F : ProbabilityMeasure W → D) (p q : ProbabilityMeasure W) (g : W → ℝ) : Prop :=
  Continuous g ∧ (mixtures W).Direction F p q (populationMean g)

theorem Reads.unique {g h : W → ℝ} (a : Reads F p q g) (b : Reads F p q h) : g = h := by
  funext w
  have eq := congrFun (a.2.unique b.2) (diracProba w)
  simpa [populationMean, diracProba] using eq

theorem reads_iff {g : W → ℝ} (hg : Continuous g) (hf : Continuous F) (hne : F p ≠ F q)
    (hp : populationMean g p = 1) (hq : populationMean g q = 0) :
    Reads F p q g ↔ ∀ μ ν, populationMean g μ = populationMean g ν → F μ = F ν :=
  ⟨fun h => h.2.determines, fun h =>
    ⟨hg, affine_mean (fun _ => hg.integrable_of_hasCompactSupport (.of_compactSpace _)),
      hp, hq, hne, h, hf⟩⟩

/-- A single affine observation per stage forces a unique continuous
individual score, up to the choice of origin and scale. -/
theorem reads_of_scalar {A : ℕ → Type*} [∀ i, Fintype (A i)]
    {P : Sequence (ProbabilityMeasure W) A} {R : Rule A D}
    {u : ℕ → ProbabilityMeasure W → ℝ} (hs : ScalarObservation (mixtures W) P u)
    (hc : Consistent P F R) (hf : Continuous F) (hne : F p ≠ F q) :
    ∃! g : W → ℝ, Reads F p q g := by
  obtain ⟨v, d, _⟩ := hs.unique_direction hc hf hne
  have hv := d.continuous
  have h : Reads F p q (v ∘ diracProba) :=
    ⟨hv.comp continuous_diracProba, (affine_eq_mean hv d.affine) ▸ d⟩
  exact ⟨_, h, fun _ a => a.unique h⟩

omit [MetricSpace W] [CompactSpace W] [BorelSpace W] in
/-- Equal record laws remain equal when diluted by a common background. -/
theorem population_segment {A : Type*} [Fintype A] (G : LawFamily W A)
    {μ ν : ProbabilityMeasure W} (e : G.population μ = G.population ν)
    (ρ : ProbabilityMeasure W) (t : ℝ) :
    G.population (segment ρ μ t) = G.population (segment ρ ν t) := by
  ext w
  change populationMean (fun x => G.law x w) _ = populationMean (fun x => G.law x w) _
  rw [segment_mean t (G.integrable _ _) (G.integrable _ _),
    segment_mean t (G.integrable _ _) (G.integrable _ _)]
  have he : populationMean (fun x => G.law x w) μ = populationMean (fun x => G.law x w) ν :=
    congrArg (fun p => p w) e
  rw [he]

/-- On a connected type space every decision value already occurs
at an entirely homogeneous population. A target measuring variation
between types can violate this even if it is scalar valued. -/
theorem Reads.point [PreconnectedSpace W] {g : W → ℝ} (h : Reads F p q g)
    (μ : ProbabilityMeasure W) : ∃ w : W, F (diracProba w) = F μ := by
  have he : populationMean g μ ∈ range g :=
    (isPreconnected_range h.1).convex.integral_mem (isCompact_range h.1).isClosed
      (.of_forall fun x => mem_range_self x)
      (h.1.integrable_of_hasCompactSupport (.of_compactSpace _))
  obtain ⟨w, hw⟩ := he
  exact ⟨w, h.2.determines _ _ ((integral_dirac g w).trans hw)⟩

end Rati.SLT.LawFamily
