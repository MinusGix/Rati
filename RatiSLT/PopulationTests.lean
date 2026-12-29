/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.WeakPanel
import Rati.Learning.PanelCube

/-!
# Population recovery needs a growing number of linear statistics

Allow a different finite experiment at every sample size. If its law
depends on a population only through some list of expectations, then
the length of that list must tend to infinity to estimate even one
infinite-range feature distribution, pointwise at every population.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Panel.Cube

theorem select_people {W X : Type*} {f : W → X} (d : ℕ) (hi : (range f).Infinite) :
    ∃ g : People d → W, Function.Injective (f ∘ g) := by
  let e := hi.natEmbedding _
  let j (a : People d) := (Fintype.equivFin (People d) a).val
  choose g hg using fun a => (e (j a)).property
  refine ⟨g, fun x y h => ?_⟩
  have u : j x = j y := e.injective (Subtype.ext ((hg x).symm.trans (h.trans (hg y))))
  exact (Fintype.equivFin _).injective (Fin.ext u)

variable {W X : Type*} [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.SeparableSpace X]
    {f : W → X} {d : ℕ} [NeZero d]

def family (g : People d → W) (x : Point d) : ProbabilityMeasure W :=
  ProbabilityMeasure.map (⟨(population x).toPMF.toMeasure, inferInstance⟩ :
    ProbabilityMeasure (People d)) g

omit [MetricSpace W] [BorelSpace W] in
theorem family_integral (g : People d → W) (x : Point d)
    {t : W → ℝ} (ht : Measurable t) :
    ∫ w, t w ∂(family g x : Measure W) = (population x).expect (t ∘ g) := by
  change (∫ w, t w ∂(population x).toPMF.toMeasure.map g) = _
  rw [integral_map (measurable_of_countable g).aemeasurable ht.aestronglyMeasurable]
  exact ProbDist.integral_toPMF _ _

theorem continuous_family (g : People d → W) : Continuous (family g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro t
  simp_rw [family_integral _ _ t.continuous.measurable]
  exact (show Continuous (fun z : Point d => (population z).expect (t ∘ g)) from
    continuous_finsetSum _ fun a _ => (continuous_mass a).mul continuous_const).tendsto x

theorem family_injective {g : People d → W} (hg : Function.Injective (f ∘ g))
    (hf : Continuous f) :
    InjOn (featureLaw f ∘ family g) (Metric.closedBall 0 2) := by
  have m : MeasurableEmbedding (f ∘ g) :=
    ⟨hg, measurable_of_countable _, fun s _ => ((to_countable s).image _).measurableSet⟩
  intro x hx y hy e
  have w := featureLaw_eq.mp e
  change ((population x).toPMF.toMeasure.map g).map f =
    ((population y).toPMF.toMeasure.map g).map f at w
  rw [Measure.map_map hf.measurable (measurable_of_countable g),
    Measure.map_map hf.measurable (measurable_of_countable g)] at w
  have a := PMF.toMeasure_injective (m.map_injective w)
  apply injective hx hy
  ext j
  have u := congrArg (fun p : PMF (People d) => p j) a
  rw [ProbDist.toPMF_apply, ProbDist.toPMF_apply] at u
  exact (ENNReal.ofReal_eq_ofReal_iff (ProbDist.nonneg _ _) (ProbDist.nonneg _ _)).mp u

variable {Y Q : ℕ → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (Q i)]
    {K : ∀ i, ProbabilityMeasure W → ProbDist (Y i) ℝ}
    {R : ∀ i, Y i → LevyProkhorov (ProbabilityMeasure X)}

/-- A list of population means may change with the horizon. The
number of observations or repeated uses of each mean is unrestricted. -/
theorem tests_grow (hf : Continuous f) (hi : (range f).Infinite)
    (hK : ∀ i y, Continuous fun μ => K i μ y)
    (h : Experiments.Consistent K (featureLaw f) R)
    (t : ∀ i, Q i → W → ℝ) (m : ∀ i q, Measurable (t i q))
    (use : ∀ i (μ ν : ProbabilityMeasure W),
      (∀ q, ∫ w, t i q w ∂(μ : Measure W) = ∫ w, t i q w ∂(ν : Measure W)) → K i μ = K i ν) :
    Tendsto (fun i => Fintype.card (Q i)) atTop atTop := by
  refine tendsto_atTop.mpr fun d => ?_
  by_cases a : d = 0
  · exact Eventually.of_forall fun _ => by simp [a]
  let _ : NeZero d := ⟨a⟩
  obtain ⟨g, hg⟩ := select_people d hi
  apply dimension (K := fun i x => K i (family g x)) (R := R)
    (fun i y => (hK i y).comp (continuous_family g))
    ((continuous_featureLaw hf).comp (continuous_family g))
    (family_injective hg hf) (fun x => h (family g x)) (fun i q => t i q ∘ g)
  intro i x z e
  apply use
  intro q
  rw [family_integral g x (m i q), family_integral g z (m i q)]
  exact e q

end Rati.SLT.BinaryEvidence.HistoryModel
