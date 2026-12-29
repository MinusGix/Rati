/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Martingale.Convergence

/-! # Lévy's upward theorem for whole conditional distributions

First fix a countable algebra containing a basis. Almost sure convergence
for each of these events is simultaneous on a single full-measure set.
The portmanteau theorem then gives weak convergence there.
-/

@[expose] public section
noncomputable section
namespace Rati.Learning

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology

variable {Ω T : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace T] [TopologicalSpace T] [SecondCountableTopology T]
    [OpensMeasurableSpace T]

theorem ae_weak_of_ae_measureReal {p : ℕ → Ω → ProbabilityMeasure T}
    {q : Ω → ProbabilityMeasure T}
    (h : ∀ A : Set T, MeasurableSet A → ∀ᵐ x ∂P,
      Tendsto (fun n => (p n x : Measure T).real A) atTop (𝓝 ((q x : Measure T).real A))) :
    ∀ᵐ x ∂P, Tendsto (fun n => p n x) atTop (𝓝 (q x)) := by
  let B := countableBasis T
  let S := generateSetAlgebra B
  have hc : S.Countable := countable_generateSetAlgebra (countable_countableBasis T)
  have hs : IsPiSystem S := fun _ hu _ hv _ => isSetAlgebra_generateSetAlgebra.inter_mem hu hv
  have hm : ∀ A ∈ S, MeasurableSet A := by
    intro A hA
    induction hA using generateSetAlgebra_induction with
    | base t ht => exact ((isBasis_countableBasis T).isOpen ht).measurableSet
    | empty => exact MeasurableSet.empty
    | compl _ _ ht => exact ht.compl
    | union _ _ _ _ hu hv => exact hu.union hv
  filter_upwards [(ae_ball_iff hc).mpr fun A hA => h A (hm A hA)] with x hx
  refine hs.tendsto_probabilityMeasure_of_tendsto_of_mem hm ?_ ?_
  · intro u hu t ht
    obtain ⟨b, hb, htb, hbu⟩ := (isBasis_countableBasis T).mem_nhds_iff.mp (hu.mem_nhds ht)
    exact ⟨b, self_subset_generateSetAlgebra hb,
      ((isBasis_countableBasis T).isOpen hb).mem_nhds htb, hbu⟩
  · intro A hA
    apply NNReal.tendsto_coe.mp
    simpa only [ProbabilityMeasure.measureReal_eq_coe_coeFn] using hx A hA

variable [IsFiniteMeasure P] [StandardBorelSpace T] [Nonempty T]
    {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)] {B : Type*} [MeasurableSpace B]
    {X : (n : ℕ) → Ω → A n} {Y : Ω → T} {Z : Ω → B}

/-- Conditional laws of Y given the observations at time n converge
weakly to the law given the entire observation, almost surely. -/
theorem ae_tendsto_condDistrib (F : Filtration ℕ m)
    (hx : ∀ n, Measurable (X n)) (hy : Measurable Y) (hz : Measurable Z)
    (hf : ∀ n, F n = MeasurableSpace.comap (X n) inferInstance)
    (hl : (⨆ n, F n) = MeasurableSpace.comap Z inferInstance) :
    ∀ᵐ x ∂P, Tendsto
      (fun n => (condDistrib Y (X n) P (X n x)).toProbabilityMeasure)
      atTop (𝓝 (condDistrib Y Z P (Z x)).toProbabilityMeasure) := by
  refine ae_weak_of_ae_measureReal (P := P)
    (p := fun n x => ⟨condDistrib Y (X n) P (X n x), inferInstance⟩)
    (q := fun x => ⟨condDistrib Y Z P (Z x), inferInstance⟩) fun S hS => ?_
  have he (n : ℕ) := condDistrib_ae_eq_condExp (μ := P) (hx n) hy hS
  filter_upwards [ae_all_iff.mpr he, condDistrib_ae_eq_condExp (μ := P) hz hy hS,
    tendsto_ae_condExp (μ := P) (ℱ := F) ((Y ⁻¹' S).indicator (fun _ => (1 : ℝ)))]
    with x hxf hxl ht
  rw [hl] at ht
  have hx' (n : ℕ) : P[(Y ⁻¹' S).indicator (fun _ => (1 : ℝ)) | F n] x =
      (condDistrib Y (X n) P (X n x)).real S := by
    rw [hf n]
    exact (hxf n).symm
  rw [← hxl] at ht
  exact ht.congr hx'

end Rati.Learning
