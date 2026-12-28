/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Prefix events on an infinite stream of observations
-/

@[expose] public section
noncomputable section
namespace Rati.Learning.ProbDist
open MeasureTheory Filter Set Topology

variable {E : Type*} (n : ℕ)

/-- Observe the first `n` letters of one stream. -/
def samplePrefix (x : ℕ → E) : Fin n → E := fun i => x i

variable [MeasurableSpace E]

theorem measurable_prefix : Measurable (samplePrefix n (E := E)) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

variable [MeasurableSingletonClass E]

theorem prefix_singleton (μ : Measure E) [IsProbabilityMeasure μ] (w : Fin n → E) :
    ((Measure.infinitePi fun _ : ℕ => μ).map (samplePrefix n)) {w} =
      ∏ i, μ {w i} := by
  let t (i : ℕ) := if h : i < n then {w ⟨i,h⟩} else (∅ : Set E)
  have hm (i : ℕ) (_ : i ∈ Finset.range n) : MeasurableSet (t i) := by
    unfold t
    split <;> simp
  have he : samplePrefix n ⁻¹' {w} = (↑(Finset.range n) : Set ℕ).pi t := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,funext_iff,Set.mem_pi,Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro h i hi
      simpa only [samplePrefix,t,dite_eq_left hi,mem_singleton_iff] using h ⟨i,hi⟩
    intro h i
    simpa only [samplePrefix,t,dite_eq_left i.isLt,mem_singleton_iff] using h i i.isLt
  rw [Measure.map_apply (measurable_prefix n) (measurableSet_singleton w),he,
    Measure.infinitePi_pi _ hm,← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => by rw [show t i.val = {w i} by simp [t]]

end Rati.Learning.ProbDist
