/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Learning.StreamProduct
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-!
# Comparing laws on a whole stream using only prefix probabilities

An increasing continuous comparison function valid uniformly in
the prefix length also works on the generated sigma algebra. This
includes power bounds and mutual absolute continuity.
-/

@[expose] public section
noncomputable section
namespace Rati.Learning.ProbDist

open MeasureTheory Filter Set
open scoped ENNReal Topology symmDiff

variable {E : Type*} [MeasurableSpace E] {P Q : Measure (ℕ → E)}
  [IsFiniteMeasure P] [IsFiniteMeasure Q] {φ : ℝ → ℝ}

theorem cylinder_prefix {s : Set (ℕ → E)} (hs : s ∈ measurableCylinders fun _ : ℕ => E) :
    ∃ n : ℕ, ∃ A : Set (Fin n → E), MeasurableSet A ∧ s = samplePrefix n ⁻¹' A := by
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hs
  let n := I.sup id + 1
  let i (j : I) : Fin n := ⟨j, Nat.lt_succ_of_le (Finset.le_sup (f := id) j.property)⟩
  let f (x : Fin n → E) := fun j : I => x (i j)
  exact ⟨n, f ⁻¹' S, hS.preimage (Measurable.of_eval fun j => measurable_pi_apply (i j)), rfl⟩

private theorem approx_prefix {s : Set (ℕ → E)} (hs : MeasurableSet s)
    (P Q : Measure (ℕ → E)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ A : Set (Fin n → E), MeasurableSet A ∧
      P.real s ≤ P.real (samplePrefix n ⁻¹' A) + ε ∧
      Q.real (samplePrefix n ⁻¹' A) ≤ Q.real s + ε := by
  let C := measurableCylinders (fun _ : ℕ => E)
  have hh : ∃ D : Set (Set (ℕ → E)), D.Countable ∧ D ⊆ C ∧ (P + Q) (⋃₀ D)ᶜ = 0 := by
    exact ⟨{univ}, countable_singleton _,
      singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
  obtain ⟨t, ht, he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hh generateFrom_measurableCylinders.symm hs
    (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨n, A, hA, h⟩ := cylinder_prefix ht
  refine ⟨n, A, hA, ?_⟩
  rw [← h]
  rw [add_apply] at he
  have hl : P.real (s \ t) ≤ ε := by
    have hi : s \ t ⊆ t ∆ s := subset_union_right
    exact (measureReal_mono hi).trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((le_add_right le_rfl).trans he.le)).trans_eq (ENNReal.toReal_ofReal hε.le))
  have hu : Q.real (t \ s) ≤ ε := by
    have hi : t \ s ⊆ t ∆ s := subset_union_left
    exact (measureReal_mono hi).trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((le_add_left le_rfl).trans he.le)).trans_eq (ENNReal.toReal_ofReal hε.le))
  exact ⟨sub_le_iff_le_add'.mp ((le_measureReal_sdiff (by finiteness)).trans hl),
    sub_le_iff_le_add'.mp ((le_measureReal_sdiff (by finiteness)).trans hu)⟩

theorem stream_comparison (hc : Continuous φ) (hm : Monotone φ)
    (h : ∀ n : ℕ, ∀ A : Set (Fin n → E), MeasurableSet A →
      P.real (samplePrefix n ⁻¹' A) ≤ φ (Q.real (samplePrefix n ⁻¹' A)))
    {s : Set (ℕ → E)} (hs : MeasurableSet s) : P.real s ≤ φ (Q.real s) := by
  have ht : Tendsto (fun ε => φ (Q.real s + ε) + ε) (𝓝[>] 0) (𝓝 (φ (Q.real s))) := by
    have hφ : Continuous (fun ε => φ (Q.real s + ε) + ε) := by fun_prop
    simpa only [add_zero] using (hφ.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n, A, hA, hl, hu⟩ := approx_prefix hs P Q (show 0 < ε from hε)
  exact hl.trans (add_le_add_left ((h n A hA).trans (hm hu)) _)

theorem stream_absolutelyContinuous (hc : Continuous φ) (hm : Monotone φ) (hz : φ 0 = 0)
    (h : ∀ n : ℕ, ∀ A : Set (Fin n → E), MeasurableSet A →
      P.real (samplePrefix n ⁻¹' A) ≤ φ (Q.real (samplePrefix n ⁻¹' A))) : P ≪ Q := by
  refine Measure.AbsolutelyContinuous.mk fun s hs he => ?_
  have hh := stream_comparison hc hm h hs
  rw [show Q.real s = 0 by simp [Measure.real, he], hz] at hh
  rw [← ofReal_measureReal (μ := P) (s := s), ENNReal.ofReal_eq_zero]
  exact hh

end Rati.Learning.ProbDist
