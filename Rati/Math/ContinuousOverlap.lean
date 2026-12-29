/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith

/-! # Approximating the optimal test by a continuous function

The overlap of two probability measures is the least total error
of a binary test. On compact metric spaces continuous randomized
tests approach this value arbitrarily closely.
-/

public section
namespace Rati.Math
open MeasureTheory Set
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem open_relaxation (μ : Measure X) [IsProbabilityMeasure μ]
    (s : Set X) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ⊇ s, IsOpen U ∧ μ.real U < μ.real s + ε := by
  obtain ⟨U, hs, ho, he⟩ := s.exists_isOpen_lt_add (measure_ne_top μ s)
    (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨U, hs, ho, ?_⟩
  have ht := (ENNReal.toReal_lt_toReal (measure_ne_top μ U)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mpr he
  rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at ht

private theorem integral_of_test {U : Set X} (hU : IsOpen U) {f : X → ℝ}
    (hf : Continuous f) (hb : ∀ x, f x ≤ 1) (hz : ∀ x ∈ Uᶜ, f x = 0) :
    (∫ x, f x ∂μ) ≤ μ.real U := by
  rw [← integral_indicator_one hU.measurableSet]
  refine integral_mono (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((integrable_const (1 : ℝ)).indicator hU.measurableSet) (fun x => ?_)
  by_cases h : x ∈ U
  · rw [indicator_of_mem h]
    exact hb x
  rw [indicator_of_notMem h, hz x h]

theorem continuous_test (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      1 - ((∫ x, f x ∂μ) - ∫ x, f x ∂ν) < (μ ⊓ ν).real univ + ε := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le (μ := μ) inf_le_left
  have hh : 0 < ε / 3 := by linarith
  have hi : (μ ⊓ ν) univ < (μ ⊓ ν) univ + ENNReal.ofReal (ε / 3) :=
    ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hh).ne'
  nth_rw 1 [Measure.inf_apply MeasurableSet.univ] at hi
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := sInf_lt_iff.mp hi
  rw [inter_univ, inter_univ] at hs
  have hc : μ.real s + ν.real sᶜ < (μ ⊓ ν).real univ + ε / 3 := by
    have ht := (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mpr hs
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hh.le] at ht
  obtain ⟨U, hU, hU', hμ⟩ := open_relaxation μ s hh
  obtain ⟨V, hV, hV', hν⟩ := open_relaxation ν sᶜ hh
  have hd : Disjoint Vᶜ Uᶜ :=
    disjoint_left.mpr fun x hx hy => hx (hV (fun h => hy (hU h)))
  obtain ⟨f, h₀, h₁, hf⟩ := exists_continuous_zero_one_of_isClosed
    hV'.isClosed_compl hU'.isClosed_compl hd
  refine ⟨f, f.continuous, hf, ?_⟩
  have hl := integral_of_test (μ := μ) hU' (continuous_const.sub f.continuous)
    (fun x => sub_le_self 1 (hf x).1) (fun x hx => sub_eq_zero.mpr (h₁ hx).symm)
  have hr := integral_of_test (μ := ν) hV' f.continuous (fun x => (hf x).2) (fun x => @h₀ x)
  change (∫ x, 1 - f x ∂μ) ≤ μ.real U at hl
  rw [integral_sub (integrable_const _)
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)), integral_const,
    probReal_univ, one_smul] at hl
  linarith

end Rati.Math
