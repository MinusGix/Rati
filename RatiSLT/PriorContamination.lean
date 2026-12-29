/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExceptionalRadii

/-! # A small change in prior can introduce new exceptional signals

The mixture stays within its contamination fraction in total variation.
Every component retains its atoms. A previously maximal atom can also
become exceptional when the other prior extends beyond its radius.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open ProductModel ProductModel.Edge ScaleIdentity
variable {μ ν : Measure ℝ} {f g : ℝ → ℝ} {p c : ℝ}
variable {a x : ℝ}
variable {b : ℝ}
variable {S : Set ℝ}
variable {t ε : ℝ}

def contaminate (t : ℝ) (μ ν : Measure ℝ) :=
  ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν

theorem contaminate_apply (μ ν : Measure ℝ) (t : ℝ) (S : Set ℝ) :
    contaminate t μ ν S = ENNReal.ofReal (1 - t) * μ S + ENNReal.ofReal t * ν S := by
  rw [contaminate, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]

theorem contaminate_one (ht : t ∈ Icc (0 : ℝ) 1) (hμ : μ S = 1) (hν : ν S = 1) :
    contaminate t μ ν S = 1 := by
  rw [contaminate_apply, hμ, hν, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]

theorem contaminate_zero (ht : t ∈ Ioo (0 : ℝ) 1) (μ ν : Measure ℝ) (S : Set ℝ) :
    contaminate t μ ν S = 0 ↔ μ S = 0 ∧ ν S = 0 := by
  rw [contaminate_apply, add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    mul_eq_zero, mul_eq_zero]
  simp only [(ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr ht.2)),
    ENNReal.ofReal_ne_zero_iff.mpr ht.1, false_or]

theorem contaminate_support (ht : t ∈ Ioo (0 : ℝ) 1) (μ ν : Measure ℝ) :
    (contaminate t μ ν).support = μ.support ∪ ν.support := by
  have ha : contaminate t μ ν ≪ μ + ν := by
    intro S hs
    rw [contaminate_zero ht]
    rwa [add_apply, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hs
  have hb : μ + ν ≪ contaminate t μ ν := by
    intro S hs
    rw [add_apply, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
    exact (contaminate_zero ht μ ν S).mp hs
  rw [← Measure.support_add]
  exact Set.Subset.antisymm ha.support_mono hb.support_mono

theorem contaminate_probability (ht : t ∈ Icc (0 : ℝ) 1) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (contaminate t μ ν) :=
  ⟨contaminate_one ht measure_univ measure_univ⟩

theorem contaminate_distance (ht : t ∈ Icc (0 : ℝ) 1) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (S : Set ℝ) :
    |(contaminate t μ ν).real S - μ.real S| ≤ t := by
  have he : (contaminate t μ ν).real S - μ.real S = t * (ν.real S - μ.real S) := by
    simp only [measureReal_def, contaminate_apply]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
    ring
  rw [he, abs_mul, abs_of_nonneg ht.1]
  apply mul_le_of_le_one_right ht.1
  have h (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : ρ.real S ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  exact abs_le.mpr ⟨by linarith only [(h ν).1, (h μ).2], by linarith only [(h ν).2, (h μ).1]⟩

section
variable (ht : t ∈ Ioo (0 : ℝ) 1) (hμ : μ ProductModel.unitInterval ≠ 0)
  (hν : ν ProductModel.unitInterval ≠ 0)
include ht hμ hν

theorem contaminate_radius :
    priorRadius (contaminate t μ ν) = max (priorRadius μ) (priorRadius ν) := by
  have hn : contaminate t μ ν ProductModel.unitInterval ≠ 0 :=
    fun h => hμ ((contaminate_zero ht _ _ _).mp h).1
  have he (x : ℝ) : x < priorRadius (contaminate t μ ν) ↔
      x < max (priorRadius μ) (priorRadius ν) := by
    rw [lt_max_iff, lt_priorRadius hn, lt_priorRadius hμ, lt_priorRadius hν]
    simp only [ne_eq, contaminate_zero ht]
    tauto
  exact le_antisymm (le_of_not_gt fun hh => ((he _).mp hh).false)
    (le_of_not_gt fun hh => ((he _).mpr hh).false)

theorem contaminate_unstable :
    r ∈ unstableRadii (contaminate t μ ν) ↔
      0 < r ∧ r < max (priorRadius μ) (priorRadius ν) ∧
      (μ (edge r ∩ ProductModel.unitInterval) ≠ 0 ∨
        ν (edge r ∩ ProductModel.unitInterval) ≠ 0) := by
  simp only [unstableRadii, mem_ofPred_eq, contaminate_radius ht hμ hν, ne_eq,
    contaminate_zero ht]
  tauto

theorem contaminate_same_radius (hr : priorRadius μ = priorRadius ν) :
    unstableRadii (contaminate t μ ν) = unstableRadii μ ∪ unstableRadii ν := by
  ext r
  rw [contaminate_unstable ht hμ hν, hr, max_self, mem_union]
  simp only [unstableRadii, mem_ofPred_eq, hr]
  tauto

theorem contaminate_diffuse [NullSingletonClass μ] (hr : priorRadius μ ≤ priorRadius ν) :
    unstableRadii (contaminate t μ ν) = unstableRadii ν := by
  ext r
  rw [contaminate_unstable ht hμ hν, max_eq_right hr]
  simp only [edge_null μ r, ne_eq, not_true, false_or, unstableRadii, mem_ofPred_eq]

end

end Rati.SLT.DiscountProbe.ProbePlan
