/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExceptionalRadii

/-! # Prescribing every signal magnitude where square cost oscillates

Push a geometric law forward along an enumeration of the desired
set together with the maximal radius. The latter atom supplies
positive outer mass at every other selected radius.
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

private def indexLaw : Measure ℕ :=
  Measure.sum fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (1 / 2)) • Measure.dirac n

private instance : IsProbabilityMeasure indexLaw := by
  have hh := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_right (1 / 2)
  rw [show (1 - (1 / 2 : ℝ))⁻¹ * (1 / 2) = 1 by norm_num] at hh
  exact hh.isProbabilityMeasure_sum_dirac (fun _ => by positivity)

def enumeratedPrior (z : ℕ → ℝ) := indexLaw.map z

instance (z : ℕ → ℝ) : IsProbabilityMeasure (enumeratedPrior z) where
  measure_univ := by
    rw [enumeratedPrior, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      preimage_univ, measure_univ]

theorem enumerated_mass (z : ℕ → ℝ) (hS : MeasurableSet S) :
    enumeratedPrior z S ≠ 0 ↔ ∃ n, z n ∈ S := by
  rw [enumeratedPrior, Measure.map_apply Measurable.of_discrete hS]
  constructor
  · intro hh
    by_contra! hn
    exact hh ((congrArg _ (show z ⁻¹' S = ∅ by ext i; simp [hn i])).trans (measure_empty))
  rintro ⟨n, hn⟩
  have hv : 0 < indexLaw {n} := by
    rw [indexLaw, Measure.sum_smul_dirac_singleton, ENNReal.ofReal_pos]
    positivity
  exact (hv.trans_le (measure_mono (singleton_subset_iff.mpr hn))).ne'

/-- Every countable subset of the open radius range occurs, with the
outermost radius and all exceptional radii fixed in advance. -/
theorem prescribe_radii (hr : r ∈ Icc (0 : ℝ) 1) (hc : S.Countable)
    (hs : S ⊆ Ioo (0 : ℝ) r) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ ProductModel.unitInterval = 1 ∧
      priorRadius μ = r ∧ unstableRadii μ = S := by
  obtain ⟨z, hz⟩ := (hc.insert r).exists_eq_range (insert_nonempty r S)
  have hu (n : ℕ) : z n ∈ insert r S := hz.symm ▸ mem_range_self n
  have hb (n : ℕ) : 0 ≤ z n ∧ z n ≤ r := by
    rcases hu n with he | he
    · rw [he]
      exact ⟨hr.1, le_rfl⟩
    exact ⟨(hs he).1.le, (hs he).2.le⟩
  have hm (n : ℕ) : z n ∈ ProductModel.unitInterval :=
    ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hb n).1, (hb n).2.trans hr.2⟩
  have hp : enumeratedPrior z ProductModel.unitInterval = 1 := by
    rw [enumeratedPrior, Measure.map_apply Measurable.of_discrete measurableSet_Icc,
      preimage_eq_univ_iff.mpr (range_subset_iff.mpr hm), measure_univ]
  have hμ := hp.trans_ne one_ne_zero
  have htop : priorRadius (enumeratedPrior z) = r := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨n, hn, _⟩ := (enumerated_mass _ ((outside_measurable _).inter
        measurableSet_Icc)).mp ((lt_priorRadius hμ).mp h)
      change r < |z n| at hn
      rw [abs_of_nonneg (hb n).1] at hn
      exact hn.not_ge (hb n).2
    by_contra! h
    obtain ⟨n, hn⟩ := (show r ∈ range z from hz ▸ mem_insert _ _)
    have ht := (lt_priorRadius (r := priorRadius (enumeratedPrior z)) hμ).mpr
      ((enumerated_mass _ ((outside_measurable _).inter measurableSet_Icc)).mpr
        ⟨n, (show priorRadius (enumeratedPrior z) < |z n| by
          rw [hn, abs_of_nonneg hr.1]; exact h), hm n⟩)
    exact ht.false
  refine ⟨_, inferInstanceAs (IsProbabilityMeasure (enumeratedPrior z)), hp, htop, ?_⟩
  ext t
  rw [unstableRadii, mem_ofPred_eq, htop,
    enumerated_mass _ ((edge_measurable _).inter measurableSet_Icc)]
  constructor
  · rintro ⟨_, ht, n, hn, _⟩
    change |z n| = t at hn
    rw [abs_of_nonneg (hb n).1] at hn
    rw [← hn]
    exact (hu n).resolve_left (hn.trans_ne ht.ne)
  intro ht
  obtain ⟨n, hn⟩ := (show t ∈ range z from hz ▸ mem_insert_of_mem r ht)
  exact ⟨(hs ht).1, (hs ht).2, n, (abs_of_nonneg (hb n).1).trans hn, hm n⟩

end Rati.SLT.DiscountProbe.ProbePlan
