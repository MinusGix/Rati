/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Measure
import Rati.Learning.ConditionalLawLimit
import RatiSLT.ExperimentMixture

/-! # Which finite experiments identify a mixing law?

The conditional probability vectors must be linearly independent.
A single finite dependence gives two populations with disjoint
finite supports and exactly the same observable frequencies.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

variable {W A I : Type*} [MeasurableSpace W] [Fintype A] [Fintype I]

/-- Split a nonzero dependence into its positive and negative parts
and normalize. The two parts have equal mass because all rows sum to one. -/
theorem disjoint_mixtures (K : I → ProbDist A ℝ)
    (hd : ¬ LinearIndependent ℝ (fun i => (K i).prob)) :
    ∃ p q : ProbDist I ℝ, p ≠ q ∧ (∀ i, p i = 0 ∨ q i = 0) ∧ p.bind K = q.bind K := by
  obtain ⟨c, he, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  have hz (a : A) : ∑ j, c j * K j a = 0 := by
    simpa [Finset.sum_apply] using congrFun he a
  have hs : ∑ j, c j = 0 := by
    have hh : ∑ a, ∑ j, c j * K j a = 0 := Finset.sum_eq_zero fun a _ => hz a
    rw [Finset.sum_comm] at hh
    simpa only [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one] using hh
  let u := fun j => max (c j) 0
  let v := fun j => max (-c j) 0
  have hu (j) : 0 ≤ u j := le_max_right _ _
  have hv (j) : 0 ≤ v j := le_max_right _ _
  have diff (j) : u j - v j = c j := by
    unfold u v
    rcases le_total 0 (c j) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, zero_sub, neg_neg]
  have mass : ∑ j, u j = ∑ j, v j := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [diff] using hs
  have hp : 0 < ∑ j, u j := by
    rcases hi.lt_or_gt with h | h
    · rw [mass]
      exact Finset.sum_pos' (fun j _ => hv j)
        ⟨i, Finset.mem_univ _, (neg_pos.mpr h).trans_le (le_max_left _ _)⟩
    exact Finset.sum_pos' (fun j _ => hu j) ⟨i, Finset.mem_univ _, h.trans_le (le_max_left _ _)⟩
  refine ⟨ProbDist.ofNonnegWeights u hu hp, ProbDist.ofNonnegWeights v hv (mass ▸ hp),
    ?_, ?_, ?_⟩
  · intro heq
    have h := congrArg (fun p : ProbDist I ℝ => p i) heq
    simp only [ProbDist.ofNonnegWeights_apply, ← mass, div_left_inj₀ hp.ne'] at h
    exact hi ((diff i).symm.trans (sub_eq_zero.mpr h))
  · intro j
    rcases le_total (c j) 0 with h | h
    · exact Or.inl (by simp [u, max_eq_right h])
    exact Or.inr (by simp [v, max_eq_right (neg_nonpos.mpr h)])
  ext a
  simp only [ProbDist.bind_apply, ProbDist.ofNonnegWeights_apply, ← mass, div_mul_eq_mul_div,
    ← Finset.sum_div, div_left_inj₀ hp.ne']
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simpa only [← sub_mul, diff] using hz a

variable (P : LawFamily W A)

/-- The law of one observation from a randomly drawn member of a population. -/
def population (μ : ProbabilityMeasure W) := P.average (μ : Measure W)

variable [MeasurableSingletonClass W]

private def atomic (s : Finset W) (p : ProbDist s ℝ) : ProbabilityMeasure W :=
  ProbabilityMeasure.map (⟨p.toPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure s) Subtype.val

private theorem atomic_law (s : Finset W) (p : ProbDist s ℝ) :
    P.population (atomic s p) = p.bind (P.law ∘ Subtype.val) := by
  ext a
  change (∫ w, P.law w a ∂p.toPMF.toMeasure.map Subtype.val) = _
  rw [integral_map measurable_subtype_coe.aemeasurable (P.measurable a).aestronglyMeasurable]
  exact ProbDist.integral_toPMF p (fun w => P.law w.val a)

private theorem atomic_singular {s : Finset W} {p q : ProbDist s ℝ}
    (h : ∀ i, p i = 0 ∨ q i = 0) : (atomic s p : Measure W) ⟂ₘ (atomic s q : Measure W) := by
  have hz (r : ProbDist s ℝ) : r.toPMF.toMeasure {i | r i = 0} = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet]
    refine Set.disjoint_left.mpr fun i hi he => ?_
    exact hi (by simp [show r i = 0 from he])
  exact (MeasurableEmbedding.subtype_coe s.finite_toSet.measurableSet).mutuallySingular_map
    (Measure.MutuallySingular.mk (hz p) (hz q) fun i _ => h i)

/-- Rank deficiency can always be witnessed by mutually singular
population laws, including for an infinite parameter space. -/
theorem singular_populations (hd : ¬ LinearIndependent ℝ (fun w => (P.law w).prob)) :
    ∃ μ ν : ProbabilityMeasure W, (μ : Measure W) ⟂ₘ (ν : Measure W) ∧
      P.population μ = P.population ν := by
  rw [linearIndependent_iff_finset_linearIndependent] at hd
  obtain ⟨s, hs⟩ := not_forall.mp hd
  obtain ⟨p, q, _, hd', he⟩ := disjoint_mixtures (I := s) (P.law ∘ Subtype.val) hs
  exact ⟨atomic s p, atomic s q, atomic_singular hd',
    (P.atomic_law s p).trans (he.trans (P.atomic_law s q).symm)⟩

theorem population_injective_iff :
    Function.Injective P.population ↔ LinearIndependent ℝ (fun w => (P.law w).prob) := by
  constructor
  · intro hi
    by_contra hd
    obtain ⟨μ, ν, hs, he⟩ := P.singular_populations hd
    rw [hi he, Measure.MutuallySingular.self_iff] at hs
    exact NeZero.ne (ν : Measure W) hs
  intro h μ ν he
  let _ := h.finite
  let _ := Fintype.ofFinite W
  have hz : ∑ w, ((μ : Measure W).real {w} - (ν : Measure W).real {w}) • (P.law w).prob = 0 := by
    funext a
    have heq := congrArg (fun p : ProbDist A ℝ => p a) he
    simp only [population, average_apply, integral_fintype (P.integrable _ a)] at heq
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib,
      heq, sub_self, Pi.zero_apply]
  exact ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton fun w =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h _ hz w)))

theorem population_noninjective [Infinite W] : ¬ Function.Injective P.population := by
  intro hi
  have := (P.population_injective_iff.mp hi).finite
  exact _root_.not_finite W

end Rati.SLT.LawFamily
