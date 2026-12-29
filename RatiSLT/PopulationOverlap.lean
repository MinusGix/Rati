/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PairSeparation

/-! # What a fixed number of people can reveal about their population

Every observation procedure on one draw preserves a common part
of the two population laws. Unless the laws are mutually singular,
consistent discrimination needs more and more independent people.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

variable {W A : Type*} [MeasurableSpace W] [Fintype A]

/-- Passing one latent draw through any finite experiment can
only increase the common mass. -/
theorem population_overlap (P : LawFamily W A) (μ ν : ProbabilityMeasure W) :
    ((μ : Measure W) ⊓ (ν : Measure W)).real univ ≤
      1 - tvDist (P.population μ) (P.population ν) := by
  let ρ := (μ : Measure W) ⊓ (ν : Measure W)
  have hl : ρ ≤ (μ : Measure W) := inf_le_left
  have hr : ρ ≤ (ν : Measure W) := inf_le_right
  have hi (a : A) : Integrable (fun x => P.law x a) ρ := (P.integrable _ a).mono_measure hl
  have he : ∑ a, ∫ x, P.law x a ∂ρ = ρ.real univ := by
    rw [← integral_finsetSum _ (fun a _ => hi a)]
    simp only [ProbDist.sum_eq_one, integral_const, smul_eq_mul, mul_one]
  rw [← sum_min_eq_one_sub_tvDist, ← he]
  refine Finset.sum_le_sum fun a _ => le_min ?_ ?_
  · exact integral_mono_measure hl (.of_forall fun x => (P.law x).nonneg a) (P.integrable _ a)
  exact integral_mono_measure hr (.of_forall fun x => (P.law x).nonneg a) (P.integrable _ a)

theorem common_mass_pos {μ ν : ProbabilityMeasure W}
    (h : ¬ (μ : Measure W) ⟂ₘ (ν : Measure W)) :
    0 < ((μ : Measure W) ⊓ (ν : Measure W)).real univ := by
  rw [Measure.mutuallySingular_iff_disjoint, disjoint_iff] at h
  let ρ := (μ : Measure W) ⊓ (ν : Measure W)
  have : NeZero ρ := ⟨h⟩
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le (μ := (μ : Measure W)) inf_le_left
  exact measureReal_univ_pos

end Rati.SLT.LawFamily

namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open LawFamily
open scoped ENNReal Topology

variable {μ ν : Population} {S : Schedule}

theorem Separated.people (hs : Separated S μ ν)
    (h : ¬ (μ : Measure Signal) ⟂ₘ (ν : Measure Signal)) : Tendsto S.N atTop atTop := by
  let r := ((μ : Measure Signal) ⊓ (ν : Measure Signal)).real univ
  have hr : 0 < r := common_mass_pos h
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [hs.eventually (gt_mem_nhds (pow_pos hr n))] with i hi
  let P := records (S.m i) (S.d i)
  have he := P.population_overlap μ ν
  have hh : r ≤ 1 := he.trans (sub_le_self _ (tvDist_nonneg _ _))
  by_contra! hlt
  exact hi.not_ge ((pow_le_pow_of_le_one hr.le hh hlt.le).trans
    ((pow_le_pow_left₀ hr.le he _).trans (Panel.iid_overlap _ _ _)))

end Rati.SLT.DiscountProbe.FreshPanel
