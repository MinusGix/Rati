/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CostIdentification

/-! # What the signal at zero adds

Once positive magnitudes are identified, the signal at zero supplies
one more distinction. Its limit is zero exactly for an infinite
inverse moment, including every prior with an atom at zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b ε : ℝ}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (hm : μ ProductModel.unitInterval ≠ 0) (hn : ν ProductModel.unitInterval ≠ 0)
include hm hn

omit hn in
theorem zeroCost_eq_zero : zeroCost μ = 0 ↔ inverseMass μ = ∞ := by
  by_cases hi : inverseMass μ = ∞
  · simp [zeroCost, hi]
  rw [zeroCost, inverseMass_real hi]
  exact iff_of_false (div_pos (offZero_of_finite hm hi).abs_pos
    (reciprocal_integral_pos hm hi)).ne' hi

omit hm hn [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem zeroCost_integrals (hf : inverseMass μ ≠ ∞) :
    zeroCost μ = (∫ y, y ∂magnitudeTail μ 0) / (∫ y, y⁻¹ ∂magnitudeTail μ 0) := by
  rw [zeroCost, inverseMass_real hf, magnitudeTail_eq (no_atom_at_zero_of_finite hf),
    magnitudeLaw, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem zeroCost_eq_iff (h : SamePositiveLaw μ ν) :
    zeroCost μ = zeroCost ν ↔ (inverseMass μ = ∞ ↔ inverseMass ν = ∞) := by
  refine ⟨fun he => ?_, fun hi => ?_⟩
  · rw [← zeroCost_eq_zero hm, ← zeroCost_eq_zero hn, he]
  by_cases hf : inverseMass μ = ∞
  · rw [(zeroCost_eq_zero hm).mpr hf, (zeroCost_eq_zero hn).mpr (hi.mp hf)]
  obtain ⟨k, hk, hh⟩ := h
  rw [zeroCost_integrals hf, zeroCost_integrals (mt hi.mpr hf), hh, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal hk.le, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ hk.ne']

theorem all_limits_iff :
    (∀ u, |u| ≤ 1 → limitingCosts μ u = limitingCosts ν u) ↔
      positiveLaw μ = positiveLaw ν ∧ (inverseMass μ = ∞ ↔ inverseMass ν = ∞) := by
  constructor
  · intro hh
    have hp := (positive_limits_iff hm hn).mp fun u _ hu => hh u hu
    refine ⟨hp, (zeroCost_eq_iff hm hn (samePositiveLaw_iff.mpr hp)).mp ?_⟩
    simpa [limitingCosts] using hh 0 (by simp)
  rintro ⟨hp, hi⟩ u hu
  by_cases hz : u = 0
  · simp only [limitingCosts, ite_eq_left hz,
      (zeroCost_eq_iff hm hn (samePositiveLaw_iff.mpr hp)).mpr hi]
  exact (positive_limits_iff hm hn).mpr hp u (abs_pos.mpr hz) hu

/-- With the same conditional magnitudes, any two positive
atoms at zero have identical limiting cost sets at every signal. -/
theorem zero_atoms (h : positiveLaw μ = positiveLaw ν) (hz : μ {0} ≠ 0) (hw : ν {0} ≠ 0) :
    ∀ u, |u| ≤ 1 → limitingCosts μ u = limitingCosts ν u := by
  apply (all_limits_iff hm hn).mpr
  exact ⟨h, iff_of_true (of_not_not fun hf => hz (no_atom_at_zero_of_finite hf))
    (of_not_not fun hf => hw (no_atom_at_zero_of_finite hf))⟩

end Rati.SLT.DiscountProbe.ProbePlan
