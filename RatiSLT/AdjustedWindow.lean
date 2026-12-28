/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingDirect

/-! # Two changes of scale inside the moving window

Multiplying the null odds by log U preserves the cutoff to leading
order. The larger score threshold √J log U has exponential tails
smaller than the inverse atom size times every fixed power of 1/t.
-/

noncomputable section
namespace Rati.SLT.Spike.Window
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {T R U J : ℕ → ℝ} {l m a b : ℝ}
variable (h : Window l m T R U J)
include h

theorem middle :
    ∀ᶠ n in atTop, T n = √(J n) * (√(J n) * Real.log (U n)) := by
  filter_upwards [h.basic, h.clock] with n hn ht
  rw [← mul_assoc, Real.mul_self_sqrt (zero_lt_one.trans hn.2.1).le, ht]

theorem middle_top : Tendsto (fun n => √(J n) * Real.log (U n)) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp h.narrows).atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp h.grows)

theorem middle_large (k : ℝ) :
    ∀ᶠ n in atTop, U n * (T n) ^ k ≤ Real.exp (√(J n) * Real.log (U n)) := by
  have hj := Real.tendsto_sqrt_atTop.comp h.narrows
  have hb := Real.tendsto_log_atTop.comp h.grows
  have h₁ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hj
  have h₂ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hb
  have h₃ := ((h₁.div_atTop hb).const_mul 2).add (h₂.div_atTop hj)
  have h₄ := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hj).add (h₃.mul_const k)
  simp only [zero_add, zero_mul, mul_zero] at h₄
  filter_upwards [h.basic, h.clock, h₄.eventually (gt_mem_nhds zero_lt_one)] with n hn ht ha
  have hU := zero_lt_one.trans hn.1
  have hT := zero_lt_one.trans hn.2.2.1
  have hJ := zero_lt_one.trans hn.2.1
  have hB := Real.log_pos hn.1
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
    Real.log_mul hU.ne' (Real.rpow_pos_of_pos hT k).ne', Real.log_rpow hT]
  apply (div_le_one (mul_pos (Real.sqrt_pos.mpr hJ) hB)).mp
  refine le_trans ?_ ha.le
  rw [ht, Real.log_mul hJ.ne' hB.ne']
  simp only [Function.comp_apply, id_eq, Real.log_sqrt hJ.le]
  exact le_of_eq (by field_simp)

end Rati.SLT.Spike.Window

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory

def relaxedOdds (D : Design) (R : ℕ → ℝ) (n : ℕ) := R n * Real.log (atomSize D R n)

theorem relaxed_size (D : Design) (R : ℕ → ℝ) (n : ℕ) :
    atomSize D (relaxedOdds D R) n = atomSize D R n * Real.log (atomSize D R n) :=
  (mul_assoc _ _ _).symm

namespace DominantAtom

variable (h : DominantAtom D R)
include h

theorem relaxed_log :
    Tendsto (fun n => Real.log (atomSize D (relaxedOdds D R) n) / Real.log (atomSize D R n))
      atTop (𝓝 1) := by
  have hh := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (Real.tendsto_log_atTop.comp h.grows)).const_add 1
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with n hn
  rw [relaxed_size, Real.log_mul (zero_lt_one.trans hn).ne' (Real.log_pos hn).ne',
    add_div, div_self (Real.log_pos hn).ne']
  rfl

theorem relaxed : DominantAtom D (relaxedOdds D R) := by
  refine ⟨(h.grows.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp h.grows)).congr
    (fun n => (relaxed_size D R n).symm), ?_⟩
  have hh := h.relaxed_log.mul h.localizes
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with n hn
  rw [← mul_div_assoc, div_mul_cancel₀ _ (Real.log_pos hn).ne']

end DominantAtom
end Rati.SLT.DiscountProbe.Local
