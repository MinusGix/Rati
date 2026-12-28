/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TightReport
import RatiSLT.LocalPosterior

/-! # Sampling law of the local score and its posterior reports -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {D : Design} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : (n : ℕ) → Fin n → Ω → Bool}

def statistic (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) (ω : Ω) :=
  tilt (D n) (fun i => Y n i ω)

theorem tight (hx : ∀ n, IsProbeSample P (D n) 0 (Y n)) :
    TightAlong P atTop (statistic D Y) := by
  intro ε hε
  refine ⟨Icc (-Real.sqrt ε⁻¹) (Real.sqrt ε⁻¹), isCompact_Icc, Eventually.of_forall fun n => ?_⟩
  have hb := (hx n).score_bound hε
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le] at hb
  refine (measureReal_mono ?_).trans hb
  intro ω hω hn
  apply hω
  apply abs_le.mp
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, statistic, tilt, div_pow, root_sq, div_le_iff₀ (time_pos _)]
  exact hn

variable {α : Type*} {L : Filter α} {n : α → ℕ} {w : α → ℝ} {z : ℝ}

theorem time_top (ht : Tendsto (fun i => strength (D (n i))) L atTop) :
    Tendsto (fun i => time (D (n i))) L atTop :=
  tendsto_atTop_add_const_left _ 2 ht

theorem clt (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    TendstoInDistribution (statistic D Y) atTop id (fun _ => P) (gaussianReal 0 1) := by
  have h : Tendsto (fun n => time (D n)) atTop atTop := time_top (n := id) ht
  have hr := (Real.tendsto_sqrt_atTop.comp h).inv_tendsto_atTop
  have he : statistic D Y = fun n ω =>
      (root (D n))⁻¹ * score (D n) 0 (fun i => Y n i ω) := by
    ext n ω
    rw [statistic, tilt, div_eq_inv_mul]
  rw [he]
  refine scaled_score_clt hx (R := fun n => (root (D n))⁻¹)
    (fun n => (inv_pos.mpr (root_pos _)).le) ?_ hr ?_
  · intro n i
    rw [abs_mul, abs_of_pos (inv_pos.mpr (root_pos _))]
    exact mul_le_of_le_one_right (inv_pos.mpr (root_pos _)).le (hd n i)
  · have hh := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop h).const_sub 1
    rw [sub_zero] at hh
    refine hh.congr fun n => ?_
    rw [information_zero, inv_pow, root_sq]
    have hp := time_pos (D n)
    field_simp
    unfold time
    ring

end Rati.SLT.DiscountProbe.Local
