/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreMargin

/-! # A vanishing mixture of two prior-independent rules

Retain by the robust cutoff most of the time. With a probability
that tends to zero, taper retention linearly in the same squared
score. Both rules use the original null odds alone.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom
variable {b k : ℝ} {U : ℕ → Ω → ℝ}
variable {n : ℕ}

def guardRate (D : Design) (n : ℕ) := clipUnit (1 / Real.log (time (D n)))

def guardedCut (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  mixRule (referenceCut D Y R (robustShare p) n)
    (softCut (scorePosition D Y (atomSize D R) n)) (guardRate D n)

theorem guardRate_eq (hn : 1 ≤ Real.log (time (D n))) :
    guardRate D n = 1 / Real.log (time (D n)) :=
  clipUnit_eq ⟨div_nonneg zero_le_one (zero_le_one.trans hn),
    (div_le_one (zero_lt_one.trans_le hn)).mpr hn⟩

theorem guardRate_zero (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (guardRate D) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => Real.log (time (D n))) atTop atTop :=
    Real.tendsto_log_atTop.comp (time_top (n := id) ht)
  exact ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hl).congr'
    ((hl.eventually (eventually_ge_atTop 1)).mono fun _ hn => (guardRate_eq hn).symm)

omit [IsProbabilityMeasure P] in
theorem guardedCut_valid (hx : IsProbeSample P (D n) 0 (Y n)) (R : ℕ → ℝ) (p : ℝ) :
    Retention (guardedCut D Y R p n) := by
  have hm : Measurable (scorePosition D Y (atomSize D R) n) :=
    (measurable_of_finite (fun a => tilt (D n) a ^ 2 /
      (2 * Real.log (atomSize D R n)))).comp hx.joint_law.measurable
  exact (Retention.below hm _).mixRule (Retention.softCut hm) (clipUnit_mem _)

theorem guardedCut_bounds (hx : IsProbeSample P (D n) 0 (Y n))
    (hr : 0 ≤ R n) (hi : 1 < atomSize D R n) (hs : 0 ≤ S n) (hp : 0 < p) :
    let Δ := decisionGap P D Y R S p n
    (1 - guardRate D n) * Δ (referenceCut D Y R (robustShare p) n) ≤ Δ (guardedCut D Y R p n) ∧
      guardRate D n * Δ (softCut (scorePosition D Y (atomSize D R) n)) ≤
        Δ (guardedCut D Y R p n) := by
  intro Δ
  have ho := reward_order hx hr hs hi hp
  have hu := Retention.below ho.measurable (robustShare p ^ 2)
  have hv := Retention.softCut ho.measurable
  have hm : guardRate D n ∈ Icc (0 : ℝ) 1 := clipUnit_mem _
  have h₁ : 0 ≤ Δ (referenceCut D Y R (robustShare p) n) := sub_nonneg.mpr (ho.cutoff _)
  have h₂ : 0 ≤ Δ (softCut (scorePosition D Y (atomSize D R) n)) := sub_nonneg.mpr ho.soft_nonneg
  have hh : Δ (guardedCut D Y R p n) =
      (1 - guardRate D n) * Δ (referenceCut D Y R (robustShare p) n) +
      guardRate D n * Δ (softCut (scorePosition D Y (atomSize D R) n)) := by
    unfold Δ decisionGap guardedCut referenceCut
    rw [ho.first.mixRule hu hv, ho.second.mixRule hu hv]
    ring
  rw [hh]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hm.1 h₂),
    le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hm.2) h₁)⟩

end Rati.SLT.DiscountProbe.Local
