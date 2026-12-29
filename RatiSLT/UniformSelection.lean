/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardRadius

/-! # Uniform selection over records with controlled scores

These finite records may have different sample sizes, different probe
plans, and different signals. They only need a common lower bound on
the magnitude of the signal. Along any growing path satisfying the
iterated-logarithm upper bound, all sufficiently long records qualify.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open MeasureTheory Filter Set ProductModel ProductModel.Edge ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {r a b c ε : ℝ}
open Rati.Learning

/-- A finite experiment passing two eventual score bounds. -/
structure ControlledRecord (r : ℝ) where
  n : ℕ
  d : Fin n → ℝ
  actions : Fin n → Bool
  u : ℝ
  bounded : ∀ i, |d i| ≤ 1
  valid : |u| ≤ 1
  reaches : r ≤ |u|
  linear : |score d u actions| ≤ strength d
  upper : score d u actions ^ 2 ≤
    3 * (2 + strength d) * Real.log (Real.log (2 + strength d))

namespace ControlledRecord

def clock (z : ControlledRecord r) := 2 + strength z.d

def density (z : ControlledRecord r) := slice (likelihood z.d z.actions)

def mass (z : ControlledRecord r) (μ : Measure ℝ) (s : Set ℝ) :=
  (∫ x in s, z.density x ∂μ.restrict ProductModel.unitInterval) /
    (∫ x in ProductModel.unitInterval, z.density x ∂μ)

variable {Z : ℕ → ControlledRecord r}

theorem radial (ht : Tendsto (fun n => (Z n).clock) atTop atTop) :
    RadialSelection (fun n => likelihood (Z n).d (Z n).actions) r := by
  let S n := score (Z n).d (Z n).u (Z n).actions
  have h : LILUpper (fun n => S n / 2) (fun n => (Z n).clock) := by
    intro c hc
    filter_upwards with n
    have he : S n ^ 2 ≤ 3 * (Z n).clock * Real.log (Real.log (Z n).clock) := (Z n).upper
    have hp : 0 ≤ (Z n).clock * Real.log (Real.log (Z n).clock) := by
      linarith only [he, sq_nonneg (S n)]
    nlinarith only [he, hp, mul_nonneg (sub_nonneg.mpr hc.le) hp]
  have hB : Tendsto (fun n => strength (Z n).d) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (2 + b))] with n hn
    exact le_of_add_le_add_left hn
  have hs := (h.sublinear_shift ht 2).const_mul 2
  simp only [clock, add_sub_cancel_left, ← mul_div_assoc, mul_div_cancel_left₀ _
    (two_ne_zero' ℝ), mul_zero] at hs
  exact family_selection (N := fun n => (Z n).n) (U := fun n => (Z n).u)
    (fun n => (Z n).bounded) (fun n => (Z n).valid) (fun n => (Z n).reaches) hB hs

variable [IsFiniteMeasure μ]

/-- No fixed experiment is needed in choosing the clock threshold. -/
theorem uniform_low (hμ : μ ProductModel.unitInterval ≠ 0)
    (ha : a < priorRadius μ) (he : 0 < ε) :
    ∃ T : ℝ, ∀ z : ControlledRecord (priorRadius μ), T ≤ z.clock →
      z.mass μ {x | |x| ≤ a} < ε := by
  by_contra! hh
  choose Z hz hbad using fun n : ℕ => hh n
  have ht := tendsto_atTop_mono hz tendsto_natCast_atTop_atTop
  have hm := ((radial (Z := Z) ht).selects hμ le_rfl).low_mass ha
  obtain ⟨n, hn⟩ := (hm.eventually (gt_mem_nhds he)).exists
  exact hn.not_ge (hbad n)

end ControlledRecord
end Rati.SLT.DiscountProbe
