/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalProfile
import RatiSLTExamples.FisherRuns
import Rati.Learning.CountCurve

/-! # Subcritical decay gives full standardized score profiles

For every exponent below one half, the ratio of accumulated
strength to sample size raised to the growth exponent converges
to the reciprocal exponent. This includes constant probes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning MeasureTheory Set Filter Real
open scoped Topology
open Tube

variable {α : ℝ} {n : ℕ}

theorem cumulative_ge_power (ha : 0 ≤ α) (ha' : α < 1 / 2) (n : ℕ) :
    ((n + 1 : ℝ) ^ (1 - 2 * α) - 1) / (1 - 2 * α) ≤
      strength (cumulative (decay α) n) := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(2 * α))) (Icc 1 (1 + n)) :=
    fun _ hx _ _ hxy => rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hxy
      (by linarith only [ha])
  have hb := hanti.integral_le_sum
  rw [integral_rpow (Or.inl (by linarith only [ha'])), one_rpow,
    show -(2 * α) + 1 = 1 - 2 * α by ring] at hb
  simpa only [strength_cumulative, decay_sq, Nat.cast_succ, add_comm (1 : ℝ)] using hb

theorem cumulative_power_ratio (ha : α ∈ Ico (0 : ℝ) (1 / 2)) :
    Tendsto (fun n => strength (cumulative (decay α) n) / (n + 1 : ℝ) ^ (1 - 2 * α))
      atTop (𝓝 (1 / (1 - 2 * α))) := by
  let b := 1 - 2 * α
  have hb : 0 < b := by unfold b; linarith only [ha.2]
  have hl := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (power_top hb)).div_const b
  have he := hl.const_sub (1 / b)
  rw [zero_div, sub_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right (cumulative_ge_power ha.1 ha.2 n)
      (by positivity))
    unfold b at *
    exact le_of_eq (by field_simp)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  apply (div_le_iff₀ (by positivity : 0 < (n + 1 : ℝ) ^ (1 - 2 * α))).mpr
  refine (cumulative_le_power ha.1 ha.2 hn).trans ?_
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (rpow_le_rpow (by positivity) (le_add_of_nonneg_right zero_le_one) hb.le) hb.le

def finalMagnitude (α : ℝ) := if α = 0 then (1 : ℝ) else 0

theorem decay_magnitude (ha : 0 ≤ α) :
    Tendsto (fun i => |decay α (i + 1)|) atTop (𝓝 (finalMagnitude α)) := by
  rcases ha.eq_or_lt with h | h
  · subst α
    simp [decay, finalMagnitude]
  have ht := (tendsto_rpow_neg_atTop h).comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa only [decay, Nat.cast_succ, Function.comp_def, finalMagnitude, ite_eq_right h.ne',
    abs_zero] using ht.abs

namespace ProbePlan
variable {Ω : Type*} {X : ℕ → Ω → Bool} {u : ℝ} {ω : Ω}

theorem power_clock (ha : α ∈ Ico (0 : ℝ) (1 / 2))
    (h : (powerPlan α).SignalPath u X ω) :
    PowerClock (fun i => (powerPlan α).timePath X i ω) (1 - 2 * α) (1 / (1 - 2 * α)) := by
  have hb : 0 < 1 - 2 * α := by linarith only [ha.2]
  refine ⟨h.clock, hb, by positivity, ?_⟩
  have he := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (power_top hb)).add
    (cumulative_power_ratio ha)
  rw [zero_add] at he
  simpa only [power_time, add_div] using he

theorem fisher_power_clock (ha : α ∈ Ico (0 : ℝ) (1 / 2))
    (h : (powerPlan α).NormalSignal u X ω) :
    PowerClock (fun i => ((powerPlan α).fisherPlan u).timePath X i ω)
      (1 - 2 * α) (efficiency u (finalMagnitude α) * (1 / (1 - 2 * α))) :=
  h.fisher_power h.valid (power_clock ha h.toSignalPath) (decay_magnitude ha.1)

theorem power_profile (ha : α ∈ Ico (0 : ℝ) (1 / 2))
    (h : (powerPlan α).SupportedSignal u X ω) :
    PrefixSupport ((powerPlan α).fisherScore u X ω) :=
  h.profile (fisher_power_clock ha h.toNormalSignal)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem power_score_curves (ha : α ∈ Ico (0 : ℝ) (1 / 2)) (hu : |u| ≤ 1)
    (hx : Follows P (powerPlan α) u X) :
    ∀ᵐ ω ∂P, ∀ F, (∃ φ, StrictMono φ ∧
      CurveLimit (belowCount ((powerPlan α).fisherScore u X ω)) φ F) ↔ ShareCurve F := by
  filter_upwards [power_support (Ico_subset_Icc_self ha) hu hx] with ω h F
  exact (power_profile ha h).curve_iff

end ProbePlan
end Rati.SLT.DiscountProbe
