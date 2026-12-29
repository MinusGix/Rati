/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FixedPopulation

/-! # What a near-worst population must look like

When the limiting cutoff is displaced, every sequence
attaining the limiting worst loss is asymptotically on the
high-prediction side and converges to the effective cutoff
in units of the oracle switch.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}
variable {K d q : ℝ}
variable {v : unitInterval} {Vn : ℕ → unitInterval} {z : ℝ}

theorem ActionLimit.worst_high (h : ActionLimit S P C z) (hz : 1 < z)
    (hr : Tendsto (fun n => conditionalRisk S (P n) n (C n) (Vn n)) atTop (𝓝 (4 * (z - 1)))) :
    Tendsto (fun n => predictHigh S (P n) n (C n) (Vn n)) atTop (𝓝 1) := by
  have hp := sub_pos.mpr hz
  have hu := (h.location_limit.sub_const 1).const_mul 4
  have he := (hr.sub h.error).div hu (by positivity)
  rw [sub_zero, div_self (by positivity : 4 * (z - 1) ≠ 0)] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_
    (.of_forall fun _ => accept_le_one _ _)
  filter_upwards [h.valid, hu.eventually (lt_mem_nhds (by positivity : 0 < 4 * (z - 1)))]
    with n hn h'
  rw [Pi.div_apply, div_le_iff₀ h', mul_comm]
  linarith only [conditionalRisk_upper h.info hn.1 hn.2.1 hn.2.2 (Vn n)]

theorem ActionLimit.worst_location (h : ActionLimit S P C z) (hz : 1 < z)
    (hr : Tendsto (fun n => conditionalRisk S (P n) n (C n) (Vn n)) atTop (𝓝 (4 * (z - 1)))) :
    Tendsto (fun n => location (C n) (Vn n)) atTop (𝓝 z) := by
  have ha := h.worst_high hz hr
  have hp : 0 < 4 * (z - 1) := by linarith
  have hc := (hr.div (ha.const_mul 4) (by norm_num)).add_const 1
  rw [show 4 * (z - 1) / (4 * 1) + 1 = z by ring] at hc
  refine hc.congr' ?_
  filter_upwards [h.valid, ha.eventually (lt_mem_nhds zero_lt_one),
    (hr.sub h.error).eventually (lt_mem_nhds (by rwa [sub_zero] : 0 < 4 * (z - 1) - 0))]
    with n hn ha' h'
  have hv : 1 < location (C n) (Vn n) := by
    by_contra! hh
    have hr' := conditionalRisk_high S (P n) n (zero_le_two.trans hn.2.2) (Vn n)
    rw [max_eq_right (sub_nonpos.mpr hh)] at hr'
    have hm : 0 ≤ predictLow S (P n) n (C n) (Vn n) := miss_nonneg _ _
    have ht := sub_nonneg.mpr (effectiveLocation_one S (P n) n (zero_le_two.trans hn.2.2))
    linarith only [hr', h', left_action_error h.info hn.1 hn.2.1 hn.2.2 (Vn n),
      mul_nonneg ht hm]
  rw [Pi.div_apply, conditionalRisk_low S (P n) n (zero_le_two.trans hn.2.2),
    max_eq_right (sub_nonpos.mpr hv.le), zero_add]
  field_simp
  ring

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
