/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ActionLimit

/-! # Conditional prediction along moving populations

On either side of the limiting cutoff the action becomes
deterministic in probability. Above it, even an unbounded
normalized location is allowed.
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

theorem ActionLimit.predict_high (h : ActionLimit S P C z)
    (hv : Tendsto (fun n => location (C n) (Vn n)) atTop (𝓝 a)) (ha : a < z) :
    Tendsto (fun n => predictLow S (P n) n (C n) (Vn n)) atTop (𝓝 0) := by
  have ht : 0 < (z - a) / 2 := by linarith
  have he := h.error.div_const (4 * ((z - a) / 2))
  rw [zero_div] at he
  refine squeeze_zero' (.of_forall fun _ => miss_nonneg _ _) ?_ he
  filter_upwards [h.valid, (h.location_limit.sub hv).eventually
    (le_mem_nhds (show (z - a) / 2 < z - a by linarith))] with n hn he'
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by norm_num))
    (miss_nonneg _ _)).trans (left_action_error h.info hn.1 hn.2.1 hn.2.2 _)

theorem ActionLimit.predict_low (h : ActionLimit S P C z) (ha : z < a)
    (hv : ∀ᶠ n in atTop, a ≤ location (C n) (Vn n)) :
    Tendsto (fun n => predictHigh S (P n) n (C n) (Vn n)) atTop (𝓝 0) := by
  have ht : 0 < (a - z) / 2 := by linarith
  have he := h.error.div_const (4 * ((a - z) / 2))
  rw [zero_div] at he
  refine squeeze_zero' (.of_forall fun _ => accept_nonneg _ _) ?_ he
  filter_upwards [h.valid, hv,
    h.location_limit.eventually (ge_mem_nhds (show z < (a + z) / 2 by linarith))]
      with n hn hv' he'
  have hh : (a - z) / 2 ≤ location (C n) (Vn n) - effectiveLocation S (P n) n (C n) :=
    by linarith
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num))
    (accept_nonneg _ _)).trans (right_action_error h.info hn.1 hn.2.1 hn.2.2 _)

theorem ActionLimit.risk_below (h : ActionLimit S P C z)
    (hv : Tendsto (fun n => location (C n) (Vn n)) atTop (𝓝 a)) (ha : a < z) :
    Tendsto (fun n => conditionalRisk S (P n) n (C n) (Vn n)) atTop (𝓝 (excessCost a)) := by
  have ho := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
  have he := (((hv.sub ho).max (tendsto_const_nhds (x := (0 : ℝ)))).add
    ((ho.sub hv).mul (h.predict_high hv ha))).const_mul 4
  rw [mul_zero, add_zero] at he
  exact he.congr' (h.valid.mono fun n hn =>
    (conditionalRisk_high S (P n) n (zero_le_two.trans hn.2.2) (Vn n)).symm)

theorem ActionLimit.risk_above (h : ActionLimit S P C z) (ha : z < a)
    (hv : ∀ᶠ n in atTop, a ≤ location (C n) (Vn n)) :
    Tendsto (fun n => conditionalRisk S (P n) n (C n) (Vn n)) atTop (𝓝 0) := by
  have ht := h.error.add (((h.location_limit.sub_const 1).const_mul 4).mul (h.predict_low ha hv))
  rw [mul_zero, add_zero] at ht
  exact squeeze_zero' (h.valid.mono fun n hn =>
    conditionalRisk_nonneg S (P n) n (zero_le_two.trans hn.2.2) (Vn n))
    (h.valid.mono fun n hn => conditionalRisk_upper h.info hn.1 hn.2.1 hn.2.2 (Vn n)) ht

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
