/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ConditionalBounds
import RatiSLTExamples.CriticalMaximum

/-! # The limits that determine conditional performance

The location of the effective switch and the scaled error
together control the risk along any sequence of populations.
Separate the two limits from their fixed-prior verification.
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

theorem conditionalRisk_upper (hi : BoundedInfo S) (hp : p.val < 1)
    (hn : 0 < S.exposure n) (hc : 2 ≤ c) (v : unitInterval) :
    conditionalRisk S p n c v ≤ scaledError S p n c +
      4 * (effectiveLocation S p n c - 1) * predictHigh S p n c v := by
  have h := zero_le_two.trans hc
  have he := sub_nonneg.mpr (effectiveLocation_one S p n h)
  rcases le_total (location c v) 1 with hv|hv
  · rw [conditionalRisk_high S p n h, max_eq_right (sub_nonpos.mpr hv), zero_add]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (accept_nonneg _ _))
    have hl := left_action_error hi hp hn hc v
    have hm : 0 ≤ predictLow S p n c v := miss_nonneg _ _
    linarith only [hl, mul_nonneg he hm]
  rw [conditionalRisk_low S p n h, max_eq_right (sub_nonpos.mpr hv), zero_add]
  linarith only [right_action_error hi hp hn hc v]

structure ActionLimit (S : Schedule) (P : ℕ → unitInterval) (C : ℕ → ℝ) (z : ℝ) : Prop where
  info : BoundedInfo S
  valid : ∀ᶠ n in atTop, (P n).val < 1 ∧ 0 < S.exposure n ∧ 2 ≤ C n
  location_limit : Tendsto (fun n => effectiveLocation S (P n) n (C n)) atTop (𝓝 z)
  error : Tendsto (fun n => scaledError S (P n) n (C n)) atTop (𝓝 0)

theorem effectiveLocation_eq (S : Schedule) (p : unitInterval) (n : ℕ) (hc : 0 ≤ c) :
    effectiveLocation S p n c = max (radiusRatio S p n c) 1 := by
  have h : (1 + c) * switchPoint c = 1 := mul_inv_cancel₀ (by positivity)
  rw [effectiveLocation, effectiveSwitch, mul_max_of_nonneg _ _ (by positivity), h, radiusRatio]

theorem critical_action_limit (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    ActionLimit S (fun _ => p) C (max b 1) := by
  have hc := (((critical_window hi hs).of_ratio hs hb he).grows hs).eventually
    (eventually_ge_atTop 2)
  have hc' := hc.mono fun _ h => zero_le_two.trans h
  have ht := bounded_ratio_cost hi hs hc' (by positivity : 0 < b + 1)
    (he.eventually (ge_mem_nhds (by linarith)))
  have hn := hs.exposure.eventually (eventually_gt_atTop 0)
  have hu := (hn.and hc').mono fun _ h => switchLog_root hp' le_rfl h.1 h.2
  refine ⟨hi, (hn.and hc).mono fun _ h => ⟨hp', h⟩, ?_, scaledError_zero hi hs _
    (.of_forall fun _ => hp') hc (radius_exact hi hs _ hc' hu) ht⟩
  have h := (fixed_radius_ratio hi hs hp hp' hc' ht).add he
  rw [zero_add] at h
  refine (h.max tendsto_const_nhds).congr' ?_
  filter_upwards [hc'] with n hc₀
  rw [sub_add_cancel, effectiveLocation_eq _ _ _ hc₀]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
