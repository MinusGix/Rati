/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointMistakes

/-! # When a single prior learns at growing prices

A uniform test of the endpoint suffices even when its errors have
unbounded costs. The threshold can stay fixed as the sample grows.
Only after taking this limit do we send the false alarm bound to zero.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [TopologicalSpace W]
namespace PricedChoice
open Real (exp exp_pos)

variable (D : PricedChoice W) {c K : ℝ} {C : ℕ → ℝ}
    {Y : Type*} [Fintype Y]
variable [MeasurableSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] (ρ : Measure W) [IsProbabilityMeasure ρ]

theorem risk_of_tilt {P : LawFamily W Y} {f : Y → ℝ} (hc : 0 ≤ c)
    (hx : (P.law D.endpoint).expect (fun y => exp (f y)) ≤ 1)
    (hf : ∀ w, (P.law w).expect (fun y => exp (-f y)) ≤
      exp ((1 - c * D.costly w / K) / 4)) (t : ℝ) :
    P.optimalRisk ρ (D.regret c) + ρ.real {D.endpoint} * D.safe D.endpoint ≤
      (∫ w, D.regret c w false ∂ρ) + exp (t + 1 / 4) * (∫ w, D.missed K c w ∂ρ) +
        D.safe D.endpoint * exp (-t) := by
  let d := test f t
  let z := ({D.endpoint} : Set W).indicator D.safe
  let e := D.safe D.endpoint * exp (-t)
  have hn : 0 ≤ e := mul_nonneg D.safe_pos.le (exp_pos _).le
  have hz : Integrable z ρ :=
    (D.safe_continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).indicator
      (measurableSet_singleton _)
  have hr := P.actionLoss_integrable (π := ρ) (D.bounded c) d
  have ha := (continuous_actionRegret (D.reward_continuous c) false).integrable_of_hasCompactSupport
    (μ := ρ) (.of_compactSpace _)
  have hm := (D.missed_continuous K c).integrable_of_hasCompactSupport
    (μ := ρ) (.of_compactSpace _)
  have hl := integral_mono (hr.add hz)
    ((ha.add (hm.const_mul (exp (t + 1 / 4)))).add (integrable_const e)) (fun w => by
      change (P.law w).expect (fun y => D.regret c w (d y)) + z w ≤
        D.regret c w false + exp (t + 1 / 4) * D.missed K c w + e
      by_cases hw : w = D.endpoint
      · subst w
        have he : z D.endpoint = D.safe D.endpoint := indicator_of_mem rfl _
        rw [he, D.endpoint_safe, add_comm _ (D.safe D.endpoint)]
        exact add_le_add ((le_add_of_nonneg_right
          (mul_nonneg (exp_pos _).le (D.missed_nonneg K hc _)))) (D.false_alarm hx t c)
      rw [show z w = 0 from indicator_of_notMem hw _, add_zero]
      exact (D.missed_cost hc hf t w).trans (le_add_of_nonneg_right hn))
  simp only [Pi.add_apply] at hl
  erw [integral_add hr hz, integral_add (ha.add (hm.const_mul (exp (t + 1 / 4))))
    (integrable_const e),
    integral_add ha (hm.const_mul _), integral_const_mul, integral_const, probReal_univ,
    one_smul] at hl
  unfold z at hl
  rw [integral_indicator (measurableSet_singleton _), integral_singleton, smul_eq_mul] at hl
  exact (add_le_add (P.optimalRisk_le (D.bounded c) d) le_rfl).trans hl

variable {A : ℕ → Type*} [∀ n, Fintype (A n)] {P : ∀ n, LawFamily W (A n)}

theorem learns_of_tilt (hc : Tendsto C atTop atTop) (hK : 0 < K)
    (h : ∀ᶠ n in atTop, ∃ f : A n → ℝ,
      ((P n).law D.endpoint).expect (fun y => exp (f y)) ≤ 1 ∧
      ∀ w, ((P n).law w).expect (fun y => exp (-f y)) ≤
        exp ((1 - C n * D.costly w / K) / 4)) :
    Tendsto (fun n => (P n).optimalRisk ρ (D.regret (C n))) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun n =>
    ha.trans_le ((P n).optimalRisk_nonneg (D.bounded _) _), fun b hb => ?_⟩
  have he := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (D.safe D.endpoint)
  rw [mul_zero] at he
  obtain ⟨t, ht⟩ := (he.eventually (gt_mem_nhds hb)).exists
  let a := ρ.real {D.endpoint} * D.safe D.endpoint
  let e := D.safe D.endpoint * exp (-t)
  have ht' : a + e < a + b := add_lt_add_right ht a
  have hh := ((D.safe_integral ρ hc).add
    ((D.missed_integral ρ hK hc).const_mul (exp (t + 1 / 4)))).add_const e
  rw [mul_zero, add_zero] at hh
  filter_upwards [h, hc.eventually (eventually_ge_atTop 0),
    hh.eventually (gt_mem_nhds ht')] with n hn hp hu
  obtain ⟨f, hx, hf⟩ := hn
  have hl := D.risk_of_tilt ρ hp hx hf t
  rw [add_comm] at hl
  exact lt_of_add_lt_add_left (hl.trans_lt hu)

end PricedChoice

end Rati.SLT.LawFamily
