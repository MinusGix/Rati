/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.AdverseLocation

/-! # A moving witness of the failure of uniform prediction

Every sequence of worst populations converges to the pure
population. In oracle units it approaches the effective
switch while being predicted high with probability tending
to one. The true oracle eventually predicts low.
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

theorem adverse_limits (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 1 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b))
    (hr : Tendsto (fun n => conditionalRisk S p n (C n) (Vn n)) atTop (𝓝 (4 * (b - 1)))) :
    Tendsto (fun n => (Vn n).val) atTop (𝓝 0) ∧
    Tendsto (fun n => location (C n) (Vn n)) atTop (𝓝 b) ∧
    Tendsto (fun n => predictHigh S p n (C n) (Vn n)) atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, switchPoint (C n) < (Vn n).val := by
  have hb' := zero_lt_one.trans hb
  have h := critical_action_limit hi hs hp hp' hb' he
  rw [max_eq_left hb.le] at h
  have ht := ((critical_window hi hs).of_ratio hs hb' he).grows hs
  have hz := h.worst_location hb hr
  refine ⟨?_, hz, h.worst_high hb hr, ?_⟩
  · have hd : Tendsto (fun n => 1 + C n) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) ht
    refine (hz.div_atTop hd).congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_div_cancel_left₀ _ hn.ne'
  filter_upwards [ht.eventually (eventually_ge_atTop 0), hz.eventually (lt_mem_nhds hb)]
    with n hn h'
  rw [switchPoint, inv_lt_iff_one_lt_mul₀ (by positivity), mul_comm]
  exact h'

theorem adverse_exists (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 1 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    ∃ Vn : ℕ → unitInterval,
      (∀ᶠ n in atTop, conditionalRisk S p n (C n) (Vn n) = posteriorMaximum S p n (C n)) ∧
      Tendsto (fun n => conditionalRisk S p n (C n) (Vn n)) atTop (𝓝 (4 * (b - 1))) := by
  have hb' := zero_lt_one.trans hb
  have hc := (((critical_window hi hs).of_ratio hs hb' he).grows hs).eventually
    (eventually_ge_atTop 2)
  let v := fun n => Classical.epsilon (fun x =>
    conditionalRisk S p n (C n) x = posteriorMaximum S p n (C n))
  have hv : ∀ᶠ n in atTop, conditionalRisk S p n (C n) (v n) = posteriorMaximum S p n (C n) :=
    hc.mono fun n h => Classical.epsilon_spec
      (conditionalRisk_max S p n (zero_le_two.trans h)).1
  have hl := maximum_critical_limit hi hs hp hp' hc he
  rw [max_eq_left (sub_nonneg.mpr hb.le)] at hl
  exact ⟨v, hv, hl.congr' (hv.mono fun _ h => h.symm)⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
