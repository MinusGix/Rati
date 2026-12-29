/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CriticalDivergence
import RatiSLTExamples.CriticalMaximum
import RatiSLTExamples.ConditionalPrediction

/-! # The information in a population near the moving switch

Both location and price may vary with the horizon. For
a finite scaled location and positive limiting relative price,
the exponent cost depends only on their ratio.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {C : ℕ → ℝ} {Vn : ℕ → unitInterval} {b u : ℝ}

theorem relative_one_add (hi : BoundedInfo S) (hs : Pooled S 1)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    Tendsto (fun n => (1 + C n) / criticalSwitch S n) atTop (𝓝 b) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    ((critical_window hi hs).grows hs)).add he
  simpa only [zero_add, add_div] using h

theorem location_zero (ht : Tendsto C atTop atTop)
    (hv : Tendsto (fun n => location (C n) (Vn n)) atTop (𝓝 u)) :
    Tendsto (fun n => (Vn n).val) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => 1 + C n) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) ht
  refine (hv.div_atTop hd).congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_cancel_left₀ _ hn.ne'

theorem moving_divergence (hi : BoundedInfo S) (hs : Pooled S 1) (hb : 0 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b))
    (hv : Tendsto (fun n => location (C n) (Vn n)) atTop (𝓝 u)) :
    Tendsto (fun n => Switch.divergence (contaminationLaw S n) (Vn n) / log (S.exposure n))
      atTop (𝓝 ((u / b) ^ 2 / 2)) := by
  have ht := ((critical_window hi hs).of_ratio hs hb he).grows hs
  have h₀ := location_zero ht hv
  have hr : Tendsto (fun n => (Vn n).val * criticalSwitch S n) atTop (𝓝 (u / b)) := by
    refine (hv.div (relative_one_add hi hs he) hb.ne').congr' ?_
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    rw [Pi.div_apply, location, div_div_eq_mul_div]
    field_simp
  obtain ⟨A, ha, hh⟩ := contamination_cubic hi
  refine critical_divergence_limit (A := A) h₀ hr ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1),
    h₀.eventually (ge_mem_nhds (half_pos one_pos))] with n hn hx
  exact critical_divergence_error hn (S.fisher_lower n) ha (Vn n).property.1 (hh n _ hx)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
