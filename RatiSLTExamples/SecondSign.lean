/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionRatio

/-! # When a second sign is worth an unbounded factor in regret

The improvement requires both access to the second moment and
prices far enough apart compared to the uncertainty of the mean.
Additional signs per person up to a fixed bound preserve the rate.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
open Asymptotics Rati.Math
variable {β : ℝ}
variable {T : Schedule}

theorem positive_prediction_risk (S : Schedule) (n : ℕ) (hc : c ∈ Icc (1 / 2 : ℝ) 2) :
    0 < risk S n c := by
  have hh := S.moment_modulus_pos n (by decide : 0 < 1)
  linarith only [hh, mean_le_risk S n hc]

/-- Compare a single action per person to any bounded number
of actions at least two. Both schedules have the same exponents.
The price path need not have a limit. -/
theorem second_sign_iff (h : PowerPanels S α β) (h' : PowerPanels T α β)
    (hm : ∀ i, S.m i = 1) (hm' : ∀ i, 2 ≤ T.m i)
    (hc : ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2) :
    Tendsto (fun n => risk T n (C n) / risk S n (C n)) atTop (𝓝 0) ↔
      4 * α ≤ 1 + β ∧
      Tendsto (fun n => |C n - 1| / precisionRate (1 + β - 2 * α) n) atTop atTop := by
  have hr := (power_prediction h' hm' hc).div (power_one h hm hc)
  rw [hr.tendsto_zero_iff]
  have he := ratio_vanishes (δ := fun n => |C n - 1|) (fun _ => abs_nonneg _)
    ((precisionRate_small (1 + β - 2 * α)).mono fun _ hi => hi.1)
    (precisionRate_small (1 + β - 4 * α))
  rw [precisionRate_vanishes, sub_nonneg, and_comm] at he
  exact he

theorem extra_signs_rate (h : PowerPanels S α β) (h' : PowerPanels T α β)
    (hm : ∀ i, 2 ≤ S.m i) (hm' : ∀ i, 2 ≤ T.m i)
    (hc : ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2) :
    (fun n => risk S n (C n)) =Θ[atTop] fun n => risk T n (C n) :=
  (power_prediction h hm hc).trans (power_prediction h' hm' hc).symm

theorem fixed_second_sign_iff (h : PowerPanels S α β) (h' : PowerPanels T α β)
    (hm : ∀ i, S.m i = 1) (hm' : ∀ i, 2 ≤ T.m i) (hc : c ∈ Icc (1 / 2 : ℝ) 2)
    (hne : c ≠ 1) :
    Tendsto (fun n => risk T n c / risk S n c) atTop (𝓝 0) ↔ 4 * α ≤ 1 + β := by
  rw [second_sign_iff (C := fun _ => c) h h' hm hm' (.of_forall fun _ => hc)]
  refine and_iff_left_of_imp fun ha => ?_
  have hg : 0 ≤ 1 + β - 2 * α := by linarith only [ha, h.decay_pos]
  have ht : Tendsto (precisionRate (1 + β - 2 * α)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(precisionRate_vanishes _).mpr hg,
      (precisionRate_small _).mono fun _ hi => hi.1⟩
  simpa only [Function.comp_def, div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop (abs_pos.mpr (sub_ne_zero.mpr hne))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
