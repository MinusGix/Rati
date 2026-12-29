/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.WindowRegret
import RatiSLT.TransitionWidth

/-! # Location and width of the price transition

The relative displacement is measured in units sqrt(B)/log B
from the threshold sqrt(J/log B). It can increase as slowly
as desired or change sign repeatedly.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}

def criticalSwitch (S : Schedule) (n : ℕ) :=
  centerPrice (S.exposure n) (S.contaminationFisher n)

def priceOffset (S : Schedule) (n : ℕ) (c : ℝ) :=
  (c - criticalSwitch S n) / widthPrice (S.exposure n)

theorem InWindow.displacement (h : InWindow S C) (hs : Pooled S 1) :
    (fun n => windowPenalty (priceMargin S n (C n))) =Θ[atTop]
      fun n => windowPenalty (priceOffset S n (C n)) := by
  have hc := (h.grows hs).eventually (eventually_gt_atTop 0)
  obtain ⟨a, ha, b, _, he⟩ := h
  refine IsTheta.symm (Spike.order_of_bounds (b := max 1 (b ^ 2))
    (by positivity : 0 < min 1 (a ^ 2)) (.of_forall fun _ => windowPenalty_pos _) ?_)
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1), hc, he] with n hn hc' hw
  rw [priceOffset, criticalSwitch, margin_displacement hn _ hc']
  exact windowPenalty_mul ha
    ⟨(le_div_iff₀ (windowScale_pos hn)).mpr hw.1,
      (div_le_iff₀ (windowScale_pos hn)).mpr hw.2⟩ _

theorem InWindow.regret_by_price (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) :
    bestRisk S (equalMeanPrior p uniformWeight 0) C =Θ[atTop] fun n =>
      windowRate (S.exposure n) * windowPenalty (priceOffset S n (C n)) :=
  (h.regret hi hs hp hp').trans ((isTheta_refl _ _).mul (h.displacement hs))

theorem InWindow.below (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (he : ∀ᶠ n in atTop, C n ≤ criticalSwitch S n) :
    bestRisk S (equalMeanPrior p uniformWeight 0) C =Θ[atTop]
      fun n => windowRate (S.exposure n) := by
  refine (h.regret_by_price hi hs hp hp').trans_eventuallyEq ?_
  filter_upwards [he, hs.exposure.eventually (eventually_gt_atTop 1)] with n hc hn
  have hh : priceOffset S n (C n) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (widthPrice_pos hn).le
  simp [windowPenalty, max_eq_right hh]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
