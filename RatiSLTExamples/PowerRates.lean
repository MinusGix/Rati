/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerGrowth
import RatiSLTExamples.PowerCoverage

/-! # Explicit rates for every moment under power-law attenuation

Even the boundary and finite-information regimes are included.
An order is accessible from one action for odd k and two for even k.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}
variable {α β : ℝ}
open Asymptotics Rati.Math
variable {γ : ℝ}

/-- Here γ is the exponent of accumulated information, before
accounting for a possible logarithm or a finite ceiling. -/
def informationGrowth (γ : ℝ) (n : ℕ) :=
  if 0 < γ then (n : ℝ) ^ γ else if γ = 0 then Real.log n else 1

def precisionRate (γ : ℝ) (n : ℕ) := (√(informationGrowth γ n))⁻¹

theorem informationGrowth_nonneg (γ : ℝ) (n : ℕ) : 0 ≤ informationGrowth γ n := by
  unfold informationGrowth
  split
  · positivity
  split
  · cases n with
    | zero => simp
    | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
  exact zero_le_one

theorem precisionRate_nonneg (γ : ℝ) (n : ℕ) : 0 ≤ precisionRate γ n :=
  inv_nonneg.mpr (sqrt_nonneg _)

theorem powerTotal_rate (γ : ℝ) :
    (fun n => 1 + powerTotal γ n) =Θ[atTop] informationGrowth γ := by
  unfold informationGrowth
  rcases lt_trichotomy γ 0 with h | rfl | h
  · simpa only [ite_eq_right h.not_gt, ite_eq_right h.ne] using
      powerTotal_summable h
  · simpa only [lt_self_iff_false, ite_false, ite_true] using
      powerTotal_critical
  simpa only [ite_eq_left h] using powerTotal_growing h

theorem PowerPanels.information_rate (h : PowerPanels S α β) (hm : ∀ i, width k ≤ S.m i) :
    (fun n => 1 + S.orderBudget k n) =Θ[atTop] informationGrowth (1 + β - 2 * α * k) := by
  apply IsTheta.trans _ (powerTotal_rate _)
  exact theta_add_nonneg (isTheta_refl (fun _ => (1 : ℝ)) atTop) (h.budget_rate hm)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => zero_le_one)
    (.of_forall (S.orderBudget_nonneg _)) (.of_forall (powerTotal_nonneg _))

theorem PowerPanels.scale_rate (h : PowerPanels S α β) (hm : ∀ i, width k ≤ S.m i) :
    S.orderScale k =Θ[atTop] precisionRate (1 + β - 2 * α * k) :=
  ((h.information_rate hm).sqrt
    (.of_forall fun n => add_nonneg zero_le_one (S.orderBudget_nonneg _ n))
    (.of_forall (informationGrowth_nonneg _))).inv

theorem PowerPanels.moment_rate (h : PowerPanels S α β) (hk : 0 < k)
    (hm : ∀ i, width k ≤ S.m i) :
    (fun n => S.modulus n (moment k)) =Θ[atTop] precisionRate (1 + β - 2 * α * k) :=
  ((h.precision hk hm).rate hk).trans (h.scale_rate hm)

theorem PowerPanels.mse_rate (h : PowerPanels S α β) (hk : 0 < k)
    (hm : ∀ i, width k ≤ S.m i) :
    (fun n => minimaxMSE (S.pooled n) (moment k)) =Θ[atTop]
      fun n => (informationGrowth (1 + β - 2 * α * k) n)⁻¹ := by
  apply (S.moment_mse_rate k).trans
  convert (h.moment_rate hk hm).pow 2 using 1
  ext n
  rw [precisionRate, inv_pow, sq_sqrt (informationGrowth_nonneg _ _)]

end Rati.SLT.DiscountProbe.FreshPanel
