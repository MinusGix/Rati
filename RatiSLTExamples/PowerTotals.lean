/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.NonnegativeRates
import RatiSLTExamples.PowerPanels

/-! # The order budget as a sum of powers

The cumulative exponent includes the number of new people. Zero
exponent gives a harmonic sum. Negative exponent leaves a finite
ceiling on information.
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

def powerTotal (γ : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ) ^ (γ - 1)

theorem powerTotal_nonneg (γ : ℝ) (n : ℕ) : 0 ≤ powerTotal γ n :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem powerTotal_strength (γ : ℝ) (n : ℕ) :
    powerTotal γ n = strength (cumulative (decay ((1 - γ) / 2)) n) := by
  rw [strength_cumulative]
  simp only [powerTotal, decay_sq, show -(2 * ((1 - γ) / 2)) = γ - 1 by ring]

theorem PowerPanels.budget_rate (h : PowerPanels S α β) (hm : ∀ i, width k ≤ S.m i) :
    S.orderBudget k =Θ[atTop] powerTotal (1 + β - 2 * α * k) := by
  obtain ⟨M, hM, hb⟩ := h.budget_comparison hm
  obtain ⟨L, hL, hl⟩ := h.energy_comparison k
  apply theta_bounds (a := M * L) (b := L) (.of_forall (S.orderBudget_nonneg _))
    (.of_forall (powerTotal_nonneg _))
  refine .of_forall fun n => ?_
  rw [powerTotal, show 1 + β - 2 * α * k - 1 = β - 2 * α * k by ring, mul_assoc]
  constructor
  · apply (hb n).2.trans
    apply mul_le_mul_of_nonneg_left _ hM.le
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hl i).2
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb n).1 hL.le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (hl i).1

theorem powerTotal_summable (h : γ < 0) :
    (fun n => 1 + powerTotal γ n) =Θ[atTop] (fun _ => (1 : ℝ)) := by
  let f (i : ℕ) := ((i + 1 : ℕ) : ℝ) ^ (γ - 1)
  have hs : Summable f := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith : γ - 1 < -1))
  apply theta_bounds (a := 1 + ∑' i, f i) (b := 1)
    (.of_forall fun n => add_nonneg zero_le_one (powerTotal_nonneg _ _))
    (.of_forall fun _ => zero_le_one)
  refine .of_forall fun n => ?_
  rw [mul_one, one_mul]
  exact ⟨add_le_add_right (hs.sum_le_tsum (Finset.range n)
    (fun _ _ => by unfold f; positivity)) 1, le_add_of_nonneg_right (powerTotal_nonneg _ _)⟩

theorem powerTotal_critical :
    (fun n => 1 + powerTotal 0 n) =Θ[atTop] (fun n => Real.log n) := by
  apply theta_bounds (a := 4) (b := 2)
    (.of_forall fun n => add_nonneg zero_le_one (powerTotal_nonneg _ _))
    ((eventually_ge_atTop 1).mono fun n hn => Real.log_nonneg (by exact_mod_cast hn))
  filter_upwards [critical_strength_bounds] with n hn
  have hp := powerTotal_nonneg 0 n
  rw [powerTotal_strength, sub_zero] at hp ⊢
  constructor <;> linarith only [hp, hn.1, hn.2]

end Rati.SLT.DiscountProbe.FreshPanel
