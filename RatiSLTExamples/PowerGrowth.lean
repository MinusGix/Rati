/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerTotals

/-! # Polynomial growth of the information sum

Below exponent one the terms decrease. Above it they increase,
so the direction of the integral comparison changes.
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

theorem powerTotal_decreasing (hp : 0 < γ) (hu : γ ≤ 1) :
    (fun n => 1 + powerTotal γ n) =Θ[atTop] fun n => (n : ℝ) ^ γ := by
  let b := (1 - γ) / 2
  have hb : 0 ≤ b := by unfold b; linarith
  have ht := subcritical_strength_bounds (D := cumulative (decay b)) hb
    (by unfold b; linarith) (batch_le_cumulative hb) (fun _ => le_rfl)
  rw [show 1 - 2 * b = γ by unfold b; ring] at ht
  apply theta_bounds (a := 2 + γ⁻¹) (b := 2)
    (.of_forall fun n => add_nonneg zero_le_one (powerTotal_nonneg _ _))
    (.of_forall fun _ => by positivity)
  filter_upwards [ht] with n hn
  have hh := powerTotal_nonneg γ n
  rw [powerTotal_strength] at hh ⊢
  unfold b at hn
  constructor <;> linarith only [hh, hn.1, hn.2]

theorem powerTotal_increasing (h : 1 ≤ γ) :
    (fun n => 1 + powerTotal γ n) =Θ[atTop] fun n => (n : ℝ) ^ γ := by
  have hp : 0 < γ := zero_lt_one.trans_le h
  apply theta_bounds (a := 2) (b := γ)
    (.of_forall fun n => add_nonneg zero_le_one (powerTotal_nonneg _ _))
    (.of_forall fun _ => by positivity)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₁ : powerTotal γ n ≤ (n : ℝ) ^ γ := by
    have hu (i : ℕ) (hi : i ∈ Finset.range n) :
        ((i + 1 : ℕ) : ℝ) ^ (γ - 1) ≤ (n : ℝ) ^ (γ - 1) :=
      Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)) (sub_nonneg.mpr h)
    apply (Finset.sum_le_sum hu).trans_eq
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm,
      ← Real.rpow_add_one (by positivity : (n : ℝ) ≠ 0), sub_add_cancel]
  have h₂ : (n : ℝ) ^ γ / γ ≤ powerTotal γ n := by
    have ha : MonotoneOn (fun x : ℝ => x ^ (γ - 1)) (Icc 0 (0 + n)) :=
      fun _ hx _ _ hxy => Real.rpow_le_rpow hx.1 hxy (sub_nonneg.mpr h)
    have ht := ha.integral_le_sum
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp.ne',
      sub_zero, zero_add] at ht
    simpa only [zero_add, powerTotal] using ht
  rw [div_le_iff₀ hp] at h₂
  constructor
  · linarith only [h₁, Real.one_le_rpow hn' hp.le]
  linarith only [h₂, hp]

theorem powerTotal_growing (hp : 0 < γ) :
    (fun n => 1 + powerTotal γ n) =Θ[atTop] fun n => (n : ℝ) ^ γ :=
  (le_total γ 1).elim (powerTotal_decreasing hp) powerTotal_increasing

end Rati.SLT.DiscountProbe.FreshPanel
