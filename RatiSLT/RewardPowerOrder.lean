/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalRanking
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Exact order of two reward powers above the prior threshold

For 0 < p < q the q-to-p density ratio is strictly increasing
when the latent odds are at least p, even if both densities are
decreasing. The proof compares two divided powers.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {x y : ℝ}
open Atom

variable {p q r ρ : ℝ}

private theorem divided_power (hp : 0 < p) (hpq : p < q) (hx : 0 < x) :
    (x ^ p - 1) / p ≤ (x ^ q - 1) / q := by
  have hh := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x ^ p - 1 by linarith only [Real.rpow_pos_of_pos hx p])
    ((one_lt_div hp).mpr hpq).le
  rw [add_sub_cancel, ← Real.rpow_mul hx.le, mul_div_cancel₀ _ hp.ne',
    div_mul_eq_mul_div, add_div_eq_mul_add_div _ _ hp.ne',
    div_le_iff₀ hp] at hh
  rw [div_le_div_iff₀ hp (hp.trans hpq)]
  linarith only [hh]

private def gapPower (p x y : ℝ) := (y ^ p - x ^ p) / p

private theorem gap_scale (p : ℝ) (hx : 0 < x) (hy : 0 < y) :
    gapPower p x y / y ^ p = -(((x / y) ^ p - 1) / p) := by
  rw [gapPower, div_right_comm, sub_div, div_self (Real.rpow_pos_of_pos hy p).ne',
    Real.div_rpow hx.le hy.le]
  ring

private theorem reward_scale (ρ p : ℝ) (hy : 0 < |y|) :
    rewardDensity ρ p y / |y| ^ p = 1 + ρ * ((|y|⁻¹ ^ p - 1) / p) := by
  have hi := Real.rpow_pos_of_pos hy p
  rw [rewardDensity, add_div, div_self hi.ne', Real.inv_rpow hy.le, mul_div_assoc, sub_div,
    div_self hi.ne', one_div]
  ring

private theorem gap_order (hp : 0 < p) (hpq : p < q) (hρ : 0 ≤ ρ)
    (hx : |x| ∈ Ioc (0 : ℝ) 1) (hy : |y| ∈ Ioc (0 : ℝ) 1) (hxy : |x| < |y|) :
    gapPower q |x| |y| * rewardDensity ρ p y ≤ gapPower p |x| |y| * rewardDensity ρ q y := by
  have h₁ : gapPower q |x| |y| / |y| ^ q ≤ gapPower p |x| |y| / |y| ^ p := by
    rw [gap_scale q hx.1 hy.1, gap_scale p hx.1 hy.1]
    exact neg_le_neg (divided_power hp hpq (div_pos hx.1 hy.1))
  have h₂ : rewardDensity ρ p y / |y| ^ p ≤ rewardDensity ρ q y / |y| ^ q := by
    rw [reward_scale ρ p hy.1, reward_scale ρ q hy.1]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (divided_power hp hpq (inv_pos.mpr hy.1)) hρ)
  have h₃ : 0 < rewardDensity ρ p y :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hy.1 _)
      (mul_nonneg (div_nonneg hρ hp.le) (sub_nonneg.mpr (Real.rpow_le_one hy.1.le hy.2 hp.le)))
  have h₄ : 0 < gapPower p |x| |y| :=
    div_pos (sub_pos.mpr (Real.rpow_lt_rpow hx.1.le hxy hp)) hp
  have h₅ := Real.rpow_pos_of_pos hy.1 p
  have h₆ := Real.rpow_pos_of_pos hy.1 q
  have hh := mul_le_mul h₁ h₂ (div_pos h₃ h₅).le (div_pos h₄ h₅).le
  rwa [div_mul_div_comm, div_mul_div_comm, mul_comm (|y| ^ q),
    div_le_div_iff_of_pos_right (mul_pos h₅ h₆)] at hh

private theorem reward_increment (hp : 0 < p) (ρ x y : ℝ) :
    rewardDensity ρ p x = rewardDensity ρ p y + (ρ - p) * gapPower p |x| |y| := by
  unfold rewardDensity gapPower
  field_simp
  ring

theorem reward_pair_strict (hp : 0 < p) (hpq : p < q) (hρ : ρ = 0 ∨ p ≤ ρ)
    (hx : |x| ∈ Ioc (0 : ℝ) 1) (hy : |y| ∈ Ioc (0 : ℝ) 1) (hxy : |x| < |y|) :
    rewardDensity ρ q x * rewardDensity ρ p y <
      rewardDensity ρ p x * rewardDensity ρ q y := by
  rcases hρ with rfl | hρ
  · simpa only [signalDensity, rewardDensity, zero_div, zero_mul, add_zero, sub_zero, mul_one]
      using density_strict (ρ := 0) le_rfl hpq hx hy hxy
  have hq := hp.trans hpq
  have hρ' := hp.le.trans hρ
  have h₁ : 0 < rewardDensity ρ p y :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hy.1 _)
      (mul_nonneg (div_nonneg hρ' hp.le) (sub_nonneg.mpr (Real.rpow_le_one hy.1.le hy.2 hp.le)))
  have h₂ : 0 < gapPower q |x| |y| :=
    div_pos (sub_pos.mpr (Real.rpow_lt_rpow hx.1.le hxy hq)) hq
  have h₃ := mul_le_mul_of_nonneg_left (gap_order hp hpq hρ' hx hy hxy) (sub_nonneg.mpr hρ)
  rw [reward_increment hq ρ x y, reward_increment hp ρ x y]
  linarith only [h₃, mul_pos (sub_pos.mpr hpq) (mul_pos h₂ h₁)]

theorem reward_pair_iff (hr : 0 ≤ r) (hp : 0 < p) (hpq : p < q) (hρ : ρ = 0 ∨ p ≤ ρ) :
    fullMoment r ρ q (likelihood d a) * fullMoment r ρ p (likelihood d b) ≤
      fullMoment r ρ p (likelihood d a) * fullMoment r ρ q (likelihood d b) ↔
    |score d 0 a| ≤ |score d 0 b| := by
  have hq := hp.trans hpq
  have hρ' : 0 ≤ ρ := hρ.elim (fun he => he.ge) hp.le.trans
  simp only [fullMoment, reward_density (continuous_likelihood _ _) ρ hp,
    reward_density (continuous_likelihood _ _) ρ hq, div_mul_div_comm]
  rw [div_le_div_iff_of_pos_right
    (mul_pos (mixed_evidence_pos hr hρ' d a) (mixed_evidence_pos hr hρ' d b))]
  exact (reward_even ρ hp.le).order_iff (reward_even ρ hq.le)
    (fun _ _ => reward_pair_strict hp hpq hρ)

end Rati.SLT.DiscountProbe.Local
