/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalRates

/-!
# Local volume conditions for binary posterior rates

An arbitrary power of the level is enough in the sublevel bound.
Only the multiplicative scale matters after integration.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning MeasureTheory Filter Set
open scoped ENNReal

def shellSum (k : ℕ) :=
  ∑' j : ℕ, (↑(j + 1) : ℝ) ^ k * Real.exp (-(1 / 2) * (↑(j + 1) : ℝ))

theorem shell_summable (k : ℕ) :
    Summable (fun j : ℕ => (↑(j + 1) : ℝ) ^ k * Real.exp (-(1 / 2) * (↑(j + 1) : ℝ))) :=
  (summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul k (by norm_num : (0 : ℝ) < 1/2))

theorem shell_pos (k : ℕ) : 0 < shellSum k :=
  (shell_summable k).tsum_pos (fun _ => by positivity) 0 (by positivity)

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
  {H : W → ℝ} {r : ℝ} {k : ℕ}

theorem testMass_bound (hh : Measurable H) (h₀ : 0 ≤ H) (hr : 0 ≤ r)
    (h : ∀ s : ℝ, 1 ≤ s → μ.real {w | H w ≤ s} ≤ s ^ k * r) :
    testMass μ H ≤ Real.exp (1/2) * shellSum k * r := by
  let R (j : ℕ) := (↑(j+1) : ℝ)
  let S (j : ℕ) := {w | H w ≤ R j}
  let A (j : ℕ) := Real.exp (1/2) * Real.exp (-(1/2) * R j)
  let F (j : ℕ) := (S j).indicator (fun _ => ENNReal.ofReal (A j))
  have hS (j : ℕ) : MeasurableSet (S j) := measurableSet_le hh measurable_const
  have hi : Integrable (fun w => Real.exp (-H w / 2)) μ := by
    simp only [neg_div]
    exact mass_integrable (by fun_prop) (fun _ => div_nonneg (h₀ _) (by norm_num))
  have hF (w : W) : ENNReal.ofReal (Real.exp (-H w / 2)) ≤ ∑' j, F j w := by
    let j := ⌊H w⌋₊
    have hj : (j : ℝ) ≤ H w := Nat.floor_le (h₀ _)
    have hw : w ∈ S j := by
      change H w ≤ R j
      simpa only [R,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (H w)).le
    refine le_trans ?_ (le_tsum (fun j => F j w) j)
    rw [show F j w = _ from Set.indicator_of_mem hw (fun _ => ENNReal.ofReal (A j))]
    apply ENNReal.ofReal_le_ofReal
    unfold A R
    rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
    linarith only [hj]
  have hp := shell_pos k
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ Real.exp (1/2) * shellSum k * r), testMass,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  refine le_trans (lintegral_mono hF) ?_
  rw [lintegral_tsum (f := F)
    (fun j => (measurable_const.indicator (hS j)).aemeasurable),
    shellSum, ← tsum_mul_left, ← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
      (fun _ => by positivity) (((shell_summable k).mul_left (Real.exp (1/2))).mul_right r)]
  refine tsum_le_tsum (fun j => ?_)
  rw [show (∫⁻ w, F j w ∂μ) = _ from lintegral_indicator_const (hS j) (ENNReal.ofReal (A j)),
    ← ofReal_measureReal (μ := μ) (s := S j),
    ← ENNReal.ofReal_mul (by unfold A; positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (h (R j) (by unfold R; norm_cast; omega))
    (by unfold A; positivity : 0 ≤ A j)).trans_eq ?_
  unfold A R
  ring

variable {J : Type*} {u : ℕ → ℝ} {v : W → ℕ → ℝ}
  {d : ∀ n, J → Fin n → ℝ} {t ρ : ℕ → ℝ} {H' : ℕ → W → ℝ} {S : ℕ → Set W}
  {a b C : ℝ}

theorem LocalRates.of_volumes
    (hd : ∀ᶠ n in atTop, Detection μ u v (d n) (t n) (H' n))
    (hr : ∀ᶠ n in atTop, 0 < ρ n) (ha : 0 < a) (hb : 0 < b)
    (hm : ∀ᶠ n in atTop, a * ρ n ≤ μ.real (S n))
    (hc : ∀ᶠ n in atTop, ∀ᵐ w ∂μ.restrict (S n), distanceSq u v n w ≤ C)
    (hu : ∀ᶠ n in atTop, ∀ s : ℝ, 1 ≤ s → μ.real {w | H' n w ≤ s} ≤ s ^ k * (b * ρ n)) :
    LocalRates μ u v d t H' S ρ := by
  refine ⟨hd,hr,⟨a * Real.exp (-C),by positivity,?_⟩,
    ⟨Real.exp (1/2) * shellSum k * b, mul_pos (mul_pos (Real.exp_pos _) (shell_pos k)) hb,?_⟩⟩
  · filter_upwards [hd,hm,hc] with n h h₁ h₂
    have he : (∫ _ in S n, Real.exp (-C) ∂μ) ≤ locality (μ.restrict (S n)) u v n :=
      integral_mono_ae (integrable_const _) (taper_integrable u h.path n)
        (h₂.mono fun w hw => Real.exp_le_exp.mpr (neg_le_neg hw))
    rw [setIntegral_const, smul_eq_mul] at he
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans he
  filter_upwards [hd,hr,hu] with n h h₁ h₂
  rw [mul_assoc _ b]
  exact testMass_bound h.measurable h.nonneg (mul_pos hb h₁).le h₂

end Rati.SLT.BinaryEvidence
