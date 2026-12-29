/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerPrediction

/-! # Limits of the power-law rates

At the critical exponent information still grows logarithmically.
With finite information the rate is defined to be one.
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
variable {γ : ℝ}
open Real

theorem precisionRate_growing (hg : 0 < γ) (n : ℕ) :
    precisionRate γ n = (n : ℝ) ^ (-(γ / 2)) := by
  rw [precisionRate, informationGrowth, ite_eq_left hg, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n), Real.rpow_neg (by positivity)]
  congr 2
  ring

theorem precisionRate_critical (n : ℕ) :
    precisionRate 0 n = (√(Real.log n))⁻¹ := by simp [precisionRate, informationGrowth]

theorem precisionRate_finite (hg : γ < 0) (n : ℕ) : precisionRate γ n = 1 := by
  simp [precisionRate, informationGrowth, hg.not_gt, hg.ne]

theorem precisionRate_small (γ : ℝ) :
    ∀ᶠ n in atTop, precisionRate γ n ∈ Ioc (0 : ℝ) 1 := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 1)] with n hn hl
  have hu : 1 ≤ informationGrowth γ n := by
    unfold informationGrowth
    split
    · rename_i hp
      exact Real.one_le_rpow (by exact_mod_cast hn) hp.le
    split
    · exact hl
    exact le_rfl
  have hs := Real.one_le_sqrt.mpr hu
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hs), inv_le_one_of_one_le₀ hs⟩

theorem precisionRate_vanishes (γ : ℝ) :
    Tendsto (precisionRate γ) atTop (𝓝 0) ↔ 0 ≤ γ := by
  constructor
  · intro h
    by_contra! hn
    have he : precisionRate γ = fun _ => 1 := funext (precisionRate_finite hn)
    rw [he] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  intro h
  suffices Tendsto (informationGrowth γ) atTop atTop from
    (Real.tendsto_sqrt_atTop.comp this).inv_tendsto_atTop
  rcases h.eq_or_lt with rfl | hg
  · unfold informationGrowth
    simpa [Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold informationGrowth
  simp only [ite_eq_left hg]
  exact (tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
