/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ThresholdPrice

/-! # A single competing prior for large cutoffs

Giving the latent branch weight proportional to the reference size
divided by log² time keeps the adjusted size divergent and ensures
a large sampling mean for every positive reward power.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom
variable {b k : ℝ} {U : ℕ → Ω → ℝ}
variable {n : ℕ}
variable {K : ℝ} {A : ℕ → ℝ}

def adverseOdds (D : Design) (R : ℕ → ℝ) (n : ℕ) :=
  atomSize D R n / Real.log (time (D n)) ^ 2

theorem adverse_nonneg (hv : Tendsto (atomSize D R) atTop atTop) :
    ∀ᶠ n in atTop, 0 ≤ adverseOdds D R n := by
  filter_upwards [hv.eventually (eventually_ge_atTop 0)] with n hn
  exact div_nonneg hn (sq_nonneg _)

theorem adverse_growth (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hv : Tendsto (atomSize D R) atTop atTop) :
    Tendsto (atomSize D (adjustedAtom D R (adverseOdds D R))) atTop atTop := by
  let U := atomSize D (adjustedAtom D R (adverseOdds D R))
  have hl : Tendsto (fun n => Real.log (time (D n))) atTop atTop :=
    Real.tendsto_log_atTop.comp (time_top (n := id) ht)
  have hh := hv.inv_tendsto_atTop.add ((hl.inv_tendsto_atTop.div_const 2).add
    ((hl.inv_tendsto_atTop.pow 2).const_mul (Real.exp (1 / 2))))
  norm_num at hh
  have he : Tendsto (fun n => (U n)⁻¹) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have heq (n : ℕ) : (U n)⁻¹ = adjustment D (adverseOdds D R) n / atomSize D R n := by
      rw [show U n = atomSize D R n / adjustment D (adverseOdds D R) n from
        (mul_div_assoc _ _ _).symm, inv_div]
    constructor
    · refine hh.congr' ?_
      filter_upwards [hv.eventually (eventually_gt_atTop 0), hl.eventually (eventually_gt_atTop 0)]
        with n hn hi
      rw [heq, adjustment, allowance, adverseOdds]
      field_simp
    filter_upwards [hv.eventually (eventually_gt_atTop 0), adverse_nonneg hv] with n hn hi
    rw [heq]
    exact div_pos (adjustment_pos hi D) hn
  simpa only [Function.comp_def, inv_inv] using tendsto_inv_nhdsGT_zero.comp he

theorem adverse_valid (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hv : DominantAtom D R) : DominantAtom D (adjustedAtom D R (adverseOdds D R)) := by
  have hg := adverse_growth ht hv.grows
  refine ⟨hg, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv.localizes ?_ ?_⟩
  · filter_upwards [hg.eventually (eventually_ge_atTop 1)] with n hn
    exact div_nonneg (Real.log_nonneg hn) (time_pos _).le
  filter_upwards [hg.eventually (eventually_gt_atTop 1), adverse_nonneg hv.grows] with n hn hi
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans hn) (adjusted_size hi hn)) (time_pos _).le

theorem width_root (hn : 1 ≤ Real.log (atomSize D R n)) :
    1 ≤ cutoffWidth D R n * root (D n) := by
  have hl := zero_lt_one.trans_le hn
  have ht := time_pos (D n)
  rw [cutoffWidth, rewardRadius, atomPrecision, div_div_eq_mul_div, root,
    ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ ht.ne', Real.one_le_sqrt]
  linarith

private theorem risk_floor {w y r z L : ℝ}
    (hp : 0 < p) (hw : 0 < w) (hr : 0 < r) (hz : 0 < z) (hl : 0 < L)
    (hh : 1 ≤ w * z)
    (hm : 1 / 2 ≤ r * y / (w * (w ^ p / (p + 1) + z * r / L ^ 2 / p))) :
    1 / (2 * p) ≤ y * L ^ 2 := by
  have h₁ : 1 / 2 * (w * (z * r / L ^ 2 / p)) ≤ r * y := by
    refine le_trans ?_ ((le_div_iff₀ (by positivity)).mp hm)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hw.le) (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  refine hh.trans ?_
  field_simp at h₁
  linarith only [h₁]

theorem adverse_risk (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hv : DominantAtom D R) (hp : 0 < p) :
    ∀ᶠ n in atTop, 1 / (2 * p) ≤
      (∫ ω, fullReport D Y R (adverseOdds D R) p n ω ∂P) * Real.log (time (D n)) ^ 2 := by
  have h := adverse_valid ht hv
  have hs := adverse_nonneg hv.grows
  have hh := full_equivalent hx hd ht h hs hp
  filter_upwards [hh.eventually (le_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)), hv.positive,
    cutoff_valid ht h hs, (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_ge_atTop 1),
    (time_top (n := id) ht).eventually (eventually_gt_atTop 1)] with n hm hr hw hn ht'
  exact risk_floor hp hw.1.1 hr (root_pos _) (Real.log_pos ht') (width_root hn) hm

end Rati.SLT.DiscountProbe.Local
