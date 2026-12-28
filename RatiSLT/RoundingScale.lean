/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RoundingSize

/-! # Rounding error on the saddle price scale

The complete record has n choices but its information time can be
much smaller. The rounding block grows logarithmically in time.
It is negligible even relative to the shrinking saddle price.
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
variable {T : (n : ℕ) → (Fin n → Bool) → ℝ}

def applyRule (Y : (n : ℕ) → Fin n → Ω → Bool)
    (T : (n : ℕ) → (Fin n → Bool) → ℝ) (n : ℕ) := onRecord (Y n) (T n)

def roundedRule (D : Design) (p : ℝ) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (T : (n : ℕ) → (Fin n → Bool) → ℝ) (n : ℕ) :=
  onRecord (Y n) (blockRound (freeChoices D p n) (D n) (T n))

omit [IsProbabilityMeasure P] in
theorem round_gap (hx : IsProbeSample P (D n) 0 (Y n)) (hd : ∀ i, |D n i| ≤ 1)
    (hu : ∀ x, T n x ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ R n) (hs : 0 ≤ S n) (hp : 0 < p) :
    |decisionGap P D Y R S p n (applyRule Y T n) -
      decisionGap P D Y R S p n (roundedRule D p Y T n)| ≤ actionCap ^ roundingSize D p n := by
  have h₁ := block_signal hx hd hu hr hs (freeChoices D p n) (le_refl 0)
  have h₂ := block_reward hx hd hu hr hs (freeChoices D p n) hp
  simp only [freeChoices_card] at h₁ h₂
  unfold decisionGap
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves _))

theorem rounding_scale (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hv : DominantAtom D R) (hp : 0 < p) :
    Tendsto (fun n => actionCap ^ roundingSize D p n / priceUnit D R p n) atTop (𝓝 0) := by
  let C := Real.sqrt (p / (p + 1))
  have hc : 0 < C := by unfold C; positivity
  have hg := (Real.tendsto_log_atTop.comp hv.grows).const_mul_atTop zero_lt_two
  have hl := (tendsto_rpow_atTop (by positivity : 0 < p / 4)).comp hg
  have hh := (tendsto_const_nhds (x := 1 / C)).div_atTop hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [priceUnit_pos ht hv hp] with n hn
    exact div_nonneg (pow_nonneg actionCap_mem.1.le _) hn.le
  filter_upwards [roundingSize_error hd ht p, priceUnit_pos ht hv hp,
    hv.grows.eventually (eventually_gt_atTop 1)] with n hn hi hv'
  refine (div_le_div_of_nonneg_right hn hi.le).trans_eq ?_
  have ht' := time_pos (D n)
  have ha := Real.log_pos hv'
  simp only [Function.comp_apply, priceUnit_eq hv' hp, C]
  rw [Real.div_rpow (by positivity) ht'.le]
  field_simp

omit [IsProbabilityMeasure P] in
theorem round_gap_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hv : DominantAtom D R) (hp : 0 < p) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hu : ∀ᶠ n in atTop, ∀ x, T n x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => decisionGap P D Y R S p n (applyRule Y T n) / priceUnit D R p n -
      decisionGap P D Y R S p n (roundedRule D p Y T n) / priceUnit D R p n)
        atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (rounding_scale hd ht hv hp)
  filter_upwards [priceUnit_pos ht hv hp, hv.positive, hs, hu] with n hn hr hs' hi
  rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right (round_gap (hx n) (hd n) hi hr.le hs' hp) hn.le

end Rati.SLT.DiscountProbe.Local
