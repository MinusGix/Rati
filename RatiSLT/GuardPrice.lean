/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GuardScale

/-! # A common scale for all latent odds

Polynomial growth of the original null size ensures that the price
unit is smaller than any fixed inverse power of log t. Clipping the
latent odds at 1/log t keeps the adjustment bounded on small-odds
rows, even when the original null size diverges very slowly.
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

def clippedOdds (D : Design) (S : ℕ → ℝ) (n : ℕ) :=
  min (S n) (1 / Real.log (time (D n)))

theorem polynomial_atom (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hg : Tendsto (atomSize D R) atTop atTop) {K : ℝ}
    (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n))) :
    DominantAtom D R := by
  have hh := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (time_top (n := id) ht)).const_mul K
  rw [mul_zero] at hh
  refine ⟨hg, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_⟩
  · filter_upwards [hg.eventually (eventually_ge_atTop 1)] with n hn
    exact div_nonneg (Real.log_nonneg hn) (time_pos _).le
  filter_upwards [hu] with n hn
  simp only [Function.comp_apply, id_eq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn (time_pos _).le

theorem polynomial_atoms (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hg : Tendsto (atomSize D (adjustedAtom D R S)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    {K : ℝ}
    (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n))) :
    DominantAtom D R ∧ DominantAtom D (adjustedAtom D R S) := by
  have hh : ∀ᶠ n in atTop, atomSize D (adjustedAtom D R S) n ≤ atomSize D R n :=
    (hs.and (hg.eventually (eventually_gt_atTop 1))).mono fun _ hn => adjusted_size hn.1 hn.2
  refine ⟨polynomial_atom ht (tendsto_atTop_mono' _ hh hg) hu,
    polynomial_atom ht hg (K := K) ?_⟩
  filter_upwards [hh, hu, hg.eventually (eventually_gt_atTop 0)] with n hn hi hv
  exact (Real.log_le_log hv hn).trans hi

theorem priceUnit_eq (hn : 1 < atomSize D R n) (hp : 0 < p) :
    priceUnit D R p n = Real.sqrt (p / (p + 1)) *
      (2 * Real.log (atomSize D R n) / time (D n)) ^ (p / 4) := by
  have hl := Real.log_pos hn
  have ht := time_pos (D n)
  unfold priceUnit cutoffWidth rewardRadius atomPrecision
  rw [div_div_eq_mul_div, rootOdds_eq (by positivity) hp, Real.sqrt_eq_rpow (2 * _ / _),
    ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (p / 2) = p / 4 by ring]

theorem priceUnit_log (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 < p)
    {K : ℝ} (hK : 0 < K)
    (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n))) (q : ℝ) :
    Tendsto (fun n => Real.log (time (D n)) ^ q * priceUnit D R p n) atTop (𝓝 0) := by
  have ha : 0 < p / 4 := by positivity
  have hh := ((isLittleO_log_rpow_rpow_atTop (q + p / 4) ha).tendsto_div_nhds_zero.comp
    (time_top (n := id) ht)).const_mul (Real.sqrt (p / (p + 1)) * (2 * K) ^ (p / 4))
  rw [mul_zero] at hh
  have hv := h.grows.eventually (eventually_gt_atTop 1)
  have ht' := (time_top (n := id) ht).eventually (eventually_gt_atTop 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [priceUnit_pos ht h hp, ht'] with n hi hn
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hn.le) _) hi.le
  filter_upwards [hv, ht', hu] with n hn ht₁ hb
  have hl := Real.log_pos hn
  have hr : 0 < Real.log (time (D n)) := Real.log_pos ht₁
  have h₀ := time_pos (D n)
  have hd := Real.rpow_le_rpow (by positivity : 0 ≤ 2 * Real.log (atomSize D R n) / time (D n))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb zero_le_two) h₀.le) ha.le
  rw [priceUnit_eq hn hp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (Real.sqrt_nonneg _)) (Real.rpow_nonneg hr.le _)).trans_eq ?_
  simp only [Function.comp_apply, id_eq, Real.rpow_add hr, ← mul_assoc (2 : ℝ),
    Real.div_rpow (show 0 ≤ 2 * K * Real.log (time (D n)) by positivity) h₀.le,
    Real.mul_rpow (show 0 ≤ 2 * K by positivity) hr.le]
  ring

theorem clippedOdds_nonneg (hs : ∀ᶠ n in atTop, 0 ≤ S n) (D : Design) :
    ∀ᶠ n in atTop, 0 ≤ clippedOdds D S n := by
  filter_upwards [hs] with n hi
  have ht : 1 ≤ time (D n) := by unfold time; linarith only [strength_nonneg (D n)]
  exact le_min hi (div_nonneg zero_le_one (Real.log_nonneg ht))

theorem small_adjustment (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hu : ∀ᶠ n in atTop, S n ≤ 1 / Real.log (time (D n))) :
    Tendsto (fun n => Real.log (adjustment D S n) / Real.log (atomSize D V n))
      atTop (𝓝 0) := by
  let C := 1 + (1 / 2 + Real.exp (1 / 2))
  have hl : Tendsto (fun n => Real.log (time (D n))) atTop atTop :=
    Real.tendsto_log_atTop.comp (time_top (n := id) ht)
  have hg := Real.tendsto_log_atTop.comp h.grows
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := Real.log C)).div_atTop hg) ?_ ?_
  · filter_upwards [hs, h.grows.eventually (eventually_gt_atTop 1)] with n hi hn
    exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right
      (mul_nonneg hi (allowance_pos _).le))) (Real.log_pos hn).le
  filter_upwards [hs, hu, hl.eventually (eventually_ge_atTop 1),
    h.grows.eventually (eventually_gt_atTop 1)] with n hi ha h₁ hn
  apply div_le_div_of_nonneg_right _ (Real.log_pos hn).le
  apply Real.log_le_log (adjustment_pos hi D)
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_right ha (allowance_pos _).le).trans ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (zero_lt_one.trans_le h₁), allowance]
  linarith only [le_mul_of_one_le_right (Real.exp_pos (1 / 2)).le h₁]

theorem clipped_adjusted (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    let W := adjustedAtom D V (clippedOdds D S)
    DominantAtom D W ∧
      Tendsto (fun n => Real.log (atomSize D W n) / Real.log (atomSize D V n)) atTop (𝓝 1) :=
  h.adjusted (clippedOdds_nonneg hs D) (small_adjustment ht h (clippedOdds_nonneg hs D)
    (Eventually.of_forall fun _ => min_le_right _ _))

end Rati.SLT.DiscountProbe.Local
