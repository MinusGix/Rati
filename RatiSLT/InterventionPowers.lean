/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionGap
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Separated polynomial scales

When the smallest feasible information is of order n^q and the loading
has another factor of n^r, the frequentist mean has an extra log log n.
We prove asymptotic equivalences for the deterministic scales and
two-sided orders for the random statistic and its expectation.
-/

noncomputable section
namespace Rati.SLT

open Filter Asymptotics MeasureTheory
open scoped Topology

theorem HasRateInProbability.of_isTheta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {r s : ℕ → ℝ} (h : HasRateInProbability P Y r) (he : r =Θ[atTop] s)
    (hr : ∀ᶠ n in atTop, 0 ≤ r n) (hs : ∀ᶠ n in atTop, 0 ≤ s n) :
    HasRateInProbability P Y s := by
  obtain ⟨a, ha, hl⟩ := he.2.exists_pos
  obtain ⟨b, hb, hu⟩ := he.1.exists_pos
  refine h.of_comparable (inv_pos.mpr ha) hb ?_
  filter_upwards [hl.bound, hu.bound, hr, hs] with n h₁ h₂ h₃ h₄
  simp only [Real.norm_eq_abs, abs_of_nonneg h₃, abs_of_nonneg h₄] at h₁ h₂
  exact ⟨(inv_mul_le_iff₀ ha).mpr h₁, h₂⟩

namespace DiscountProbe.Intervention

open ShiftedQuadratic

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] (Q : ∀ n, Intervention (I n))
  {c k q r : ℝ}

private theorem norm_top {f : ℕ → ℝ} (ht : Tendsto f atTop atTop) :
    Tendsto (norm ∘ f) atTop atTop :=
  tendsto_atTop_mono (fun n => Real.le_norm_self (f n)) ht

private theorem power_top (hc : 0 < c) (hq : 0 < q) :
    Tendsto (fun n : ℕ => c * (n : ℝ) ^ q) atTop atTop :=
  ((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc

private theorem log_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem loglog_top : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_top

theorem power_width (hk : 0 < k) (hr : 0 < r)
    (ha : (fun n => (Q n).biasScale / (Q n).zeroScale) ~[atTop] fun n => k * (n : ℝ) ^ r) :
    (fun n => (Q n).width) ~[atTop] (fun n => r * Real.log n) := by
  have ht := power_top hk hr
  have hl := (ha.const_add_of_norm_tendsto_atTop (c := 2) (norm_top ht)).log ht
  have hc := (IsEquivalent.refl (l := atTop) (u := fun n : ℕ => r * Real.log n))
    |>.const_add_of_norm_tendsto_atTop (c := Real.log k) (norm_top (log_top.const_mul_atTop hr))
  refine hl.trans (hc.congr_left ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Real.log_mul hk.ne' (by positivity), Real.log_rpow (by positivity)]

theorem power_inflation (hk : 0 < k) (hr : 0 < r)
    (ha : (fun n => (Q n).biasScale / (Q n).zeroScale) ~[atTop] fun n => k * (n : ℝ) ^ r) :
    (fun n => (Q n).inflation) ~[atTop] (fun n => Real.log (Real.log n)) := by
  have h := (power_width Q hk hr ha).log (log_top.const_mul_atTop hr)
  have hc := (IsEquivalent.refl (l := atTop) (u := fun n : ℕ => Real.log (Real.log n)))
    |>.const_add_of_norm_tendsto_atTop (c := Real.log r) (norm_top loglog_top)
  have he : (fun n => Real.log ((Q n).width)) ~[atTop] (fun n => Real.log (Real.log n)) := by
    refine h.trans (hc.congr_left ?_)
    filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n hn
    rw [Real.log_mul hr.ne' hn.ne']
  refine (he.const_add_of_norm_tendsto_atTop (c := Real.log 8) (norm_top loglog_top)).congr_left
    (Eventually.of_forall fun n => ?_)
  exact (Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (Q n).width_pos.ne').symm

theorem zeroScale_feasible {ι : Type*} [Fintype ι] (D : Intervention ι)
    (hm : |D.slope| ≤ 1) : D.zeroScale = D.rewardScale := by
  simp [zeroScale, minimum, excess, max_eq_right (sub_nonpos.mpr hm)]

theorem meanScale_feasible {ι : Type*} [Fintype ι] (D : Intervention ι)
    (hm : |D.slope| ≤ 1) : D.meanScale = 2 + D.zeroScale / D.inflation := by
  simp [meanScale, minimum, excess, max_eq_right (sub_nonpos.mpr hm), meanBase]

theorem power_gap (hc : 0 < c) (hq : 0 < q) (hk : 0 < k) (hr : 0 < r)
    (hd : (fun n => (Q n).zeroScale) ~[atTop] fun n => c * (n : ℝ) ^ q)
    (ha : (fun n => (Q n).biasScale / (Q n).zeroScale) ~[atTop] fun n => k * (n : ℝ) ^ r)
    (hm : ∀ᶠ n in atTop, |(Q n).slope| ≤ 1) : Gap Q := by
  refine ⟨ha.tendsto_atTop_iff.mpr (power_top hk hr), ?_⟩
  have ht := (hd.tendsto_atTop_iff.mpr (power_top hc hq)).inv_tendsto_atTop.const_mul 2
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hm] with n hn
  simp [boundaryShare, excess, max_eq_right (sub_nonpos.mpr hn), div_eq_mul_inv]

private theorem power_loglog_top (hc : 0 < c) (hq : 0 < q) :
    Tendsto (fun n : ℕ => c * (n : ℝ) ^ q / Real.log (Real.log n)) atTop atTop := by
  have h₀ := (isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ : Tendsto (fun n : ℕ => Real.log (Real.log n) / (n : ℝ) ^ q) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h₀ ?_ ?_
    · filter_upwards [loglog_top.eventually (eventually_ge_atTop 0)] with n hn
      exact div_nonneg hn (by positivity)
    filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right
      ((Real.log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)) (by positivity)
  have hp : ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log n) / (n : ℝ) ^ q := by
    filter_upwards [loglog_top.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
      with n hn hn'
    exact div_pos hn (by positivity)
  have ht := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h₁ hp)
  simpa only [Function.comp_def, inv_div, mul_div_assoc] using ht.const_mul_atTop hc

theorem power_meanScale (hc : 0 < c) (hq : 0 < q) (hk : 0 < k) (hr : 0 < r)
    (hd : (fun n => (Q n).zeroScale) ~[atTop] fun n => c * (n : ℝ) ^ q)
    (ha : (fun n => (Q n).biasScale / (Q n).zeroScale) ~[atTop] fun n => k * (n : ℝ) ^ r)
    (hm : ∀ᶠ n in atTop, |(Q n).slope| ≤ 1) :
    (fun n => (Q n).meanScale) ~[atTop] fun n => c * (n : ℝ) ^ q / Real.log (Real.log n) := by
  have ht := hd.div (power_inflation Q hk hr ha)
  refine (ht.const_add_of_norm_tendsto_atTop (c := 2)
    (norm_top (power_loglog_top hc hq))).congr_left ?_
  filter_upwards [hm] with n hn using ((Q n).meanScale_feasible hn).symm

variable [∀ n, DecidableEq (I n)]

theorem power_orders (hc : 0 < c) (hq : 0 < q) (hk : 0 < k) (hr : 0 < r)
    (hd : (fun n => (Q n).zeroScale) ~[atTop] fun n => c * (n : ℝ) ^ q)
    (ha : (fun n => (Q n).biasScale / (Q n).zeroScale) ~[atTop] fun n => k * (n : ℝ) ^ r)
    (hm : ∀ᶠ n in atTop, |(Q n).slope| ≤ 1) :
    ((fun n => (Q n).zeroRate) =Θ[atTop] fun n => ((n : ℝ) ^ q * Real.log n)⁻¹) ∧
    ((fun n => (Q n).expectedCost) =Θ[atTop]
      fun n => Real.log (Real.log n) / ((n : ℝ) ^ q * Real.log n)) := by
  have hl := power_width Q hk hr ha
  have hw := (isTheta_const_mul_right hr.ne').mp hl.isTheta
  have hd' := (isTheta_const_mul_right hc.ne').mp hd.isTheta
  have h' := power_meanScale Q hc hq hk hr hd ha hm
  simp_rw [mul_div_assoc] at h'
  have h'' := (isTheta_const_mul_right hc.ne').mp h'.isTheta
  refine ⟨(hd'.mul hw).inv, (expectedCost_order Q).trans ?_⟩
  have he := (h''.mul hw).inv
  simp only [div_mul_eq_mul_div, inv_div] at he
  exact he

theorem power_cost_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, I n → Ω → Bool} (h : ∀ n, IsProbeSample P 0 0 (X n))
    (hc : 0 < c) (hq : 0 < q) (hk : 0 < k) (hr : 0 < r)
    (hd : (fun n => (Q n).zeroScale) ~[atTop] fun n => c * (n : ℝ) ^ q)
    (ha : (fun n => (Q n).biasScale / (Q n).zeroScale) ~[atTop] fun n => k * (n : ℝ) ^ r)
    (hm : ∀ᶠ n in atTop, |(Q n).slope| ≤ 1) :
    HasRateInProbability P (fun n ω => (Q n).cost (fun i => X n i ω))
      (fun n => ((n : ℝ) ^ q * Real.log n)⁻¹) := by
  refine (cost_rate Q h).of_isTheta (power_orders Q hc hq hk hr hd ha hm).1
    (Eventually.of_forall fun n => (Q n).zeroRate_pos.le) ?_
  filter_upwards [log_top.eventually (eventually_ge_atTop 0)] with n hn
  exact inv_nonneg.mpr (mul_nonneg (by positivity) hn)

end DiscountProbe.Intervention
end Rati.SLT
