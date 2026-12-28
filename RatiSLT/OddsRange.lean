/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.UniformRange
import RatiSLT.MovingEffect
import RatiSLT.NormalLarge

/-! # Relative calibration throughout the subexponential range

Join the central limit theorem and the moving cutoff. The error is
uniform even for schedules alternating between the two regimes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {B R S : ℕ → ℝ} {c ε : ℝ}

structure SubexponentialCap (D : Design) (B : ℕ → ℝ) : Prop where
  nonneg : ∀ᶠ n in atTop, 0 ≤ B n
  slow : Tendsto (fun n => Real.log (1 + B n) / time (D n)) atTop (𝓝 0)

theorem root_log_zero (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => Real.log (root (D n)) / time (D n)) atTop (𝓝 0) := by
  have hh := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (time_top (n := id) ht)).div_const 2
  rw [zero_div] at hh
  refine hh.congr fun n => ?_
  simp only [Function.comp_apply, id_eq, root, Real.log_sqrt (time_pos _).le]
  ring

theorem SubexponentialCap.dominant (h : SubexponentialCap D B)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hb : ∀ᶠ n in atTop, R n ≤ 1 + B n)
    (hu : Tendsto (atomSize D R) atTop atTop) : DominantAtom D R := by
  have hl := (root_log_zero ht).add h.slow
  rw [zero_add] at hl
  have hg := hu.eventually (eventually_ge_atTop 1)
  refine ⟨hu, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (hg.mono fun n hn => div_nonneg (Real.log_nonneg hn) (time_pos _).le) ?_⟩
  filter_upwards [hg, hb, h.nonneg] with n hn hbn hp
  rw [← add_div, ← Real.log_mul (root_pos _).ne' (by positivity)]
  exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le hn)
    (mul_le_mul_of_nonneg_left hbn (root_pos _).le)) (time_pos _).le

theorem SubexponentialCap.uniform (h : SubexponentialCap D B)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) {Q : ℕ → ℝ → Prop}
    (hb : ∀ R : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ R n) →
      (∃ b > 0, ∀ᶠ n in atTop, atomSize D R n ≤ b) → ∀ᶠ n in atTop, Q n (R n))
    (hu : ∀ R : ℕ → ℝ, DominantAtom D R → ∀ᶠ n in atTop, Q n (R n)) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc 0 (B n), Q n r := by
  refine uniform_of_escape (s := fun n => Icc 0 (B n)) (t := fun n => Iic (1 + B n))
    (z := fun _ => 0) (w := fun _ => 1) (u := fun n r => root (D n) * r)
    ?_ ?_ ?_ (fun R hr => hb R (hr.mono fun _ hn => hn.1))
    (fun R hr he => hu R (h.dominant ht hr he))
  · exact h.nonneg.mono fun n hn => ⟨⟨le_rfl, hn⟩, (mul_zero _).le⟩
  · exact h.nonneg.mono fun _ hn =>
      ⟨fun _ hx => hx.2.trans (le_add_of_nonneg_left zero_le_one), le_add_of_nonneg_right hn⟩
  · simp only [mul_one]
    exact Real.tendsto_sqrt_atTop.comp (time_top (n := id) ht)

theorem selected_large_relative (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) :
    Tendsto (fun n => selected P D Y n (atomSize D R n) / normalSelected (atomSize D R n))
      atTop (𝓝 1) := by
  have hp : (2 / 3 : ℝ) ≠ 0 := by norm_num
  have hh := (selected_moving hx hd ht h).div (normalSelected_large.comp h.grows) hp
  rw [div_self hp] at hh
  refine hh.congr' ?_
  filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with n hn
  exact div_div_div_cancel_right₀ (Real.log_pos hn).ne' _ _

theorem selected_uniform (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : SubexponentialCap D B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc 0 (B n),
      |selected P D Y n (root (D n) * r) / normalSelected (root (D n) * r) - 1| < ε := by
  refine h.uniform ht (fun R hr hb => ?_) (fun R hu => ?_)
  · have hp : ∀ᶠ n in atTop, 0 ≤ atomSize D R n :=
      hr.mono fun _ hn => mul_nonneg (root_pos _).le hn
    simpa only [Real.dist_eq, atomSize] using
      Metric.tendsto_nhds.mp ((selected_curve hx hd ht).relative_bounded hp hb) ε hε
  · simpa only [Real.dist_eq, atomSize] using
      Metric.tendsto_nhds.mp (selected_large_relative hx hd ht hu) ε hε

theorem selected_relative (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : SubexponentialCap D R) :
    Tendsto (fun n => selected P D Y n (atomSize D R n) / normalSelected (atomSize D R n))
      atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [selected_uniform hx hd ht h hε, h.nonneg] with n hn hr
  rw [Real.dist_eq]
  exact hn (R n) ⟨hr, le_rfl⟩

theorem bounded_negligible (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n)
    (hb : ∃ b > 0, ∀ᶠ n in atTop, atomSize D R n ≤ b) :
    Tendsto (fun n => (1 + 2 * allowance (time (D n))) *
      (expectedRisk P D Y n (R n) 0 / expectedSlab P D Y n (R n))) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := hb
  have h := selected_curve hx hd ht
  have hh := (allowance_zero.comp (time_top (n := id) ht)).abs.mul (h.pointwise b hb.le)
  rw [abs_zero, zero_mul] at hh
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [hr, hb'] with n hn hbn
  have hp : 0 ≤ root (D n) * R n := mul_nonneg (root_pos _).le hn
  have hu := mul_le_mul_of_nonneg_left (h.mono n hp hb.le hbn)
    (abs_nonneg ((1 + 2 * allowance (time (D n))) / time (D n)))
  refine le_trans (le_of_eq ?_) hu
  rw [← abs_of_pos (h.pos_at n hp), ← abs_mul, selected_eq P D Y n hn,
    mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (time_pos _).ne']
  rfl

open ModelEffect

/-- Relative accuracy for all latent odds, including arbitrarily small effects.
The cap applies only to the null odds. -/
theorem arithmetic_relative (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : SubexponentialCap D B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc 0 (B n), ∀ ρ ≥ 0,
      |arithmeticEffect P D Y n r ρ -
        fraction (time (D n) * ρ) (normalSelected (root (D n) * r))| ≤
      ε * fraction (time (D n) * ρ) (normalSelected (root (D n) * r)) := by
  have hcurve := selected_curve hx hd ht
  have hrel (R : ℕ → ℝ) (hr : ∀ᶠ n in atTop, 0 ≤ R n)
      (he : Tendsto (fun n => selected P D Y n (atomSize D R n) /
        normalSelected (atomSize D R n)) atTop (𝓝 1))
      (U : ℕ → ℝ)
      (hb : ∀ᶠ n in atTop, ∀ ρ ≥ 0, Bounds (expectedRisk P D Y n (R n) 0)
        (expectedRisk P D Y n (R n) ρ) (expectedSlab P D Y n (R n)) ρ (U n))
      (hu : Tendsto (fun n => (1 + 2 * U n) *
        (expectedRisk P D Y n (R n) 0 / expectedSlab P D Y n (R n))) atTop (𝓝 0)) :
      ∀ᶠ n in atTop, ∀ ρ ≥ 0,
      |arithmeticEffect P D Y n (R n) ρ -
        fraction (time (D n) * ρ) (normalSelected (root (D n) * (R n)))| ≤
      ε * fraction (time (D n) * ρ) (normalSelected (root (D n) * (R n))) := by
    refine uniform_scaled (T := fun n => time (D n)) (A := fun n => expectedRisk P D Y n (R n))
      (V := fun n => normalSelected (atomSize D R n)) hb hu
      (Eventually.of_forall fun _ => time_pos _)
      (hr.mono fun _ hn => hcurve.pos (mul_nonneg (root_pos _).le hn)) (he.congr' ?_) hε
    filter_upwards [hr] with n hn
    rw [atomSize, selected_eq P D Y n hn, mul_div_assoc]
    rfl
  refine h.uniform ht (fun R hr hb => ?_) (fun R hu => ?_)
  · have hp : ∀ᶠ n in atTop, 0 ≤ atomSize D R n :=
      hr.mono fun _ hn => mul_nonneg (root_pos _).le hn
    refine hrel R hr (hcurve.relative_bounded hp hb) (fun n => allowance (time (D n)))
      ?_ (bounded_negligible hx hd ht hr hb)
    filter_upwards [hr, ht.eventually (eventually_ge_atTop 1)] with n hn ht' ρ hρ
    exact expected_bounds (hx n) (hd n) ht' hn hρ
  · exact hrel R (hu.positive.mono fun _ hn => hn.le) (selected_large_relative hx hd ht hu)
      _ (moving_bounds hx hd ht hu) (moving_negligible hx hd ht hu)

theorem arithmetic_profile (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : SubexponentialCap D R) (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    Tendsto (fun n => arithmeticEffect P D Y n (R n) (S n) -
      fraction (time (D n) * S n) (normalSelected (atomSize D R n))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [arithmetic_relative hx hd ht h (half_pos hε), h.nonneg, hs]
    with n hn hr hsn
  rw [Real.dist_eq, sub_zero]
  have hp := (selected_curve hx hd ht).pos (mul_nonneg (root_pos (D n)).le hr)
  exact (hn _ ⟨hr, le_rfl⟩ _ hsn).trans_lt ((mul_le_of_le_one_right (half_pos hε).le
    (fraction_mem (mul_nonneg (time_pos _).le hsn) hp).2).trans_lt (half_lt_self hε))

theorem arithmetic_profile_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : SubexponentialCap D R) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hc : 0 ≤ c) :
    Tendsto (fun n => arithmeticEffect P D Y n (R n) (S n)) atTop (𝓝 (c / (2 + c))) ↔
      Tendsto (fun n => time (D n) * S n / normalSelected (atomSize D R n)) atTop (𝓝 c) := by
  have hh := arithmetic_profile hx hd ht h hs
  have hv : ∀ᶠ n in atTop, 0 < normalSelected (atomSize D R n) :=
    h.nonneg.mono fun _ hn => (selected_curve hx hd ht).pos (mul_nonneg (root_pos _).le hn)
  have hr : ∀ᶠ n in atTop, 0 ≤ time (D n) * S n :=
    hs.mono fun _ hn => mul_nonneg (time_pos _).le hn
  rw [← fraction_limit_iff hv hr hc]
  constructor
  · intro he
    simpa only [sub_sub_cancel, sub_zero] using he.sub hh
  · intro he
    simpa only [sub_add_cancel, zero_add] using hh.add he

theorem arithmetic_profile_one_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : SubexponentialCap D R) (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    Tendsto (fun n => arithmeticEffect P D Y n (R n) (S n)) atTop (𝓝 1) ↔
      Tendsto (fun n => time (D n) * S n / normalSelected (atomSize D R n)) atTop atTop := by
  have hh := arithmetic_profile hx hd ht h hs
  have hv : ∀ᶠ n in atTop, 0 < normalSelected (atomSize D R n) :=
    h.nonneg.mono fun _ hn => (selected_curve hx hd ht).pos (mul_nonneg (root_pos _).le hn)
  have hr : ∀ᶠ n in atTop, 0 ≤ time (D n) * S n :=
    hs.mono fun _ hn => mul_nonneg (time_pos _).le hn
  rw [← fraction_one_iff hv hr]
  constructor
  · intro he
    simpa only [sub_sub_cancel, sub_zero] using he.sub hh
  · intro he
    simpa only [sub_add_cancel, zero_add] using hh.add he

end Rati.SLT.DiscountProbe.Local
