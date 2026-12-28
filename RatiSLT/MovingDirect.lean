/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DirectVolume
import RatiSLT.MovingPowers
import RatiSLT.NullEffect

/-! # Large and moving null odds in the binary discount experiment

The informative scale for the averages is log(√t r) / t. Conditioning on a
direct draw after averaging gives an asymptotically uniform absolute reward
out to the square root of twice this scale.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S : ℕ → ℝ} {p c : ℝ}
open SingularLearningTheory

/-- Null mass in units of the width of the ordinary direct posterior. -/
def atomSize (D : Design) (R : ℕ → ℝ) (n : ℕ) := root (D n) * R n

def atomPrecision (D : Design) (R : ℕ → ℝ) (n : ℕ) :=
  time (D n) / Real.log (atomSize D R n)

structure DominantAtom (D : Design) (R : ℕ → ℝ) : Prop where
  grows : Tendsto (atomSize D R) atTop atTop
  localizes : Tendsto (fun n => Real.log (atomSize D R n) / time (D n)) atTop (𝓝 0)

theorem DominantAtom.window (h : DominantAtom D R)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Spike.Window (1 / 2) 1 (fun n => time (D n)) R (atomSize D R) (atomPrecision D R) := by
  refine Spike.Window.of_ratio (time_top (n := id) ht) h.grows
    (Eventually.of_forall fun n => ?_) h.localizes
  rw [atomSize, root, Real.sqrt_eq_rpow, laplaceScale, sub_self, Real.rpow_zero, mul_one,
    Real.rpow_neg (time_pos _).le, div_inv_eq_mul, mul_comm]

theorem DominantAtom.positive (h : DominantAtom D R) : ∀ᶠ n in atTop, 0 < R n := by
  filter_upwards [h.grows.eventually (eventually_gt_atTop 0)] with n hn
  exact pos_of_mul_pos_right hn (root_pos _).le

private theorem direct_law (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Spike.Regular P ProductModel.unitInterval Atom.localLoss (fun n => time (D n))
      (rowRatio D Y id) :=
  probe_regular hx hd (time_top (n := id) ht) measurable_id fun _ hw => abs_le.mpr hw

private theorem direct_scale {j : ℝ} (hj : 0 < j) (p : ℝ) :
    (2 / j) ^ ((p + 1) / 2) = 2 ^ (p / 2) * 2 ^ (1 / 2 : ℝ) *
      laplaceScale (1 / 2 + p / 2) 1 j := by
  rw [laplaceScale, sub_self, Real.rpow_zero, mul_one, Real.rpow_neg hj.le,
    Real.div_rpow zero_le_two hj.le, ← Real.rpow_add zero_lt_two, ← div_eq_mul_inv,
    add_comm (1 / 2 : ℝ), show (p + 1) / 2 = p / 2 + 1 / 2 by ring]

theorem direct_moving (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p) :
    Tendsto (fun n => R n * (∫ ω, Atom.directMoment (R n) p
      (likelihood (D n) (fun i => Y n i ω)) ∂P) /
        (2 / atomPrecision D R n) ^ ((p + 1) / 2)) atTop (𝓝 (1 / (p + 1))) := by
  have hk : Measurable Atom.localLoss := by unfold Atom.localLoss; fun_prop
  have hn (x : ℝ) (_ : x ∈ ProductModel.unitInterval) : 0 ≤ Atom.localLoss x := by
    unfold Atom.localLoss
    positivity
  have hb (x : ℝ) (hx : x ∈ ProductModel.unitInterval) : Atom.localLoss x ≤ 1 := by
    have hx' : |x| ≤ 1 := abs_le.mpr hx
    unfold Atom.localLoss
    nlinarith only [sq_le_sq.mpr (by simpa using hx' : |x| ≤ |(1 : ℝ)|)]
  have hw := h.window ht
  have ht' := hw.power (direct_law hx hd ht)
    (probe_tests_at hx (hw.grows.eventually (eventually_gt_atTop 1)) id _)
    (Atom.direct_volume zero_lt_one) (by positivity) (by norm_num)
    measurableSet_Icc (Atom.directPrior_finite 1) hk hn (r := p / 2) (by positivity)
    (weightedPrior_finite (c := (1 : ℝ) ^ (p / 2)) measurableSet_Icc (Atom.directPrior_finite 1)
      (fun w hw => Real.rpow_le_rpow (hn w hw) (hb w hw) (by positivity)))
  have hh := ht'.div_const ((2 : ℝ) ^ (1 / 2 : ℝ))
  rw [div_one, mul_div_cancel_left₀ _ (by positivity),
    show (1 / 2 : ℝ) / (1 / 2 + p / 2) = 1 / (p + 1) by field_simp; ring] at hh
  refine hh.congr' ?_
  filter_upwards [hw.basic] with n ht
  have hf (ω : Ω) : 0 < likelihood (D n) (fun i => Y n i ω) 0 := likelihood_pos _ _ _
  simp_rw [fun ω => Atom.directMoment_prior zero_lt_one (R n) p (hf ω), div_one,
    integral_const_mul]
  rw [direct_scale (zero_lt_one.trans ht.2.1)]
  unfold rowRatio probeRatio
  simp only [id_eq]
  field_simp

theorem slab_moving (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) :
    Tendsto (fun n => R n * expectedSlab P D Y n (R n) /
      (2 / atomPrecision D R n) ^ (1 / 2 : ℝ)) atTop (𝓝 1) := by
  simpa only [expectedSlab, Atom.directMoment_zero, zero_add, div_one] using
    direct_moving hx hd ht h le_rfl

theorem risk_moving (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) :
    Tendsto (fun n => R n * expectedRisk P D Y n (R n) 0 /
      (2 / atomPrecision D R n) ^ (3 / 2 : ℝ)) atTop (𝓝 (1 / 3)) := by
  simpa only [expectedRisk, Atom.directMoment_two, show (2 : ℝ) + 1 = 3 by norm_num] using
    direct_moving hx hd ht h zero_le_two

theorem risk_per_slab (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) :
    Tendsto (fun n => atomPrecision D R n *
      (expectedRisk P D Y n (R n) 0 / expectedSlab P D Y n (R n))) atTop (𝓝 (2 / 3)) := by
  have hv := ((risk_moving hx hd ht h).div (slab_moving hx hd ht h) one_ne_zero).const_mul 2
  rw [div_one, ← mul_div_assoc, mul_one] at hv
  refine hv.congr' ?_
  filter_upwards [(h.window ht).basic] with n hn
  have hp := zero_lt_one.trans hn.2.1
  have hR := hn.2.2.2
  have he : 0 < 2 / atomPrecision D R n := by positivity
  rw [Pi.div_apply, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add he,
    Real.rpow_one, div_mul_eq_div_div, div_div_div_cancel_right₀
      (Real.rpow_pos_of_pos he _).ne']
  field_simp

theorem selected_moving (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) :
    Tendsto (fun n => selected P D Y n (atomSize D R n) / Real.log (atomSize D R n))
      atTop (𝓝 (2 / 3)) := by
  refine (risk_per_slab hx hd ht h).congr' ?_
  filter_upwards [h.positive] with n hn
  rw [atomSize, selected_eq P D Y n hn.le, atomPrecision, atomSize, expectedRisk, expectedSlab]
  ring

end Rati.SLT.DiscountProbe.Local
