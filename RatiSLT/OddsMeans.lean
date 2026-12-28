/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionMass
import RatiSLT.OddsRange

/-! # The mean direct mass and the mean baseline risk separately

A Gaussian equivalent for each mean works uniformly right up to
subexponential odds, even when both quantities are extremely small.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {B R S : ℕ → ℝ} {c ε : ℝ}
open Selection

def normalSlab (a : ℝ) := selectionMass (gaussianReal 0 1) normalEvidence a

theorem normalSlab_pos {a : ℝ} (ha : 0 ≤ a) : 0 < normalSlab a :=
  selectionMass_pos normalEvidence_continuous.measurable normalEvidence_pos ha

theorem normalSlab_large :
    Tendsto (fun a => a * normalSlab a / normalWidth a) atTop (𝓝 1) := by
  have hm := normalWindow_mass.div_const 2
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
  have he : normalSlab a = normalWidth a / (2 * a) * ∫ x, normalWindow a x := by
    simpa only [normalSlab, selectionMass, zero_add, pow_one, pow_zero, one_mul] using
      normal_scaled_moment ha 0
  rw [he]
  have hw := normalWidth_pos ha
  have hp := zero_lt_one.trans ha
  field_simp

theorem expectedSlab_eq (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (r : ℝ) :
    expectedSlab P D Y n r =
      selectionMass P (evidenceSample D Y n) (root (D n) * r) := by
  simp only [selectionMass, evidenceSample, share_eq_slab, expectedSlab]

theorem expectedSlab_pos {n : ℕ} {r : ℝ} (hx : IsProbeSample P (D n) 0 (Y n))
    (hr : 0 ≤ r) : 0 < expectedSlab P D Y n r := by
  rw [expectedSlab_eq]
  exact selectionMass_pos
    ((measurable_of_finite (scaledEvidence (D n))).comp hx.joint_law.measurable)
    (fun _ => scaledEvidence_pos _ _) (mul_nonneg (root_pos _).le hr)

theorem slab_bounded_relative (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n)
    (hb : ∃ b > 0, ∀ᶠ n in atTop, atomSize D R n ≤ b) :
    Tendsto (fun n => expectedSlab P D Y n (R n) / normalSlab (atomSize D R n))
      atTop (𝓝 1) := by
  have he : TendstoInDistribution (evidenceSample D Y) atTop normalEvidence
      (fun _ => P) (gaussianReal 0 1) := by
    have hj := (sampled_joint hx hd ht).continuous_comp continuous_fst
    exact hj
  have hh := selectionMass_curve he normalEvidence_continuous.measurable normalEvidence_pos
    (fun n => (measurable_of_finite (scaledEvidence (D n))).comp (hx n).joint_law.measurable)
    (fun _ _ => scaledEvidence_pos _ _)
  have hu : ∀ᶠ n in atTop, 0 ≤ atomSize D R n :=
    hr.mono fun _ hn => mul_nonneg (root_pos _).le hn
  simpa only [inv_div_inv, inv_div, inv_one, normalSlab, expectedSlab_eq,
    atomSize] using (hh.relative_bounded hu hb).inv₀ one_ne_zero

theorem slab_large_relative (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) :
    Tendsto (fun n => expectedSlab P D Y n (R n) / normalSlab (atomSize D R n))
      atTop (𝓝 1) := by
  have ht' : Tendsto (fun n => atomSize D R n * expectedSlab P D Y n (R n) /
        normalWidth (atomSize D R n)) atTop (𝓝 1) := by
    refine (slab_moving hx hd ht h).congr' ?_
    filter_upwards [(h.window ht).basic] with n hn
    have hp := root_pos (D n)
    have he : normalWidth (atomSize D R n) =
        root (D n) * (2 / atomPrecision D R n) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, root, ← Real.sqrt_mul (time_pos _).le, atomPrecision,
        div_div_eq_mul_div, mul_div_cancel₀ _ (time_pos _).ne', normalWidth]
    rw [he, atomSize, mul_assoc, mul_div_mul_left _ _ hp.ne']
  have hh := ht'.div (normalSlab_large.comp h.grows) one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [(h.window ht).basic] with n hn
  rw [Pi.div_apply, Function.comp_apply,
    div_div_div_cancel_right₀ (normalWidth_pos hn.1).ne',
    mul_div_mul_left _ _ (zero_lt_one.trans hn.1).ne']

theorem slab_uniform (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : SubexponentialCap D B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc 0 (B n),
      |expectedSlab P D Y n r / normalSlab (root (D n) * r) - 1| < ε := by
  refine h.uniform ht (fun R hr hb => ?_) (fun R hu => ?_)
  · simpa only [Real.dist_eq, atomSize] using
      Metric.tendsto_nhds.mp (slab_bounded_relative hx hd ht hr hb) ε hε
  · simpa only [Real.dist_eq, atomSize] using
      Metric.tendsto_nhds.mp (slab_large_relative hx hd ht hu) ε hε

theorem slab_relative (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : SubexponentialCap D R) :
    Tendsto (fun n => expectedSlab P D Y n (R n) / normalSlab (atomSize D R n))
      atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [slab_uniform hx hd ht h hε, h.nonneg] with n hn hr
  rw [Real.dist_eq]
  exact hn (R n) ⟨hr, le_rfl⟩

theorem baseline_relative (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : SubexponentialCap D R) :
    Tendsto (fun n => time (D n) * expectedRisk P D Y n (R n) 0 /
      (normalSelected (atomSize D R n) * normalSlab (atomSize D R n))) atTop (𝓝 1) := by
  have hh := (selected_relative hx hd ht h).mul (slab_relative hx hd ht h)
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [h.nonneg] with n hn
  rw [atomSize, div_mul_div_comm, selected_eq P D Y n hn]
  change time (D n) * expectedRisk P D Y n (R n) 0 / expectedSlab P D Y n (R n) *
    expectedSlab P D Y n (R n) / _ = _
  rw [div_mul_cancel₀ _ (expectedSlab_pos (hx n) hn).ne']

theorem SubexponentialCap.mono (h : SubexponentialCap D B)
    (hr : ∀ᶠ n in atTop, R n ∈ Icc 0 (B n)) : SubexponentialCap D R := by
  refine ⟨hr.mono fun _ hn => hn.1, squeeze_zero' ?_ ?_ h.slow⟩
  · exact hr.mono fun n hn => div_nonneg
      (Real.log_nonneg (le_add_of_nonneg_right hn.1)) (time_pos _).le
  exact hr.mono fun n hn => div_le_div_of_nonneg_right
    (Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one hn.1)
      (add_le_add_right hn.2 1)) (time_pos _).le

theorem baseline_uniform (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : SubexponentialCap D B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc 0 (B n),
      |time (D n) * expectedRisk P D Y n r 0 /
        (normalSelected (root (D n) * r) * normalSlab (root (D n) * r)) - 1| < ε := by
  refine uniform_of_selections (s := fun n => Icc 0 (B n)) (z := fun _ => 0)
    (h.nonneg.mono fun _ hn => ⟨le_rfl, hn⟩) fun R hr => ?_
  simpa only [Real.dist_eq, atomSize] using
    Metric.tendsto_nhds.mp (baseline_relative hx hd ht (h.mono hr)) ε hε

end Rati.SLT.DiscountProbe.Local
