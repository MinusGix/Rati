/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogScale
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# A Gaussian experiment with an unknown logarithmic scale

Mixing the Gaussian likelihood over exp(t) for t ≥ 0 gives a finite
normalizer for a uniform unknown coordinate x in [-1,1]. Its posterior
second moment stays strictly below the prior second moment, even though
the likelihood can favor large coordinates at each fixed scale.
-/

noncomputable section
namespace Rati.SLT.LogScale

open MeasureTheory Set Filter
open scoped Topology

private abbrev U := Icc (-1 : ℝ) 1

def envelope (c M u : ℝ) := Real.exp (M ^ 2 / (2 * c)) * Real.exp (-(c / 2) * u ^ 2)

def kernel (z u : ℝ) := Real.exp (z * u - u ^ 2 / 2)

def gaussianMass (g : ℝ → ℝ) (z : ℝ) := mass g (kernel z)

def report (g : ℝ → ℝ) (z : ℝ) := gaussianMass g z / gaussianMass (fun _ => 1) z

def square := report (fun x => x ^ 2)

variable {c M z : ℝ} {g : ℝ → ℝ}

theorem continuous_envelope (c M : ℝ) : Continuous (envelope c M) := by
  unfold envelope
  fun_prop

theorem integrable_envelope (hc : 0 < c) (M : ℝ) : Integrable (envelope c M) :=
  (integrable_exp_neg_mul_sq (half_pos hc)).const_mul _

theorem envelope_bound (hc : 0 < c) (hz : |z| ≤ M) {u d : ℝ} (hd : c * u ^ 2 ≤ d) :
    |Real.exp (z * u - d)| ≤ envelope c M u := by
  rw [abs_of_pos (Real.exp_pos _), envelope, ← Real.exp_add, Real.exp_le_exp]
  have h : z * u - c * u ^ 2 ≤ M ^ 2 / (2 * c) + -(c / 2) * u ^ 2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (z - c * u),
      show z ^ 2 ≤ M ^ 2 by simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2]
  exact (sub_le_sub_left hd _).trans h

theorem continuous_kernel (z : ℝ) : Continuous (kernel z) := by unfold kernel; fun_prop

theorem kernel_bound (hz : |z| ≤ M) (u : ℝ) : |kernel z u| ≤ envelope (1 / 2) M u :=
  envelope_bound (by norm_num) hz (by linarith)

theorem kernel_integrable (hg : Continuous g) (hb : ∀ x ∈ U, |g x| ≤ 1) (z : ℝ) :
    IntegrableOn (sectionMass g (kernel z)) (Ioi 0) :=
  sectionMass_integrable hg hb (continuous_kernel _) (continuous_envelope _ _)
    (integrable_envelope (by norm_num) |z|) (kernel_bound le_rfl)

theorem continuous_gaussianMass (hg : Continuous g) (hb : ∀ x ∈ U, |g x| ≤ 1) :
    Continuous (gaussianMass g) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hz : ∀ᶠ y in 𝓝 z, |y| ≤ |z| + 1 :=
    (continuous_abs.tendsto z).eventually (ge_mem_nhds (show |z| < |z| + 1 by linarith))
  have ht := weighted_limit (l := 𝓝 z) (w := fun _ _ => 1) (M := 1) (c := 1)
    (A := kernel) (F := kernel z) hg hb (continuous_envelope _ _)
    (integrable_envelope (by norm_num) (|z| + 1))
    (Eventually.of_forall continuous_kernel) (hz.mono fun _ h => kernel_bound h)
    (fun u => (show Continuous (fun y => kernel y u) by unfold kernel; fun_prop).tendsto z)
    (Eventually.of_forall fun _ => measurable_const) (Eventually.of_forall fun _ _ _ => by simp)
    (fun _ _ => tendsto_const_nhds)
  simp only [one_mul] at ht
  exact ht

private theorem positive_unit (hg : Continuous g) (hp : ∀ x ∈ U, 0 ≤ g x)
    (hp' : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < g x) (z t : ℝ) : 0 < sectionMass g (kernel z) t := by
  have hc : Continuous (fun x => g x * kernel z (Real.exp t * x)) := by unfold kernel; fun_prop
  rw [sectionMass, setIntegral_pos_iff_support_of_nonneg_ae _ hc.integrableOn_Icc]
  · refine (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr zero_lt_one)).trans_le
      (measure_mono fun x hx => ?_)
    exact ⟨(mul_pos (hp' x hx) (Real.exp_pos _)).ne',
      le_trans (by norm_num) hx.1.le, hx.2.le⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (hp x hx) (Real.exp_pos _).le

theorem gaussianMass_pos (hg : Continuous g) (hb : ∀ x ∈ U, |g x| ≤ 1)
    (hp : ∀ x ∈ U, 0 ≤ g x) (hp' : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < g x) (z : ℝ) :
    0 < gaussianMass g z := by
  have h := positive_unit hg hp hp' z
  rw [gaussianMass, mass, setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t => (h t).le) (kernel_integrable hg hb z)]
  exact (isOpen_Ioi.measure_pos volume (nonempty_Ioi (a := (0 : ℝ)))).trans_le
    (measure_mono fun t ht => ⟨(h t).ne', ht⟩)

theorem denominator_pos (z : ℝ) : 0 < gaussianMass (fun _ => 1) z :=
  gaussianMass_pos continuous_const (fun _ _ => by simp) (fun _ _ => zero_le_one)
    (fun _ _ => zero_lt_one) _

theorem continuous_report (hg : Continuous g) (hb : ∀ x ∈ U, |g x| ≤ 1) :
    Continuous (report g) :=
  (continuous_gaussianMass hg hb).div
    (continuous_gaussianMass continuous_const (fun _ _ => by simp)) fun z =>
      (denominator_pos z).ne'

theorem square_bound (x : ℝ) (hx : x ∈ U) : |x ^ 2| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx)

theorem square_pos (z : ℝ) : 0 < square z :=
  div_pos (gaussianMass_pos (by fun_prop) square_bound (fun _ _ => sq_nonneg _)
    (fun _ hx => pow_pos hx.1 _) _) (denominator_pos _)

theorem continuous_square : Continuous square := continuous_report (by fun_prop) square_bound

/-- The gap from the prior second moment depends on the lowest scale
and on the normalizer of the whole mixture. -/
theorem square_gap (z : ℝ) :
    1 / 3 - square z = sectionMass (fun x => 1 - x ^ 2) (kernel z) 0 /
      (3 * gaussianMass (fun _ => 1) z) := by
  have h := even_identity (continuous_kernel z) (continuous_envelope _ _)
    (integrable_envelope (by norm_num) |z|) (kernel_bound le_rfl)
    (show Even (0 : ℕ) from ⟨0, rfl⟩) (even_two : Even (2 : ℕ))
  norm_num only [pow_zero, Nat.cast_zero, Nat.cast_ofNat, zero_add, one_mul,
    show (2 : ℝ) + 1 = 3 by norm_num] at h
  have hb : sectionMass (fun x => 1 - x ^ 2) (kernel z) 0 =
      sectionMass (fun _ => 1) (kernel z) 0 -
        sectionMass (fun x => x ^ 2) (kernel z) 0 := by
    unfold sectionMass
    simp_rw [sub_mul]
    rw [integral_sub]
    all_goals apply Continuous.integrableOn_Icc; unfold kernel; fun_prop
  have hp := denominator_pos z
  rw [hb, ← h, square, report]
  unfold gaussianMass at *
  field_simp

theorem square_lt_prior (z : ℝ) : square z < 1 / 3 := by
  rw [← sub_pos, square_gap]
  refine div_pos (positive_unit (by fun_prop) ?_ ?_ _ _) (mul_pos (by norm_num) (denominator_pos _))
  · exact fun x hx => sub_nonneg.mpr ((le_abs_self _).trans (square_bound x hx))
  · intro x hx
    nlinarith only [hx.1, hx.2]

private theorem endpoint_le (hz : 0 ≤ z) :
    sectionMass (fun x => 1 - x ^ 2) (kernel z) 0 ≤ 2 * Real.exp z := by
  have hc : Continuous (fun x => (1 - x ^ 2) * kernel z (Real.exp 0 * x)) := by
    unfold kernel
    fun_prop
  refine (setIntegral_mono_on hc.integrableOn_Icc
    (continuous_const (y := Real.exp z) |>.integrableOn_Icc) measurableSet_Icc ?_).trans_eq ?_
  · intro x hx
    rw [Real.exp_zero, one_mul]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (sub_le_self _ (sq_nonneg _))).trans ?_
    exact Real.exp_le_exp.mpr ((sub_le_self _ (by positivity)).trans
      (mul_le_of_le_one_right hz hx.2))
  · norm_num [setIntegral_const, Measure.real, Real.volume_Icc]

private theorem high_scale {t : ℝ} (hz : 0 ≤ z)
    (ht : t ∈ Icc (Real.log 4) (Real.log 5)) :
    (1 / 2) * Real.exp (2 * z - 25 / 2) ≤ sectionMass (fun _ => 1) (kernel z) t := by
  have hp : 4 ≤ Real.exp t := (Real.log_le_iff_le_exp (by norm_num)).mp ht.1
  have hq : Real.exp t ≤ 5 := (Real.le_log_iff_exp_le (by norm_num)).mp ht.2
  have hc : Continuous (fun x => kernel z (Real.exp t * x)) := by unfold kernel; fun_prop
  simp only [sectionMass, one_mul]
  have hs : Icc (1 / 2 : ℝ) 1 ⊆ U := Icc_subset_Icc (by norm_num) le_rfl
  refine le_trans ?_ (setIntegral_mono_set hc.integrableOn_Icc
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Eventually.of_forall fun _ => @hs _))
  refine le_trans (le_of_eq ?_) (setIntegral_mono_on
    (continuous_const (y := Real.exp (2 * z - 25 / 2)) |>.integrableOn_Icc)
    hc.integrableOn_Icc measurableSet_Icc ?_)
  · norm_num [setIntegral_const, Measure.real, Real.volume_Icc]
  · intro x hx
    have hl : 2 ≤ Real.exp t * x := by
      exact (by norm_num : (2 : ℝ) ≤ 4 * (1 / 2)).trans
        (mul_le_mul hp hx.1 (by norm_num) (Real.exp_pos _).le)
    have hu := (mul_le_of_le_one_right (Real.exp_pos _).le hx.2).trans hq
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hl hz, hl, hu]

private def factor := (Real.log 5 - Real.log 4) * (1 / 2) * Real.exp (-(25 / 2))

private theorem factor_pos : 0 < factor := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) < 5)
  unfold factor
  exact mul_pos (mul_pos (sub_pos.mpr h) (by norm_num)) (Real.exp_pos _)

private theorem denominator_lower (hz : 0 ≤ z) :
    factor * Real.exp (2 * z) ≤ gaussianMass (fun _ => 1) z := by
  have hi := kernel_integrable (g := fun _ => 1) continuous_const (fun _ _ => by simp) z
  have hs : Icc (Real.log 4) (Real.log 5) ⊆ Ioi 0 := fun t ht =>
    (Real.log_pos (by norm_num : (1 : ℝ) < 4)).trans_le ht.1
  have hn : ∀ t, 0 ≤ sectionMass (fun _ => 1) (kernel z) t :=
    fun t => integral_nonneg fun _ => mul_nonneg zero_le_one (Real.exp_pos _).le
  refine le_trans ?_ (setIntegral_mono_set hi (Eventually.of_forall hn)
    (Eventually.of_forall fun _ => @hs _))
  refine le_trans (le_of_eq ?_) (setIntegral_mono_on
    (continuous_const (y := (1 / 2) * Real.exp (2 * z - 25 / 2)) |>.integrableOn_Icc)
    (hi.mono_set hs) measurableSet_Icc (fun _ => high_scale hz))
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal
    (sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num))), smul_eq_mul,
    factor, sub_eq_add_neg (2 * z), Real.exp_add]
  ring

/-- For large positive scores the posterior square comes back up to
the prior mean. At every finite score it is strictly below that value. -/
theorem square_limit : Tendsto square atTop (𝓝 (1 / 3)) := by
  have ht := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
    (2 / (3 * factor))
  rw [mul_zero] at ht
  have h : Tendsto (fun z => 1 / 3 - square z) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun z => sub_nonneg.mpr (square_lt_prior z).le) ?_
    filter_upwards [eventually_ge_atTop 0] with z hz
    rw [square_gap]
    have hp := factor_pos
    refine (div_le_div_of_nonneg_right (endpoint_le hz)
      (mul_nonneg (by norm_num) (denominator_pos z).le)).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity)
      (show 0 < 3 * (factor * Real.exp (2 * z)) by positivity)
      (mul_le_mul_of_nonneg_left (denominator_lower hz) (by norm_num))).trans_eq ?_
    rw [Function.comp_apply, two_mul z, Real.exp_add, Real.exp_neg]
    field_simp
  have he := h.const_sub (1 / 3)
  rw [sub_zero] at he
  exact he.congr (fun z => by ring)

end Rati.SLT.LogScale
