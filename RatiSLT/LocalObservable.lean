/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalLimit

/-! # Local reports with integrable singularities

An integrable envelope after multiplying by a Gaussian and a quartic
suffices for the same first-order error bound on unnormalized moments.
The report can be unbounded near the true parameter.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {M z u : ℝ}
  {g : ℝ → ℝ} {D : Design} {α : Type*} {L : Filter α} {n : α → ℕ} {w : α → ℝ}

def testWeight (M u : ℝ) :=
  (1 + (u ^ 2 + u ^ 4)) * LogScale.envelope (curvature / 2) M u

structure Observable (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  integrable (M : ℝ) : Integrable (fun u => |g u| * testWeight M u)

theorem continuous_testWeight (M : ℝ) : Continuous (testWeight M) := by
  unfold testWeight LogScale.envelope
  fun_prop

theorem testWeight_pos (M u : ℝ) : 0 < testWeight M u := by
  unfold testWeight LogScale.envelope
  positivity

theorem testWeight_integrable (M : ℝ) (k : ℕ) :
    Integrable (fun u => u ^ k * testWeight M u) := by
  refine ((envelope_power M k).add
    ((envelope_power M (k + 2)).add (envelope_power M (k + 4)))).congr ?_
  filter_upwards with u
  simp only [testWeight, Pi.add_apply, pow_add]
  ring

namespace Observable

variable (h : Observable g)
include h

omit h in
theorem kernel_dom (hz : |z| ≤ M) (u : ℝ) :
    ‖g u * LogScale.kernel z u‖ ≤ |g u| * testWeight M u := by
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ((kernel_envelope hz u).trans ?_) (abs_nonneg _)
  exact le_mul_of_one_le_left (by unfold LogScale.envelope; positivity)
    (le_add_of_nonneg_right (by positivity))

theorem kernel (hz : |z| ≤ M) : Integrable fun u => g u * LogScale.kernel z u :=
  (h.integrable M).mono' (h.measurable.mul (LogScale.continuous_kernel _).measurable
    |>.aestronglyMeasurable) (ae_of_all _ (kernel_dom (g := g) hz))

theorem integral_error {w : ℝ → ℝ} {T : ℝ} (hz : |z| ≤ M) (ht : 0 < T)
    (hw : Measurable w)
    (hb : ∀ u, T * |w u - LogScale.kernel z u| ≤ testWeight M u) :
    |(∫ u, g u * w u) - mass z * ∫ u, g u ∂gaussianReal z 1| ≤
      (∫ u, |g u| * testWeight M u) / T := by
  let A := fun u => g u * (w u - LogScale.kernel z u)
  have he (u : ℝ) : ‖A u‖ ≤ |g u| * testWeight M u / T := by
    rw [Real.norm_eq_abs]
    unfold A
    rw [abs_mul, le_div_iff₀ ht, mul_assoc, mul_comm _ T]
    exact mul_le_mul_of_nonneg_left (hb u) (abs_nonneg _)
  have hi := (h.integrable M).div_const T
  have hj : Integrable A := hi.mono' (h.measurable.mul
    (hw.sub (LogScale.continuous_kernel _).measurable)).aestronglyMeasurable
      (ae_of_all _ he)
  have hk := h.kernel hz
  have hl : Integrable (fun u => g u * w u) := by
    refine (hj.add hk).congr (ae_of_all _ fun u => ?_)
    simp only [A, Pi.add_apply, mul_sub, sub_add_cancel]
  rw [← kernel_integral_eq, ← integral_sub hl hk, ← integral_div]
  simp_rw [← mul_sub]
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hi (ae_of_all _ he)

theorem moment_error (hd : ∀ i, |d i| ≤ 1) (ht : 2 ≤ strength d) (hz : |z| ≤ M) :
    |moment d z g - mass z * ∫ u, g u ∂gaussianReal z 1| ≤
      (∫ u, |g u| * testWeight M u) / time d := by
  apply h.integral_error hz (time_pos d) (measurable_weight d z)
  intro u
  refine (weight_error hd ht hz u).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (by unfold LogScale.envelope; positivity)

theorem continuous : Continuous (fun z => ∫ u, g u ∂gaussianReal z 1) := by
  have hh : Continuous fun y => ∫ u, g u * LogScale.kernel y u := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    let M := |z| + 1
    refine continuousAt_of_dominated (F := fun y u => g u * LogScale.kernel y u)
      ?_ ?_ (h.integrable M) ?_
    · exact Eventually.of_forall fun y =>
        (h.measurable.mul (LogScale.continuous_kernel y).measurable).aestronglyMeasurable
    · filter_upwards [(continuous_abs.tendsto z).eventually
        (ge_mem_nhds (show |z| < M from lt_add_one _))] with y hy
      exact ae_of_all _ (kernel_dom (g := g) hy)
    filter_upwards with u
    unfold LogScale.kernel
    fun_prop
  refine (hh.div continuous_mass (fun y => (mass_pos y).ne')).congr fun y => ?_
  rw [Pi.div_apply, kernel_integral_eq, mul_div_cancel_left₀ _ (mass_pos _).ne']

theorem limit (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop) (hz : Tendsto w L (𝓝 z)) :
    Tendsto (fun i => report (D (n i)) (w i) g) L (𝓝 (∫ u, g u ∂gaussianReal z 1)) := by
  let M := |z| + 1
  have he : Tendsto (fun i =>
      moment (D (n i)) (w i) g - mass (w i) * ∫ u, g u ∂gaussianReal (w i) 1) L (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds
      (x := ∫ u, |g u| * testWeight M u)).div_atTop (time_top ht))
    filter_upwards [ht.eventually (eventually_ge_atTop 2),
      hz.abs.eventually (ge_mem_nhds (show |z| < M from lt_add_one _))] with i hi hw
    exact h.moment_error (hd _) hi hw
  have hh := he.add (((continuous_mass.tendsto z).comp hz).mul ((h.continuous.tendsto z).comp hz))
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at hh
  have hu := hh.div (evidence_tendsto hd ht hz) (mass_pos _).ne'
  rwa [mul_div_cancel_left₀ _ (mass_pos _).ne'] at hu

end Observable


/-- A local L¹ condition and polynomial growth outside [-1,1] suffice. -/
theorem Observable.of_polynomial (hg : Measurable g)
    (hi : IntegrableOn g (Icc (-1 : ℝ) 1))
    (k : ℕ) {C : ℝ} (hb : ∀ u, 1 < |u| → |g u| ≤ C * |u| ^ k) : Observable g := by
  refine ⟨hg, fun M => ?_⟩
  have hl : IntegrableOn (fun u => |g u|) (Icc (-1 : ℝ) 1) :=
    (show Integrable _ _ from hi).abs
  have hj := hl.mul_continuousOn (continuous_testWeight M).continuousOn isCompact_Icc
  have ht : IntegrableOn (fun u => |g u| * testWeight M u) (Icc (-1 : ℝ) 1)ᶜ := by
    have he := (testWeight_integrable M k).abs.const_mul C
    refine he.integrableOn.mono'
      ((hg.abs.mul (continuous_testWeight M).measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with u hu
    have hu' : 1 < |u| := lt_of_not_ge fun h => hu (abs_le.mp h)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (testWeight_pos _ _).le),
      abs_mul, abs_pow, abs_of_pos (testWeight_pos M u), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb u hu') (testWeight_pos M u).le
  have hu := hj.union ht
  rwa [union_compl_self, integrableOn_univ] at hu

theorem log_observable : Observable Real.log := by
  refine Observable.of_polynomial Real.measurable_log
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      intervalIntegral.intervalIntegrable_log') 1 (C := 1) fun u hu => ?_
  rw [one_mul, pow_one, ← Real.log_abs, abs_of_nonneg (Real.log_nonneg hu.le)]
  exact Real.log_le_self (abs_nonneg _)

end Rati.SLT.DiscountProbe.Local
