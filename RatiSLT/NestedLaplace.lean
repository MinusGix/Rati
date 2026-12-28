/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LaplaceShift
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two independent sources of evidence decay

An exponent gap G multiplies the information scale A by exp(L G).
For independent priors the two Laplace scales multiply, one evaluated
at A and one at L. The signal exponent must be strictly positive.
No relation between the two growing arguments is needed.
-/

noncomputable section
namespace Rati.SLT

open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal

variable {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
  {S : Set W} {μ : Measure W} {ν : Measure V} [IsFiniteMeasure ν]
  {K : W → ℝ} {G : V → ℝ} {l m p q A L : ℝ}

def nestedLoss (K : W → ℝ) (G : V → ℝ) (A L : ℝ) (w : W × V) :=
  A * Real.exp (L * G w.2) * K w.1

theorem integrable_exp_neg_ae {K : V → ℝ} (hk : Measurable K) (hn : ∀ᵐ v ∂ν, 0 ≤ K v) :
    Integrable (fun v => Real.exp (-K v)) ν := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hn] with v hv
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr hv

theorem integrable_nestedLoss (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hk : Measurable K) (hn : ∀ w ∈ S, 0 ≤ K w) (hg : Measurable G) (hA : 0 ≤ A) (L : ℝ) :
    Integrable (fun z => Real.exp (-nestedLoss K G A L z)) ((μ.restrict S).prod ν) := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  refine integrable_exp_neg_ae (by unfold nestedLoss; fun_prop) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS)] with w hw
  exact mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (hn _ hw)

private theorem outer_bounds (h : HasLLCExponentsOn ν univ G p q) (hg : Measurable G)
    (hn : ∀ v, 0 ≤ G v) {c : ℝ} (hc : 0 < c) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ L ≥ (2 : ℝ),
      a * laplaceScale p q L ≤ ∫ v, Real.exp (-c * (L * G v)) ∂ν ∧
      (∫ v, Real.exp (-c * (L * G v)) ∂ν) ≤ b * laplaceScale p q L := by
  have hh := h.mul_unit (u := fun _ => c) (fun v _ => hn v) hc hc (fun _ _ => ⟨le_rfl, le_rfl⟩)
  obtain ⟨a, ha, b, hb, ht⟩ := uniform_laplace_bounds hh MeasurableSet.univ (measure_ne_top _ _)
    (measurable_const.mul hg) (fun v _ => mul_nonneg hc.le (hn v))
  refine ⟨a, ha, b, hb, fun L hL => ?_⟩
  simpa only [laplaceIntegral, setIntegral_univ,
    show ∀ x : ℝ, -(L * (c * x)) = -c * (L * x) from fun _ => by ring] using ht L hL

/-- Uniform in L as soon as A is sufficiently large. Both priors may
be unnormalized and the speed prior may have atoms. -/
theorem nested_laplace_bounds (h : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hk : Measurable K) (hn : ∀ w ∈ S, 0 ≤ K w)
    (h' : HasLLCExponentsOn ν univ G p q) (hg : Measurable G) (ho : ∀ v, 0 ≤ G v) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ A in atTop, ∀ L ≥ (2 : ℝ),
      let M := ∫ z, Real.exp (-nestedLoss K G A L z) ∂(μ.restrict S).prod ν
      a * (laplaceScale l m A * laplaceScale p q L) ≤ M ∧
        M ≤ b * (laplaceScale l m A * laplaceScale p q L) := by
  obtain ⟨a, ha, b, hb, ht⟩ := uniform_laplace_bounds h hS hμ hk hn
  obtain ⟨c, hc, _, _, h₁⟩ := outer_bounds h' hg ho (by positivity : 0 < 3*l/2)
  obtain ⟨_, _, d, hd, h₂⟩ := outer_bounds h' hg ho (by positivity : 0 < l/2)
  refine ⟨a*c, by positivity, b*d, by positivity, ?_⟩
  filter_upwards [laplaceScale_shift (m := m) hl, eventually_ge_atTop 2] with A hs hA
  intro L hL M
  have hA' : 0 < A := by linarith
  have hL' : 0 < L := by linarith
  have hp := laplaceScale_pos (lam := l) (theta := m) (by linarith : 1 < A)
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  let H (v : V) := laplaceIntegral μ S K (A * Real.exp (L * G v))
  have hi := integrable_nestedLoss (ν := ν) hS hμ hk hn hg hA'.le L
  have hI : Integrable H ν := hi.integral_prod_right
  have he : M = ∫ v, H v ∂ν := integral_prod_symm _ hi
  have hx (r : ℝ) (hr : 0 < r) :
      Integrable (fun v => Real.exp (-r * (L * G v))) ν := by
    simp only [neg_mul]
    refine integrable_exp_neg_ae (by fun_prop) (Eventually.of_forall fun v => ?_)
    exact mul_nonneg hr.le (mul_nonneg hL'.le (ho v))
  have hu (v : V) := ht _ (hA.trans (le_mul_of_one_le_right hA'.le
    (Real.one_le_exp (mul_nonneg hL'.le (ho v)))))
  have hw (v : V) := hs _ (mul_nonneg hL'.le (ho v))
  rw [he]
  constructor
  · rw [show a*c * (laplaceScale l m A * laplaceScale p q L) =
        a * laplaceScale l m A * (c * laplaceScale p q L) by ring]
    refine (mul_le_mul_of_nonneg_left (h₁ L hL).1 (mul_pos ha hp).le).trans ?_
    rw [← integral_const_mul]
    refine integral_mono ((hx _ (by positivity)).const_mul _) hI fun v => ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hw v).1 ha.le).trans (hu v).1
  · rw [show b*d * (laplaceScale l m A * laplaceScale p q L) =
        b * laplaceScale l m A * (d * laplaceScale p q L) by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₂ L hL).2 (mul_pos hb hp).le)
    rw [← integral_const_mul]
    refine integral_mono hI ((hx _ (by positivity)).const_mul _) fun v => ?_
    rw [mul_assoc]
    exact (hu v).2.trans (mul_le_mul_of_nonneg_left (hw v).2 hb.le)

/-- A positive exponential weight on the gap is absorbed by the
decrease of the inner Laplace integral. -/
def tiltedKernel (K : W → ℝ) (G : V → ℝ) (l A L : ℝ) (w : W × V) :=
  Real.exp (l / 4 * (L * G w.2) - nestedLoss K G A L w)

theorem integrable_tiltedKernel {D : ℝ} (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hk : Measurable K) (hn : ∀ w ∈ S, 0 ≤ K w) (hg : Measurable G)
    (hb : ∀ᵐ v ∂ν, G v ≤ D) (hl : 0 ≤ l) (hA : 0 ≤ A) (hL : 0 ≤ L) :
    Integrable (tiltedKernel K G l A L) ((μ.restrict S).prod ν) := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  refine (integrable_const (Real.exp (l/4 * (L * D)))).mono'
    (by unfold tiltedKernel nestedLoss; fun_prop) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS),
    Measure.quasiMeasurePreserving_snd.ae hb] with w hw hb'
  rw [tiltedKernel, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  refine (sub_le_self _ (mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (hn _ hw))).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb' hL) (by positivity)

/-- The upper estimate remains valid after tilting the outer variable. -/
theorem nested_tilt_upper (h : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hk : Measurable K) (hn : ∀ w ∈ S, 0 ≤ K w)
    (h' : HasLLCExponentsOn ν univ G p q) (hg : Measurable G) (ho : ∀ v, 0 ≤ G v)
    {D : ℝ} (hb : ∀ᵐ v ∂ν, G v ≤ D) :
    ∃ b > (0 : ℝ), ∀ᶠ A in atTop, ∀ L ≥ (2 : ℝ),
      (∫ z, tiltedKernel K G l A L z ∂(μ.restrict S).prod ν) ≤
        b * (laplaceScale l m A * laplaceScale p q L) := by
  obtain ⟨_, _, b, hB, ht⟩ := uniform_laplace_bounds h hS hμ hk hn
  obtain ⟨_, _, d, hd, hu⟩ := outer_bounds h' hg ho (by positivity : 0 < l/4)
  refine ⟨b*d, by positivity, ?_⟩
  filter_upwards [laplaceScale_shift (m := m) hl, eventually_ge_atTop 2] with A hs hA
  intro L hL
  have hA' : 0 < A := by linarith
  have hL' : 0 < L := by linarith
  have hp := laplaceScale_pos (lam := l) (theta := m) (by linarith : 1 < A)
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  have hi := integrable_tiltedKernel hS hμ hk hn hg hb hl.le hA'.le hL'.le
  have hx : Integrable (fun v => Real.exp (-(l/4) * (L * G v))) ν := by
    simp only [neg_mul]
    exact integrable_exp_neg_ae (by fun_prop) (Eventually.of_forall fun v =>
      mul_nonneg (by positivity) (mul_nonneg hL'.le (ho v)))
  rw [integral_prod_symm _ hi, show b*d * (laplaceScale l m A * laplaceScale p q L) =
    b * laplaceScale l m A * (d * laplaceScale p q L) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu L hL).2 (mul_pos hB hp).le)
  rw [← integral_const_mul]
  refine integral_mono hi.integral_prod_right (hx.const_mul _) fun v => ?_
  have hs' := mul_nonneg hL'.le (ho v)
  have he := (ht _ (hA.trans (le_mul_of_one_le_right hA'.le
    (Real.one_le_exp hs')))).2.trans (mul_le_mul_of_nonneg_left (hs _ hs').2 hB.le)
  simp only [tiltedKernel, sub_eq_add_neg, Real.exp_add, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc b, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

end Rati.SLT
