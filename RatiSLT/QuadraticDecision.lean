/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ConditionalLawLimit
import RatiSLT.PosteriorSimulation

/-! # Quadratic decisions with a measurable unit target

All bounds are almost sure. The information defining a decision can
come from either a parameter label or an entire observation stream.
-/

noncomputable section
namespace Rati.SLT.LawFamily

open MeasureTheory Set Filter
open scoped Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {g b c u v : Ω → ℝ}

def mse (μ : Measure Ω) (g b : Ω → ℝ) := ∫ x, (g x - b x) ^ 2 ∂μ

theorem mse_nonneg (μ : Measure Ω) (g b : Ω → ℝ) : 0 ≤ mse μ g b :=
  integral_nonneg fun _ => sq_nonneg _

theorem UnitCost.abs_le (hg : UnitCost μ g) (hb : UnitCost μ b) :
    ∀ᵐ x ∂μ, ‖g x - b x‖ ≤ 1 := by
  filter_upwards [hg.mem, hb.mem] with x hx hy
  rw [Real.norm_eq_abs, _root_.abs_le]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

variable [IsFiniteMeasure μ]

theorem UnitCost.integrable (hg : UnitCost μ g) : Integrable g μ :=
  (integrable_const (μ := μ) (1 : ℝ)).mono' hg.measurable.aestronglyMeasurable
    (hg.mem.mono fun _ h => by rw [Real.norm_of_nonneg h.1]; exact h.2)

omit [IsFiniteMeasure μ] in
theorem UnitCost.int_mul (hg : UnitCost μ g) {f : Ω → ℝ}
    (hf : Integrable f μ) : Integrable (fun x => g x * f x) μ :=
  hf.bdd_mul hg.measurable.aestronglyMeasurable (hg.mem.mono fun _ h =>
    (Real.norm_of_nonneg h.1).le.trans h.2)

omit [IsFiniteMeasure μ] in
theorem UnitCost.int_mul_diff (hg : UnitCost μ g) (hb : UnitCost μ b) {f : Ω → ℝ}
    (hf : Integrable f μ) : Integrable (fun x => (g x - b x) * f x) μ :=
  hf.bdd_mul (hg.measurable.sub hb.measurable).aestronglyMeasurable (hg.abs_le hb)

theorem UnitCost.int_sq_diff (hg : UnitCost μ g) (hb : UnitCost μ b) :
    Integrable (fun x => (g x - b x) ^ 2) μ := by
  simp only [sq]
  exact hg.int_mul_diff hb (hg.integrable.sub hb.integrable)

theorem UnitCost.mse_zero (hg : UnitCost μ g) (hb : UnitCost μ b) :
    mse μ g b = 0 ↔ g =ᵐ[μ] b := by
  rw [mse, integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => sq_nonneg _) (hg.int_sq_diff hb)]
  simp only [EventuallyEq, Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero]

theorem UnitCost.conditional (hg : UnitCost μ g) (hm : m ≤ m₀) :
    UnitCost μ (μ[g | m]) := by
  refine ⟨(stronglyMeasurable_condExp.mono hm).measurable, ?_⟩
  have hl := condExp_nonneg (m := m) (f := g) (hg.mem.mono fun _ h => h.1)
  have hu := condExp_mono (m := m) hg.integrable (integrable_const (1 : ℝ))
    (hg.mem.mono fun _ h => h.2)
  rw [condExp_const hm] at hu
  exact hl.and hu

/-- A bounded observable discrepancy is orthogonal to the posterior error. -/
theorem UnitCost.project (hg : UnitCost μ g) (hm : m ≤ m₀)
    (hu : UnitCost μ u) (hv : UnitCost μ v)
    (hf : AEStronglyMeasurable[m] (u - v) μ) :
    (∫ x, (u x - v x) * g x ∂μ) = ∫ x, (u x - v x) * μ[g | m] x ∂μ := by
  have h := condExp_mul_of_aestronglyMeasurable_left hf
    (hu.int_mul_diff hv hg.integrable) hg.integrable
  exact (integral_condExp hm).symm.trans (integral_congr_ae h)

theorem UnitCost.orthogonal (hg : UnitCost μ g) (hm : m ≤ m₀)
    (hu : UnitCost μ u) (hv : UnitCost μ v)
    (hf : AEStronglyMeasurable[m] (u - v) μ) :
    (∫ x, (u x - v x) * (g x - μ[g | m] x) ∂μ) = 0 := by
  simp_rw [mul_sub]
  rw [integral_sub (hu.int_mul_diff hv hg.integrable)
    (hu.int_mul_diff hv integrable_condExp), hg.project hm hu hv hf, sub_self]

theorem UnitCost.mse_split (hg : UnitCost μ g) (hm : m ≤ m₀)
    (hb : UnitCost μ b) (hf : AEStronglyMeasurable[m] b μ) :
    mse μ g b = mse μ g (μ[g | m]) + mse μ (μ[g | m]) b := by
  let v := μ[g | m]
  have hv := hg.conditional hm
  have he (x : Ω) : (g x - b x) ^ 2 =
      (g x - v x) ^ 2 + (v x - b x) ^ 2 + 2 * ((v x - b x) * (g x - v x)) := by ring
  unfold mse
  simp_rw [he, v]
  rw [integral_add _ _,
    integral_add (hg.int_sq_diff hv) (hv.int_sq_diff hb), integral_const_mul,
    hg.orthogonal hm hv hb (stronglyMeasurable_condExp.aestronglyMeasurable.sub hf)]
  · ring
  · exact (hg.int_sq_diff hv).add (hv.int_sq_diff hb)
  · exact (hv.int_mul_diff hb (hg.integrable.sub hv.integrable)).const_mul 2

omit [IsFiniteMeasure μ]
theorem UnitCost.half (μ : Measure Ω) : UnitCost μ (fun _ => 1 / 2) :=
  ⟨measurable_const, .of_forall fun _ => ⟨by norm_num, by norm_num⟩⟩

/-- A single bounded test lower bounds the squared error.
The factor four uses the midpoint of the unit interval. -/
theorem UnitCost.test_bound [IsProbabilityMeasure μ]
    (hg : UnitCost μ g) (hb : UnitCost μ b) (hu : UnitCost μ u) :
    4 * (∫ x, (u x - 1 / 2) * (g x - b x) ∂μ) ^ 2 ≤ mse μ g b := by
  let t := ∫ x, (u x - 1 / 2) * (g x - b x) ∂μ
  have hi : Integrable (fun x => 8 * t * ((u x - 1 / 2) * (g x - b x))) μ :=
    (hu.int_mul_diff (.half μ) (hg.integrable.sub hb.integrable)).const_mul _
  have ha : (∫ x, 8 * t * ((u x - 1 / 2) * (g x - b x)) - 4 * t ^ 2 ∂μ) ≤ mse μ g b := by
    refine integral_mono_ae (hi.sub (integrable_const _)) (hg.int_sq_diff hb) ?_
    filter_upwards [hu.mem] with x hx
    nlinarith only [sq_nonneg (g x - b x - 4 * t * (u x - 1 / 2)),
      mul_nonneg (sq_nonneg t) (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
  rw [integral_sub hi (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at ha
  change 8 * t * t - 4 * t ^ 2 ≤ _ at ha
  change 4 * t ^ 2 ≤ _
  linarith

/-- Value of information relative to any available report. The observable
test need not itself be an estimator of the target. -/
theorem UnitCost.gain [IsProbabilityMeasure μ] (hg : UnitCost μ g) (hm : m ≤ m₀)
    (hb : UnitCost μ b) (hf : AEStronglyMeasurable[m] b μ)
    (hu : UnitCost μ u) (hs : AEStronglyMeasurable[m] u μ) :
    mse μ g (μ[g | m]) + 4 * (∫ x, (u x - 1 / 2) * (g x - b x) ∂μ) ^ 2 ≤
      mse μ g b := by
  rw [hg.mse_split hm hb hf]
  apply add_le_add_right
  have he : (∫ x, (u x - 1 / 2) * (g x - b x) ∂μ) =
      ∫ x, (u x - 1 / 2) * (μ[g | m] x - b x) ∂μ := by
    simp_rw [mul_sub]
    have hc := UnitCost.half μ
    rw [integral_sub (hu.int_mul_diff hc hg.integrable) (hu.int_mul_diff hc hb.integrable),
      integral_sub (hu.int_mul_diff hc integrable_condExp) (hu.int_mul_diff hc hb.integrable),
      hg.project hm hu hc (hs.sub aestronglyMeasurable_const)]
  rw [he]
  exact (hg.conditional hm).test_bound hb hu

end Rati.SLT.LawFamily
