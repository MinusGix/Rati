/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordMoments

/-! # Identification of the mixing distribution by record laws

Two priors can be compared on the sum measure. The difference of
their densities is a bounded residual. Matching probabilities for
every prefix forces this residual to have zero record moments.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}
open LawFamily

variable {T : Type*} [MeasurableSpace T] {L : W → T} {b : W → ℝ}
variable {μ : Measure W} [IsProbabilityMeasure μ] {E : Type*}
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {V : W → E} {K : Set E}

private theorem density_unit {η ρ : Measure W} [IsFiniteMeasure ρ] (h : η ≤ ρ) :
    UnitCost ρ (fun w => (η.rnDeriv ρ w).toReal) := by
  refine ⟨(Measure.measurable_rnDeriv _ _).ennreal_toReal, ?_⟩
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with w hw
  exact ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono ENNReal.one_ne_top hw).trans_eq
    ENNReal.toReal_one⟩

def contrast (μ ν : Measure W) (w : W) :=
  (μ.rnDeriv (μ + ν) w).toReal - (ν.rnDeriv (μ + ν) w).toReal

theorem contrast_bound (μ ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ᵐ w ∂μ + ν, ‖contrast μ ν w‖ ≤ 1 :=
  (density_unit (Measure.le_add_right le_rfl : μ ≤ μ + ν)).abs_le
    (density_unit (Measure.le_add_left le_rfl : ν ≤ μ + ν))

theorem contrast_integral (hf : Integrable g (μ + ν)) :
    (∫ w, contrast μ ν w * g w ∂(μ + ν)) = (∫ w, g w ∂μ) - ∫ w, g w ∂ν := by
  have hμ : μ ≤ μ + ν := Measure.le_add_right le_rfl
  have hν : ν ≤ μ + ν := Measure.le_add_left le_rfl
  simp_rw [contrast, sub_mul]
  rw [integral_sub ((density_unit hμ).int_mul hf) ((density_unit hν).int_mul hf),
    integral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le hμ),
    integral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le hν)]

theorem contrast_moments (he : ∀ n, (M.rows n).average μ = (M.rows n).average ν) :
    M.ZeroMoments (μ + ν) (contrast μ ν) := by
  refine ⟨(density_unit (Measure.le_add_right le_rfl : μ ≤ μ + ν)).integrable.sub
    (density_unit (Measure.le_add_left le_rfl : ν ≤ μ + ν)).integrable, fun n a => ?_⟩
  have hi := ((M.rows n).integrable μ a).add_measure ((M.rows n).integrable ν a)
  rw [contrast_integral hi, ← average_apply, ← average_apply, he n, sub_self]

/-- All-measurable-event identification of the feature distribution
from the full family of finite marginal experiments. -/
theorem prior_separation (hV : Measurable V) (hK : IsCompact K)
    (hs : ∀ᵐ w ∂μ + ν, V w ∈ K) (hsep : (M.multipliers (μ + ν) V).SeparatesPoints)
    (he : ∀ n, (M.rows n).average μ = (M.rows n).average ν) :
    μ.map V = ν.map V := by
  have hh := M.contrast_moments he
  ext A hA
  let f : E → ℝ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  have hi : Integrable (f ∘ V) (μ + ν) :=
    (integrable_const (1 : ℝ)).indicator (hV hA)
  have hz := hh.orthogonal (contrast_bound μ ν) hV hK hs hsep hf hi
  have heq := contrast_integral (μ := μ) (ν := ν) (g := f ∘ V) hi
  simp only [Function.comp_apply] at heq
  rw [heq, sub_eq_zero, ← integral_map hV.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hV.aemeasurable hf.aestronglyMeasurable] at hz
  unfold f at hz
  rw [integral_indicator_one hA, integral_indicator_one hA] at hz
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp hz

/-- If every prefix probability is a measurable function of the
features, equality of feature laws suffices, without a support bound. -/
theorem equal_records_of_map {V : W → T} (hV : Measurable V)
    (hf : ∀ n (a : Row n), ∃ r, Measurable r ∧
      ∀ w, (M.rows n).law w a = r (V w))
    (he : μ.map V = ν.map V) :
    ∀ n, (M.rows n).average μ = (M.rows n).average ν := by
  intro n
  ext a
  obtain ⟨r, hr, h⟩ := hf n a
  simp_rw [average_apply, h]
  rw [← integral_map hV.aemeasurable hr.aestronglyMeasurable,
    ← integral_map hV.aemeasurable hr.aestronglyMeasurable, he]

end Rati.SLT.BinaryEvidence.HistoryModel
