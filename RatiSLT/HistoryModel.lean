/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.StreamKernel
import RatiSLT.PosteriorSimulation
import RatiSLT.CoherentStream
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # A Bayesian model of a single binary action history

Sample the parameter once, then the entire observation sequence.
A finite record may have zero probability, including under the mixture.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

/-- A measurable family of finite experiments with compatible stream laws. -/
structure HistoryModel (W : Type*) [MeasurableSpace W] where
  rows : (n : ℕ) → LawFamily W (Row n)
  stream : W → Measure Stream
  prob : ∀ w, IsProbabilityMeasure (stream w)
  hasRows : ∀ w, HasRows (stream w) (fun n => (rows n).law w)

attribute [instance] HistoryModel.prob

namespace HistoryModel

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    (ν : Measure W) [IsProbabilityMeasure ν]

theorem measurable_stream : Measurable M.stream := by
  refine ProbDist.measurable_stream_of_prefix M.stream fun n A _ => ?_
  simp_rw [fun w => (M.hasRows w).prefix n A, ProbDist.chance, ProbDist.expect]
  exact Finset.measurable_fun_sum _ fun a _ => ((M.rows n).measurable a).mul_const _

def kernel : Kernel W Stream := ⟨M.stream, M.measurable_stream⟩

instance : IsMarkovKernel M.kernel := ⟨M.prob⟩

@[simp] theorem kernel_apply (w : W) : M.kernel w = M.stream w := rfl

def joint : Measure (W × Stream) := ν ⊗ₘ M.kernel

instance : IsProbabilityMeasure (M.joint ν) := by
  unfold joint
  infer_instance

theorem fst_preserving : MeasurePreserving Prod.fst (M.joint ν) ν :=
  ⟨measurable_fst, Measure.fst_compProd _ _⟩

/-- Only the actions are observed. -/
def observations (i : ℕ) (p : W × Stream) := p.2 i

theorem measurable_observations (n : ℕ) :
    Measurable (history (observations (W := W)) n) :=
  (continuous_history n).measurable.comp measurable_snd

def records : Filtration ℕ (inferInstance : MeasurableSpace (W × Stream)) :=
  historyFiltration measurable_observations

theorem observed (n : ℕ) : Measurable[records n] (history (observations (W := W)) n) :=
  measurable_iff_comap_le.mpr le_rfl

theorem observed_stream :
    Measurable[⨆ n, records n] (Prod.snd : W × Stream → Stream) := by
  refine @Measurable.of_eval (W × Stream) ℕ (fun _ => Bool) (⨆ n, records n) _ Prod.snd fun i => ?_
  exact ((measurable_pi_apply (Fin.last i)).comp (observed (W := W) (i+1))).mono
    (le_iSup _ (i+1)) le_rfl

variable {ν} {g : W → ℝ} {n : ℕ}

theorem integrable_fst (hg : Integrable g ν) : Integrable (g ∘ Prod.fst) (M.joint ν) :=
  ((M.fst_preserving ν).integrable_comp hg.aestronglyMeasurable).mpr hg

theorem integrable_record (f : Row n → ℝ) :
    Integrable (fun p => f (history observations n p)) (M.joint ν) := by
  obtain ⟨B, hB⟩ := (finite_range fun a => ‖f a‖).bddAbove
  exact (integrable_const B).mono'
    ((measurable_of_finite f).comp (measurable_observations _)).aestronglyMeasurable
    (.of_forall fun p => hB (mem_range_self _))

omit [IsProbabilityMeasure ν] in
theorem integrable_weight (hg : Integrable g ν) (a : Row n) :
    Integrable (fun w => g w * (M.rows n).law w a) ν := by
  refine hg.mul_bdd (c := 1) ((M.rows n).measurable a).aestronglyMeasurable
    (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (((M.rows n).law w).nonneg a)]
  exact ((M.rows n).law w).le_one a


/-- Integrate a product of a parameter statistic and a prefix statistic. -/
theorem integral_record (hg : Integrable g ν) (f : Row n → ℝ) :
    (∫ p, g p.1 * f (history observations n p) ∂M.joint ν) =
      ∑ a, (∫ w, g w * (M.rows n).law w a ∂ν) * f a := by
  obtain ⟨B, hB⟩ := (finite_range fun a => ‖f a‖).bddAbove
  have hi : Integrable (fun p : W × Stream => g p.1 * f (history observations n p))
      (ν ⊗ₘ M.kernel) :=
    (M.integrable_fst hg).mul_bdd (c := B)
      (M.integrable_record f).aestronglyMeasurable (.of_forall fun p => hB (mem_range_self _))
  rw [joint, Measure.integral_compProd hi]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ fun a _ => (M.integrable_weight hg a).mul_const (f a)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  change (∫ s, g w * f (history coord n s) ∂M.stream w) = _
  rw [integral_const_mul, ← integral_map ((M.hasRows w n).measurable.aemeasurable)
    (measurable_of_finite f).aestronglyMeasurable, (M.hasRows w n).map_eq,
    ProbDist.integral_toPMF, ProbDist.expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm

theorem integral_prefix (ν : Measure W) [IsProbabilityMeasure ν] (f : Row n → ℝ) :
    (∫ p, f (history observations n p) ∂M.joint ν) =
      ∑ a, (M.rows n).average ν a * f a := by
  simpa only [one_mul, LawFamily.average_apply] using
    M.integral_record (ν := ν) (integrable_const (1 : ℝ)) f

/-- The unnormalized identity holds even on zero-probability records. -/
theorem average_mul_posterior (ν : Measure W) [IsProbabilityMeasure ν]
    (g : W → ℝ) (a : Row n) :
    (M.rows n).average ν a * (M.rows n).posterior ν g a =
      ∫ w, g w * (M.rows n).law w a ∂ν := by
  simp only [LawFamily.average_apply, LawFamily.posterior, PosteriorRisk.report,
    posteriorMean, setIntegral_univ]
  by_cases hz : (∫ w, (M.rows n).law w a ∂ν) = 0
  · have h := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun w =>
      ((M.rows n).law w).nonneg a) ((M.rows n).integrable ν a)).mp hz
    rw [hz, zero_mul]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [h] with w hw
    simp [hw]
  · exact mul_div_cancel₀ _ hz


/-- The ordinary finite Bayes formula is the conditional expectation on
the joint probability space, for any integrable target and any prior. -/
theorem posterior_condExp (hg : Integrable g ν) (n : ℕ) :
    (fun p => (M.rows n).posterior ν g (history observations n p)) =ᵐ[M.joint ν]
      (M.joint ν)[g ∘ Prod.fst | records n] := by
  let f := (M.rows n).posterior ν g
  refine ae_eq_condExp_of_forall_setIntegral_eq (records.le n) (M.integrable_fst hg)
    (fun _ _ _ => (M.integrable_record f).integrableOn) ?_
    (((measurable_of_finite f).comp (observed n)).stronglyMeasurable.aestronglyMeasurable)
  rintro _ ⟨A, hA, rfl⟩ _
  have hm := measurable_observations (W := W) n hA
  rw [← integral_indicator hm, ← integral_indicator hm]
  have he : (history observations n ⁻¹' A).indicator ((g ∘ Prod.fst : W × Stream → ℝ)) =
      (fun p => g p.1 * A.indicator (fun _ => (1 : ℝ)) (history observations n p)) := by
    funext p
    by_cases h : history observations n p ∈ A <;> simp [Set.indicator, h]
  rw [he, M.integral_record hg]
  have hf : (history observations n ⁻¹' A).indicator
      (fun p : W × Stream => f (history observations n p)) =
      (fun p => A.indicator f (history observations n p)) := by
    funext p
    by_cases h : history observations n p ∈ A <;> simp [Set.indicator, h]
  rw [hf, M.integral_prefix ν]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a ∈ A
  · simpa only [indicator_of_mem h, mul_one] using M.average_mul_posterior ν g a
  · simp [h]

end HistoryModel
end Rati.SLT.BinaryEvidence
