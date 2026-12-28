/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExperimentMixture
import RatiSLT.PosteriorRisk

/-!
# Posterior decisions under approximate simulation

The excess integrated squared loss of a randomized rule is exactly
the mean squared discrepancy from the posterior report. Applying this
in both directions bounds the discrepancy of two posterior reports by
the sum of their simulation errors, averaged over any prior.
-/

noncomputable section
namespace Rati.SLT.LawFamily

open Rati.Learning MeasureTheory Set Filter
open scoped Topology

variable {W A B : Type*} [MeasurableSpace W] [Fintype A] [Fintype B]
  (P : LawFamily W A) (ν : Measure W) [IsProbabilityMeasure ν] (g : W → ℝ)

/-- The posterior expectation of g under the full record law. -/
def posterior := PosteriorRisk.report ν univ g P.law

def squareLoss := PosteriorRisk.risk ν univ g P.law

def bayesLoss := P.squareLoss ν g (P.posterior ν g)

private def term (a : A) (t : ℝ) := ∫ w, P.law w a * (t - g w) ^ 2 ∂ν

variable {ν g}

omit [IsProbabilityMeasure ν] in
private theorem term_integrable
    (h : ∀ a, PosteriorRisk.Moments ν univ g (fun w => P.law w a)) (a : A) (t : ℝ) :
    Integrable (fun w => P.law w a * (t - g w) ^ 2) ν := by
  rw [← integrableOn_univ]
  exact ((h a).loss_expansion t).1

omit [IsProbabilityMeasure ν] in
private theorem loss_sum
    (h : ∀ a, PosteriorRisk.Moments ν univ g (fun w => P.law w a)) (f : A → ℝ) :
    P.squareLoss ν g f = ∑ a, P.term ν g a (f a) := by
  unfold squareLoss PosteriorRisk.risk ProbDist.expect term
  rw [setIntegral_univ, integral_finsetSum _ fun a _ => P.term_integrable h a (f a)]

private theorem term_split
    (h : ∀ a, PosteriorRisk.Moments ν univ g (fun w => P.law w a)) (a : A) (t : ℝ) :
    P.term ν g a t = P.term ν g a (P.posterior ν g a) +
      P.average ν a * (t - P.posterior ν g a) ^ 2 := by
  simpa only [term, posterior, PosteriorRisk.report, average_apply, setIntegral_univ]
    using (h a).split t

/-- The decision rule may sample a report from an arbitrary finite
channel, even one not representing any posterior. -/
theorem randomized_excess
    (h : ∀ a, PosteriorRisk.Moments ν univ g (fun w => P.law w a))
    (K : Channel A B ℝ) (f : B → ℝ) :
    (P.postprocess K).squareLoss ν g f = P.bayesLoss ν g +
      (P.average ν).expect (fun a => (K a).expect (fun b => (f b - P.posterior ν g a) ^ 2)) := by
  have hi (a b) := (P.term_integrable h a (f b)).const_mul (K a b)
  have he (w : W) : ((P.postprocess K).law w).expect (fun b => (f b - g w) ^ 2) =
      ∑ a, ∑ b, K a b * (P.law w a * (f b - g w) ^ 2) := by
    change ((P.law w).bind K.kernel).expect _ = _
    rw [ProbDist.expect_bind]
    simp only [ProbDist.expect, Finset.mul_sum, mul_left_comm (K _ _)]
  unfold bayesLoss
  rw [P.loss_sum h]
  unfold squareLoss PosteriorRisk.risk
  rw [setIntegral_univ]
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  unfold ProbDist.expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  simp_rw [integral_const_mul]
  change ∑ b, K a b * P.term ν g a (f b) = _
  simp_rw [P.term_split h a (f _), mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, (K a).sum_eq_one, one_mul, Finset.mul_sum]
  simp only [mul_left_comm (K _ _)]

/-- A measurable cost. The bounds need only hold almost everywhere under
the prior. -/
structure UnitCost (ν : Measure W) (g : W → ℝ) : Prop where
  measurable : Measurable g
  mem : ∀ᵐ w ∂ν, g w ∈ Icc (0 : ℝ) 1

private theorem integral_unit {f : W → ℝ} (h : UnitCost ν f) : Integrable f ν :=
  (integrable_const (μ := ν) (1 : ℝ)).mono' h.measurable.aestronglyMeasurable
    (h.mem.mono fun _ hw => by rw [Real.norm_of_nonneg hw.1]; exact hw.2)

theorem moments (h : UnitCost ν g) (a : A) :
    PosteriorRisk.Moments ν univ g (fun w => P.law w a) := by
  refine ⟨fun w => (P.law w).nonneg _, integrableOn_univ.mpr (P.integrable ν a), ?_, ?_⟩
  · refine integrableOn_univ.mpr (integral_unit ⟨h.measurable.mul (P.measurable a), ?_⟩)
    filter_upwards [h.mem] with w hw
    exact ⟨mul_nonneg hw.1 ((P.law w).nonneg _),
      (mul_le_of_le_one_right hw.1 ((P.law w).le_one a)).trans hw.2⟩
  · refine integrableOn_univ.mpr (integral_unit
      ⟨(h.measurable.pow_const 2).mul (P.measurable a), ?_⟩)
    filter_upwards [h.mem] with w hw
    exact ⟨mul_nonneg (sq_nonneg _) ((P.law w).nonneg _),
      (mul_le_of_le_one_right (sq_nonneg _) ((P.law w).le_one a)).trans
        (by simpa using pow_le_pow_left₀ hw.1 hw.2 2)⟩

theorem posterior_mem (h : UnitCost ν g) (a : A) : P.posterior ν g a ∈ Icc (0 : ℝ) 1 := by
  unfold posterior PosteriorRisk.report posteriorMean
  rw [setIntegral_univ, setIntegral_univ]
  have hb : 0 ≤ ∫ w, P.law w a ∂ν := integral_nonneg fun w => (P.law w).nonneg _
  refine ⟨div_nonneg (integral_nonneg_of_ae (h.mem.mono fun w hw =>
    mul_nonneg hw.1 ((P.law w).nonneg _))) hb, ?_⟩
  rcases hb.eq_or_lt with he | hp
  · rw [← he, div_zero]; exact zero_le_one
  · rw [div_le_one hp]
    refine integral_mono_ae (integrableOn_univ.mp (P.moments h a).first) (P.integrable ν a) ?_
    exact h.mem.mono fun w hw => mul_le_of_le_one_left ((P.law w).nonneg _) hw.2

private theorem loss_integrable (h : UnitCost ν g) (f : A → ℝ) :
    Integrable (fun w => (P.law w).expect (fun a => (f a - g w) ^ 2)) ν :=
  integrable_finsetSum _ fun a _ => P.term_integrable (P.moments h) a (f a)

theorem tv_integrable (Q : LawFamily W A) (ν : Measure W) [IsProbabilityMeasure ν] :
    Integrable (fun w => tvDist (P.law w) (Q.law w)) ν :=
  (integrable_const (μ := ν) (1 : ℝ)).mono' (P.measurable_tv Q).aestronglyMeasurable
    (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (tvDist_nonneg _ _)]
      exact tvDist_le_one _ _)

theorem loss_le (Q : LawFamily W A) (h : UnitCost ν g) {f : A → ℝ}
    (hf : ∀ a, f a ∈ Icc (0 : ℝ) 1) :
    P.squareLoss ν g f ≤ Q.squareLoss ν g f + ∫ w, tvDist (P.law w) (Q.law w) ∂ν := by
  unfold squareLoss PosteriorRisk.risk
  rw [setIntegral_univ, setIntegral_univ,
    ← integral_add (Q.loss_integrable h f) (P.tv_integrable Q ν)]
  refine integral_mono_ae (P.loss_integrable h f)
    ((Q.loss_integrable h f).add (P.tv_integrable Q ν)) ?_
  filter_upwards [h.mem] with w hw
  apply sub_le_iff_le_add'.mp
  refine (le_abs_self _).trans (abs_expect_sub_le_tvDist _ _ _ (fun a => sq_nonneg _) ?_)
  intro a
  have he : |f a - g w| ≤ 1 := abs_le.mpr
    ⟨by linarith only [(hf a).1, hw.2], by linarith only [(hf a).2, hw.1]⟩
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) he 2

variable (Q : LawFamily W B)

/-- The mean squared difference between the original posterior report
and the report computed on a simulated record. -/
def discrepancy (ν : Measure W) [IsProbabilityMeasure ν] (g : W → ℝ) (K : Channel A B ℝ) :=
  (P.average ν).expect fun a => (K a).expect fun b =>
    (Q.posterior ν g b - P.posterior ν g a) ^ 2

theorem discrepancy_nonneg (ν : Measure W) [IsProbabilityMeasure ν] (g : W → ℝ)
    (K : Channel A B ℝ) : 0 ≤ P.discrepancy Q ν g K :=
  Finset.sum_nonneg fun a _ => mul_nonneg ((P.average ν).nonneg a)
    (Finset.sum_nonneg fun b _ => mul_nonneg ((K a).nonneg b) (sq_nonneg _))

theorem bayes_discrepancy_le (h : UnitCost ν g) (K : Channel A B ℝ) :
    P.bayesLoss ν g + P.discrepancy Q ν g K ≤
      Q.bayesLoss ν g + ∫ w, tvDist ((P.postprocess K).law w) (Q.law w) ∂ν := by
  unfold discrepancy
  rw [← P.randomized_excess (P.moments h) K (Q.posterior ν g)]
  exact (P.postprocess K).loss_le Q h (Q.posterior_mem h)

/-- A finite-sample guarantee. Neither simulation needs to be exact.
The bound is independent of the cost and the observation alphabets. -/
theorem discrepancy_le (h : UnitCost ν g) (K : Channel A B ℝ) (L : Channel B A ℝ) :
    P.discrepancy Q ν g K + Q.discrepancy P ν g L ≤
      (∫ w, tvDist ((P.postprocess K).law w) (Q.law w) ∂ν) +
      (∫ w, tvDist ((Q.postprocess L).law w) (P.law w) ∂ν) := by
  linarith only [P.bayes_discrepancy_le Q h K, Q.bayes_discrepancy_le P h L]

variable {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  (F : ∀ n, LawFamily W (I n)) (G : ∀ n, LawFamily W (J n))
  (K : ∀ n, Channel (I n) (J n) ℝ) (L : ∀ n, Channel (J n) (I n) ℝ)

/-- Posterior transfer for varying experiments. The priors may be
continuous and the forward and reverse simulators may be randomized. -/
theorem discrepancy_tendsto (h : UnitCost ν g)
    (hk : ∀ᵐ w ∂ν, Tendsto (fun n => tvDist (((F n).law w).bind (K n).kernel)
      ((G n).law w)) atTop (𝓝 0))
    (hl : ∀ᵐ w ∂ν, Tendsto (fun n => tvDist (((G n).law w).bind (L n).kernel)
      ((F n).law w)) atTop (𝓝 0)) :
    Tendsto (fun n => (F n).discrepancy (G n) ν g (K n)) atTop (𝓝 0) := by
  have ht := (integrated_tv_tendsto (F := fun n => (F n).postprocess (K n))
    (G := G) ν hk).add (integrated_tv_tendsto (F := fun n => (G n).postprocess (L n))
    (G := F) ν hl)
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => discrepancy_nonneg _ _ _ _ _) fun n => ?_
  exact (le_add_of_nonneg_right ((G n).discrepancy_nonneg (F n) ν g (L n))).trans
    ((F n).discrepancy_le (G n) h (K n) (L n))

theorem discrepancy_ofDet [DecidableEq B] (ν : Measure W) [IsProbabilityMeasure ν]
    (g : W → ℝ) (f : A → B) :
    P.discrepancy Q ν g (Channel.ofDet f) =
      (P.average ν).expect (fun a => (Q.posterior ν g (f a) - P.posterior ν g a) ^ 2) := by
  simp only [discrepancy, Channel.ofDet, ProbDist.expect_dirac]

end Rati.SLT.LawFamily
