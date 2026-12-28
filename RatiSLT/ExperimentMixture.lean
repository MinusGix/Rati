/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TwoPointLoss
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A finite experiment with an unobserved nuisance parameter

Average the full record law once, allowing arbitrary dependence among
the observations after marginalization. Total variation is convex in
the two laws, even for a continuous mixing distribution.
-/

noncomputable section
namespace Rati.SLT

open Rati.Learning MeasureTheory Filter
open scoped Topology

/-- A family of finite laws indexed by a measurable parameter. -/
structure LawFamily (T A : Type*) [MeasurableSpace T] [Fintype A] where
  law : T → ProbDist A ℝ
  measurable : ∀ a, Measurable fun t => law t a

namespace LawFamily

variable {T A B : Type*} [MeasurableSpace T] [Fintype A] [Fintype B]
  (P Q : LawFamily T A) (μ : Measure T) [IsProbabilityMeasure μ]

theorem integrable (a : A) : Integrable (fun t => P.law t a) μ :=
  (integrable_const (μ := μ) (1 : ℝ)).mono' (P.measurable a).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg ((P.law t).nonneg a)]
      exact (P.law t).le_one a)

def average : ProbDist A ℝ where
  prob a := ∫ t, P.law t a ∂μ
  nonneg a := integral_nonneg fun t => (P.law t).nonneg a
  sum_eq_one := by
    rw [← integral_finsetSum _ (fun a _ => P.integrable μ a)]
    simp [ProbDist.sum_eq_one]

theorem average_apply (a : A) : P.average μ a = ∫ t, P.law t a ∂μ := rfl

theorem average_expect (f : A → ℝ) :
    (P.average μ).expect f = ∫ t, (P.law t).expect f ∂μ := by
  simp only [ProbDist.expect, average_apply, ← integral_mul_const]
  exact (integral_finsetSum _ fun a _ => (P.integrable μ a).mul_const (f a)).symm

/-- Garbling does not observe the nuisance parameter. -/
def postprocess (K : Channel A B ℝ) : LawFamily T B where
  law t := (P.law t).bind K.kernel
  measurable b := by
    simp only [ProbDist.bind_apply]
    exact Finset.measurable_fun_sum _ fun a _ => (P.measurable a).mul_const _

theorem average_postprocess (K : Channel A B ℝ) :
    (P.postprocess K).average μ = (P.average μ).bind K.kernel := by
  ext b
  exact (P.average_expect μ (fun a => K a b)).symm

theorem measurable_tv : Measurable (fun t => tvDist (P.law t) (Q.law t)) := by
  unfold tvDist
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun a _ => ?_)
  exact continuous_abs.measurable.comp ((P.measurable a).sub (Q.measurable a))

theorem average_tv :
    tvDist (P.average μ) (Q.average μ) ≤ ∫ t, tvDist (P.law t) (Q.law t) ∂μ := by
  unfold tvDist
  rw [integral_const_mul, integral_finsetSum _ (f := fun a t => |P.law t a - Q.law t a|)
    (fun a _ => ((P.integrable μ a).sub (Q.integrable μ a)).abs)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  rw [average_apply, average_apply, ← integral_sub (P.integrable μ a) (Q.integrable μ a)]
  exact abs_integral_le_integral_abs

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] {F G : ∀ n, LawFamily T (I n)}

theorem integrated_tv_tendsto
    (h : ∀ᵐ t ∂μ, Tendsto (fun n => tvDist ((F n).law t) ((G n).law t)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, tvDist ((F n).law t) ((G n).law t) ∂μ) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n t => tvDist ((F n).law t) ((G n).law t))
    (f := fun _ => 0) (fun _ => (1 : ℝ))
    (fun n => ((F n).measurable_tv (G n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (tvDist_nonneg _ _)]
      exact tvDist_le_one _ _) h
  rw [integral_zero] at ht
  exact ht

theorem average_tv_tendsto
    (h : ∀ᵐ t ∂μ, Tendsto (fun n => tvDist ((F n).law t) ((G n).law t)) atTop (𝓝 0)) :
    Tendsto (fun n => tvDist ((F n).average μ) ((G n).average μ)) atTop (𝓝 0) := by
  have ht := integrated_tv_tendsto (F := F) (G := G) μ h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => tvDist_nonneg _ _) (fun _ => average_tv _ _ μ)

/-- For a bounded test, pointwise convergence almost everywhere over
the nuisance parameter implies convergence on the mixed experiment. -/
theorem average_test {f : ∀ n, I n → ℝ} {c : ℝ}
    (hf : ∀ n a, f n a ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ᵐ t ∂μ, Tendsto (fun n => ((F n).law t).expect (f n)) atTop (𝓝 c)) :
    Tendsto (fun n => ((F n).average μ).expect (f n)) atTop (𝓝 c) := by
  simp_rw [average_expect]
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n t => ((F n).law t).expect (f n)) (f := fun _ => c) (fun _ => (1 : ℝ))
    (fun n => (Finset.measurable_fun_sum _ fun a _ =>
      ((F n).measurable a).mul_const (f n a)).aestronglyMeasurable)
    (integrable_const _)
  simp only [integral_const, probReal_univ, one_smul] at ht
  refine ht (fun n => Eventually.of_forall fun t => ?_) h
  have hl := ((F n).law t).expect_mono (fun a => (hf n a).1)
  have hu := ((F n).law t).expect_mono (fun a => (hf n a).2)
  rw [ProbDist.expect_const] at hl hu
  rw [Real.norm_of_nonneg hl]
  exact hu

end LawFamily

/-- Total variation from a deterministic target is the error
probability of the rule producing the label. -/
theorem tv_error {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (p : ProbDist A ℝ) (f : A → B) (b : B) :
    tvDist (p.bind (Channel.ofDet f).kernel) (ProbDist.dirac b) =
      p.expect (fun a => if f a = b then 0 else 1) := by
  let q := p.bind (Channel.ofDet f).kernel
  have hm : ∑ y, min (q y) (ProbDist.dirac b y) = q b := by
    rw [Finset.sum_eq_single b]
    · simp [min_eq_left (q.le_one b)]
    · intro y _ h
      simp [h, min_eq_right (q.nonneg y)]
    · simp
  rw [sum_min_eq_one_sub_tvDist] at hm
  have he : p.expect (fun a => if f a = b then 0 else 1) = 1 - q b := by
    have he' (a : A) : (if f a = b then (0 : ℝ) else 1) =
        1 - Channel.ofDet (R := ℝ) f a b := by
      by_cases h : f a = b <;> simp [h, Ne.symm, Channel.ofDet_apply]
    simp_rw [he']
    rw [ProbDist.expect_sub, ProbDist.expect_const]
    rfl
  rw [he]
  change tvDist q (ProbDist.dirac b) = _
  linarith only [hm]

end Rati.SLT
