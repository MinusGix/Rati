/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EmpiricalClock
import Rati.Learning.PredictableClock

/-! # The adaptive Fisher clock

The gap between squared score and conditional Fisher information
is itself a predictable transform of the score. For binary actions
the factor multiplying the innovation has magnitude at most one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Real
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H G : ProbePlan}
  {u v c b θ : ℝ} {n i k : ℕ} {ω : Ω}
variable {B : Weight}
open Finset
open SelfNormalized
open Occupation

def fisherRoot (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  let d := H.pick i (history X i ω)
  d / 2 / cosh (d * u)

def fisherTime (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :=
  2 + information (H.designs X ω n) u / 4

def fisherStep (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  log (H.fisherTime u X ω (i + 1)) - log (H.fisherTime u X ω i)

def fisherScore (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :=
  H.scorePath u X n ω / √(information (H.designs X ω n) u)

def varianceWeight (H : ProbePlan) (u : ℝ) : Weight :=
  fun i a => -(H.pick i a) * tanh (H.pick i a * u) / 2

def varianceTransform (H : ProbePlan) (u : ℝ) (k : ℕ) : Weight :=
  fun i a => (curvature * H.realizedValue u i a) ^ k *
    (H.varianceWeight u i a / H.realizedClock u i a)

theorem fisherRoot_sq (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    H.fisherRoot u X ω i ^ 2 = H.pick i (history X i ω) ^ 2 *
      (1 - tanh (H.pick i (history X i ω) * u) ^ 2) / 4 := by
  simp only [fisherRoot, tanh_sech, div_eq_mul_inv]
  ring

theorem Bounded.fisherRoot_le (hb : H.Bounded) (u : ℝ) (X : ℕ → Ω → Bool)
    (ω : Ω) (i : ℕ) : |H.fisherRoot u X ω i| ≤ 1 := by
  simp only [fisherRoot, abs_div, abs_of_pos (cosh_pos _), abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  rw [div_le_iff₀ (cosh_pos _), one_mul]
  exact (div_le_self (abs_nonneg _) one_le_two).trans ((hb _ _).trans (one_le_cosh _))

theorem fisherTime_eq (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) :
    H.fisherTime u X ω = SelfNormalized.clock (H.fisherRoot u X ω) := by
  funext n
  rw [fisherTime, information, sum_div, SelfNormalized.clock]
  simp only [fisherRoot_sq]
  exact congrArg (2 + ·) (Fin.sum_univ_eq_sum_range
    (fun i => H.pick i (history X i ω) ^ 2 * (1 - tanh (H.pick i (history X i ω) * u) ^ 2) / 4) n)

theorem fisherStep_eq (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) :
    H.fisherStep u X ω = SelfNormalized.logStep (H.fisherRoot u X ω) := by
  funext i
  rw [fisherStep, fisherTime_eq, SelfNormalized.logStep]

theorem fisherScore_eq (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) :
    H.fisherScore u X ω = normalized (H.innovation u X ω) (H.fisherRoot u X ω) := by
  funext n
  rw [fisherScore, normalized, innovation_sum, ← fisherTime_eq, fisherTime, add_sub_cancel_left,
    Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num [div_div_div_cancel_right₀]

theorem variance_eq (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    SelfNormalized.noise (H.innovation u X ω) (H.fisherRoot u X ω) i =
      -(H.pick i (history X i ω)) * tanh (H.pick i (history X i ω) * u) *
        H.innovation u X ω i := by
  rw [SelfNormalized.noise, fisherRoot_sq, innovation, scoreTerm]
  linear_combination H.pick i (history X i ω) ^ 2 / 4 * sign_sq (X i ω)

theorem varianceWeight_eq (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) :
    H.weightedIncrement u (H.varianceWeight u) X =
      fun ω => SelfNormalized.noise (H.innovation u X ω) (H.fisherRoot u X ω) := by
  funext ω i
  rw [variance_eq, weightedIncrement, varianceWeight, innovation]
  ring

theorem varianceTransform_eq (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (k : ℕ) :
    H.weightedIncrement u (H.varianceTransform u k) X =
      fun ω => noiseTransform curvature (H.innovation u X ω) (H.fisherRoot u X ω) k := by
  funext ω i
  rw [weightedIncrement, varianceTransform, realizedClock_eq, realizedValue_eq, noiseTransform,
    variance_eq, varianceWeight, innovation]
  ring


theorem Bounded.variance_le (hb : H.Bounded) (u : ℝ) (X : ℕ → Ω → Bool)
    (ω : Ω) (i : ℕ) : |SelfNormalized.noise (H.innovation u X ω) (H.fisherRoot u X ω) i| ≤
      |H.innovation u X ω i| := by
  rw [variance_eq, abs_mul, abs_mul, abs_neg]
  apply mul_le_of_le_one_left (abs_nonneg _)
  exact (mul_le_of_le_one_right (abs_nonneg _) (tanh_abs_le_one _)).trans (hb _ _)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_predictable_clock (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      PredictablePath (H.innovation u X ω) (H.fisherRoot u X ω) curvature := by
  have hd : LineBound P curvature
      (fun ω => SelfNormalized.noise (H.innovation u X ω) (H.fisherRoot u X ω)) := by
    rw [← varianceWeight_eq]
    exact hx.weighted_bound hb hu _
  have ht (k : ℕ) : LineBound P curvature
      (fun ω => noiseTransform curvature (H.innovation u X ω) (H.fisherRoot u X ω) k) := by
    rw [← varianceTransform_eq]
    exact hx.weighted_bound hb hu _
  have he := ae_predictable curvature_pos.ne' (hb.fisherRoot_le u X)
    (hd.dominate (hb.variance_le u X)) (fun k =>
      (ht k).dominate fun ω => noiseTransform_le (hb.variance_le u X ω) _ k)
  filter_upwards [hx.ae_normal_innovation hb hu, he] with ω hh hm hg using hm (hh hg)

end Rati.SLT.DiscountProbe.ProbePlan
