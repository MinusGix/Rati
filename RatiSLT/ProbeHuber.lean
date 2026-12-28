/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SupportedPath
import Rati.Learning.HuberCount

/-! # Little information is spent close to a single score threshold

Using the Huber slope as a predictable multiplier preserves the fair
law and can only reduce the clock. The resulting bound holds uniformly
over the threshold, including thresholds fitted on the same data.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Huber Real Occupation
variable {f : ℝ → ℝ} {a b : ℝ}

def rawStep (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  H.pick i (history X i ω) * sign (X i ω)

theorem rawStep_sq (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    H.infoStep X ω i = H.rawStep X ω i ^ 2 := by
  rw [infoStep, rawStep, mul_pow, sign_sq, mul_one]

theorem info_mass (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    mass (H.infoStep X ω) n = H.timePath X n ω - 2 := by
  induction n with
  | zero => simp [mass, timePath, clock, info, strength]
  | succ n ih => rw [mass_succ, ih, time_succ, infoStep]; ring

def huber (H : ProbePlan) (a : ℝ) (f : ℝ → ℝ) : ProbePlan where
  pick i b :=
    slope (f (H.clock i b)) (H.residual 0 i b - a * √(H.clock i b)) * H.pick i b

theorem huber_le (H : ProbePlan) (a : ℝ) (f : ℝ → ℝ) (b : Row n) :
    |(H.huber a f).pick n b| ≤ |H.pick n b| := by
  simp only [huber, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (slope_le _ _)

theorem huber_time (H : ProbePlan) (a : ℝ) (f : ℝ → ℝ) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    (H.huber a f).timePath X n ω ≤ H.timePath X n ω := by
  induction n with
  | zero => simp [timePath, clock, info, strength]
  | succ n ih =>
    rw [time_succ, time_succ]
    exact add_le_add ih (sq_le_sq.mpr (huber_le _ _ _ _))

theorem huber_path (H : ProbePlan) (a : ℝ) (X : ℕ → Ω → Bool) (ω : Ω)
    (hp : ∀ t ≥ 2, 0 < f t) (hm : MonotoneOn f (Ici 2)) :
    Huber.Path a (fun i => H.scorePath 0 X i ω) (fun i => √(H.timePath X i ω))
      (fun i => f (H.timePath X i ω)) (fun i => (H.huber a f).scorePath 0 X i ω)
      (H.rawStep X ω) := by
  refine ⟨fun _ _ hi => sqrt_le_sqrt (H.time_mono X ω hi), fun i => hp _ (H.time_ge X i ω),
    fun i j hi => hm (H.time_ge X i ω) (H.time_ge X j ω) (H.time_mono X ω hi),
    fun i => ?_, fun i => ?_⟩
  · rw [score_succ, scoreTerm, mul_zero, tanh_zero, sub_zero, rawStep]
  rw [score_succ, scoreTerm, mul_zero, tanh_zero, sub_zero, rawStep]
  simp only [huber, timePath, scorePath, mul_assoc]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_gridPath (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      GridPath (fun i => H.scorePath 0 X i ω) (fun i => H.timePath X i ω)
        (H.infoStep X ω) (H.rawStep X ω)
        (fun a i => (H.huber a Huber.width).scorePath 0 X i ω) := by
  have hh := HasLineBound.ae_grid (M := fun k m => (H.huber (center k m) Huber.width).scorePath 0 X)
    (fun k m => (hx.null_plan _).line_bound.larger_clock (H.huber_time _ _ X)) (H.time_ge X)
  have he := hx.line_bound.ae_bound (H.time_ge X) (by norm_num : (2 : ℝ) < 3)
  filter_upwards [he, hh] with ω he' hh' ht
  obtain ⟨C, _, hC⟩ := he'
  refine ⟨fun i => H.time_ge X i ω, H.time_mono X ω, ht, H.info_mass X ω, H.rawStep_sq X ω,
    fun i => ?_, ?_, fun a => ?_, fun b => H.huber_path b X ω (fun _ hu => Huber.width_pos hu)
      Huber.width_mono, ⟨C, hC⟩, hh'⟩
  · rw [← sq_le_one_iff_abs_le_one, ← rawStep_sq]
    exact hb.step _
  · simp [scorePath, residual, score]
  simp [scorePath, residual, score]

theorem Follows.ae_thin (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      UniformRare (H.infoStep X ω) (fun a i =>
        |(|H.standardized X i ω|) - a| ≤ 1 / (4 * Huber.scale (H.timePath X i ω))) := by
  filter_upwards [hx.ae_supported hb, hx.ae_gridPath hb] with ω hs hg ht
  simp_rw [standardized_eq]
  exact (hg ht).abs_uniform (hs ht).info_weights.toWeights

end Rati.SLT.DiscountProbe.ProbePlan
