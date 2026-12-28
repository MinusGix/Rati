/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbePath
import RatiSLT.ProbeBet
import RatiSLT.ProbeBlock
import Rati.Learning.ClockCancellation

/-! # Predictable transforms of the fair adaptive score

Reweight each probe by a power of the current standardized score
and the reciprocal square root of current information. This is
another predictable plan under the same null law.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation Real
variable {k : ℕ}

def jump (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  H.pick i (history X i ω) * sign (X i ω) / √(H.timePath X i ω)

def logStep (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  log (H.timePath X (i + 1) ω) - log (H.timePath X i ω)

def scoreTransform (H : ProbePlan) (k : ℕ) : ProbePlan where
  pick i a := (H.residual 0 i a / √(H.clock i a)) ^ k * H.pick i a / √(H.clock i a)

theorem standardized_eq (H : ProbePlan) (X : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) :
    H.standardized X i ω = H.scorePath 0 X i ω / √(H.timePath X i ω) := rfl

theorem jump_sq (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    H.timePath X i ω * H.jump X ω i ^ 2 = H.pick i (history X i ω) ^ 2 := by
  have hp := zero_lt_two.trans_le (H.time_ge X i ω)
  rw [jump, div_pow, mul_pow, sign_sq, mul_one, sq_sqrt hp.le, mul_div_cancel₀ _ hp.ne']

theorem time_step (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    H.timePath X (i + 1) ω = H.timePath X i ω * (1 + H.jump X ω i ^ 2) := by
  rw [mul_add, mul_one, jump_sq, time_succ]

theorem normalized_step (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    H.standardized X (i + 1) ω * factor (H.jump X ω) i =
      H.standardized X i ω + H.jump X ω i := by
  have hp := zero_lt_two.trans_le (H.time_ge X i ω)
  rw [standardized_eq, standardized_eq, time_step, sqrt_mul hp.le, score_succ,
    scoreTerm, mul_zero, tanh_zero, sub_zero, factor, ← div_div, div_mul_cancel₀ _ (by positivity),
    add_div, jump]

theorem log_clock (hb : H.Bounded) (ht : H.Growing X ω) :
    LogClock (fun i => H.timePath X i ω) (H.jump X ω) :=
  ⟨fun i => H.time_ge X i ω, ht, H.time_step X ω, fun i => (H.jump_sq X ω i).trans_le (hb.step _)⟩

theorem logStep_eq (hb : H.Bounded) (ht : H.Growing X ω) :
    H.logStep X ω = tick (H.jump X ω) :=
  funext fun i => ((log_clock hb ht).tick_eq i).symm

theorem log_weights (hb : H.Bounded) (ht : H.Growing X ω) : Weights (H.logStep X ω) := by
  rw [logStep_eq hb ht]
  exact (log_clock hb ht).weights

theorem log_mass (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    mass (H.logStep X ω) n = log (H.timePath X n ω) - log 2 := by
  unfold mass logStep
  rw [Finset.sum_range_sub (fun i => log (H.timePath X i ω))]
  simp [timePath, clock, info, strength]

theorem transform_term (H : ProbePlan) (k : ℕ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    (H.scoreTransform k).pick i (history X i ω) * sign (X i ω) =
      H.standardized X i ω ^ k * H.jump X ω i := by
  rw [jump, standardized_eq]
  simp only [scoreTransform, timePath, scorePath]
  ring

theorem transform_step (H : ProbePlan) (k : ℕ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    (H.scoreTransform k).timePath X (i + 1) ω = (H.scoreTransform k).timePath X i ω +
      (H.standardized X i ω ^ k * H.jump X ω i) ^ 2 := by
  rw [time_succ, ← transform_term, mul_pow, sign_sq, mul_one]

theorem transform_score (H : ProbePlan) (k : ℕ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    (H.scoreTransform k).scorePath 0 X n ω =
      ∑ i ∈ Finset.range n, H.standardized X i ω ^ k * H.jump X ω i := by
  induction n with
  | zero => simp [scorePath, residual, score]
  | succ n ih =>
    rw [score_succ, ih, Finset.sum_range_succ, scoreTerm, mul_zero, tanh_zero, sub_zero,
      transform_term]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem Follows.null_plan (h : Follows P H 0 X) (J : ProbePlan) : Follows P J 0 X := by
  intro n
  have he : J.law 0 n = H.law 0 n := by ext a; exact null_eq _ _ a
  rw [he]
  exact h n

theorem Follows.ae_balanced (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      Balanced (fun i => H.standardized X i ω) (H.jump X ω) := by
  have hm := ae_all_iff.mpr fun k : ℕ =>
    (hx.null_plan (H.scoreTransform k)).line_bound.ae_bound
      ((H.scoreTransform k).time_ge X) (by norm_num : (2 : ℝ) < 3)
  filter_upwards [hx.ae_standardized, hm] with ω hz he ht
  have hc := log_clock hb ht
  have hz' : Controlled (fun i => H.timePath X i ω) (fun i => H.standardized X i ω) :=
    hz ht 3 (by norm_num)
  refine ⟨⟨H.normalized_step X ω, hc.light hz'⟩, hc.weights, hc.end_small hz', fun k => ?_⟩
  obtain ⟨C, hC, h⟩ := he k
  refine hc.negligible hz' (u := fun n => (H.scoreTransform k).timePath X n ω)
    (H.transform_step k X ω) (fun n => (H.scoreTransform k).time_ge X n ω) hC fun n => ?_
  simpa only [transform_score] using h n

theorem Follows.ae_log_moments (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      HasNormalMoments (H.logStep X ω) (fun i => H.standardized X i ω) := by
  filter_upwards [hx.ae_balanced hb] with ω hω ht
  rw [logStep_eq hb ht]
  exact (hω ht).normal

end Rati.SLT.DiscountProbe.ProbePlan
