/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeLIL
import RatiSLT.ProbePath
import RatiSLT.LatentPrice
import RatiSLT.ReportPath

/-! # Sharp fluctuations of two posterior costs on one path

The score has both signs of the iterated-logarithm excursions.
Bounded steps then force recurrence of each finite standardized
score. The result describes the joint cluster set, even when
the probes respond to previous outcomes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open NormalBand Local
variable {b c x y : ℝ}

def directLevel (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :=
  H.timePath X n ω * H.directPath X n ω

def latentLevel (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :=
  Real.log (H.timePath X n ω) * (Real.log (H.timePath X n ω) * H.latentPath X n ω - 1)

structure Typical (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) : Prop where
  bounded : H.Bounded
  lil : HasLIL (fun n => H.scorePath 0 X n ω) (fun n => H.timePath X n ω)
  approx : SublogScore (H.designs X ω) (records X ω)

theorem Follows.ae_typical [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.Typical X ω := by
  filter_upwards [hx.ae_lil hb, hx.ae_sublog hb] with ω hl hs ht
  exact ⟨hb, hl ht, hs ht⟩

namespace Typical
variable (h : H.Typical X ω)
include h

theorem recurrent : Recurrent (fun n => H.standardized X n ω) := by
  intro z
  refine h.lil.cluster (H.time_mono X ω) (fun n => ?_) (fun n => ?_) z
  · rw [time_succ]
    exact add_le_add le_rfl (h.bounded.step _)
  rw [score_succ, scoreTerm, mul_zero, Real.tanh_zero, sub_zero]
  refine add_le_add le_rfl ((le_abs_self _).trans ?_)
  rw [abs_mul, show |sign (X n ω)| = 1 by cases X n ω <;> norm_num [sign], mul_one]
  exact h.bounded _ _

theorem direct_approx :
    Tendsto (fun n => H.directLevel X ω n - (1 + H.standardized X n ω ^ 2)) atTop (𝓝 0) :=
  h.approx.square_error

theorem latent_approx :
    Tendsto (fun n => H.latentLevel X ω n - logShift (H.standardized X n ω)) atTop (𝓝 0) :=
  h.approx.risk_error

theorem joint (x y : ℝ) :
    MapClusterPt (x, y) atTop (fun n => (H.directLevel X ω n, H.latentLevel X ω n)) ↔
      1 ≤ x ∧ y = logShift (Real.sqrt (x - 1)) :=
  h.recurrent.joint logShift_report h.direct_approx h.latent_approx

theorem direct_lower : LowerLimit (H.directLevel X ω) 1 := by
  simpa using h.recurrent.lower direct_report h.direct_approx

theorem latent_lower :
    LowerLimit (H.latentLevel X ω) (-Real.eulerMascheroniConstant - Real.log 2) := by
  rw [← logShift_zero]
  exact h.recurrent.lower logShift_report h.latent_approx

theorem direct_upper :
    UpperLimit (fun n => H.directLevel X ω n / Real.log (Real.log (H.timePath X n ω))) 2 := by
  refine h.lil.square_limit.transfer ?_
  refine ((h.direct_approx.add_const 1).div_atTop h.lil.loglog_top).congr fun n => ?_
  rw [standardized_sq, ← sub_div]
  ring

theorem direct_high (b : ℝ) : ∃ᶠ n in atTop, b < H.directLevel X ω n :=
  h.recurrent.high direct_report h.direct_approx b

theorem latent_high (b : ℝ) : ∃ᶠ n in atTop, b < H.latentLevel X ω n :=
  h.recurrent.high logShift_report h.latent_approx b

theorem direct_strict :
    ∀ᶠ n in atTop, 1 < H.directLevel X ω n := by
  filter_upwards [h.approx.strength_top.eventually (eventually_gt_atTop (5/2))] with n hn
  exact Local.direct_strict _ _ hn

end Typical
end Rati.SLT.DiscountProbe.ProbePlan
