/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordSteps
import RatiSLT.ResponseHistory
import RatiSLT.ProbeInformation

/-! # Rescaled sign means in a fixed sequence of binary probes -/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence BinaryEvidence.HistoryModel
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {r : W → ℝ → ℝ} {d : ℕ → ℝ} {ν : Measure W}

theorem sign_mean (z : ℝ) :
    choice z true - choice z false = Real.tanh z := by
  simpa [ProbDist.expect, sign, sub_eq_add_neg] using expect_sign z

theorem fixed_means (d : ℕ → ℝ) (hr : ∀ z, Measurable fun w => r w z) :
    ((fixed d).responseModel r hr).FixedMeans (fun n w => Real.tanh (r w (d n))) := by
  refine ⟨fun n => ?_, fun _ _ => ?_, fun w => ((fixed d).readout (r w)).coherent 1, ?_⟩
  · simp_rw [← sign_mean]
    exact ((measurable_choice true).comp (hr (d n))).sub
      ((measurable_choice false).comp (hr (d n)))
  · rw [Real.norm_eq_abs]; exact tanh_abs_le_one _
  · intro n a w
    let H := (fixed d).readout (r w)
    change Real.tanh (r w (d n)) * H.law 1 n a =
      H.law 1 (n + 1) (follow a true) - H.law 1 (n + 1) (follow a false)
    rw [law_follow, law_follow, ← mul_sub, sign_mean, mul_one, mul_comm]
    rfl

end Rati.SLT.DiscountProbe.ProbePlan
