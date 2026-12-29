/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Measure
import Rati.Learning.MeanTail
import Rati.Math.UnitMoment

/-!
# One-sided bounds for empirical averages in the unit interval

Apply Hoeffding's lemma to the one-draw law and use the finite
product estimate for the sample. No measurable space is required
in the finite statements.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Real Set MeasureTheory

variable {E : Type*} [Fintype E] (p : ProbDist E ℝ)
  {f : E → ℝ} (h : ∀ e, f e ∈ Icc (0 : ℝ) 1)

include h

theorem unit_mgf (t : ℝ) :
    p.expect (fun e => exp (t * (f e - p.expect f))) ≤ exp (t ^ 2 / 8) := by
  let _ : MeasurableSpace E := ⊤
  have _ : MeasurableSingletonClass E := ⟨fun _ => trivial⟩
  have b := Rati.Math.unit_moment (μ := p.toPMF.toMeasure)
    (measurable_of_countable _).aemeasurable (ae_of_all _ h) t
  rwa [integral_toPMF, integral_toPMF] at b

variable (N : ℕ) [NeZero N] {r : ℝ}

theorem unit_upper (hr : 0 ≤ r) :
    (p.iid N).chance (fun w => r ≤ (empirical w).expect f - p.expect f) ≤
      exp (-2 * N * r ^ 2) := by
  have b := p.exponential_tail N (fun e => f e - p.expect f)
    (show 0 ≤ 4 * r by positivity) (p.unit_mgf h _) r
  simp only [ProbDist.expect_sub, ProbDist.expect_const] at b
  convert b using 2
  ring

theorem unit_lower (hr : 0 ≤ r) :
    (p.iid N).chance (fun w => r ≤ p.expect f - (empirical w).expect f) ≤
      exp (-2 * N * r ^ 2) := by
  have b := p.unit_upper (f := fun e => 1 - f e)
    (fun e => ⟨sub_nonneg.mpr (h e).2, sub_le_self _ (h e).1⟩) N hr
  simpa only [ProbDist.expect_sub, ProbDist.expect_const, sub_sub_sub_cancel_left] using b

end Rati.Learning.ProbDist
