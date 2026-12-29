/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointFloor
import RatiSLTExamples.MixedMinimax
import RatiSLTExamples.EndpointExponent
import RatiSLTExamples.SwitchFormula

/-! # Uniform success forces an endpoint error

A rule with small enough worst regret predicts low often
just beyond the oracle switch. The KL bound transfers that
event back to the pure population at a controlled cost.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {C : ℕ → ℝ} {f : Predictor S} {u a k L : ℝ}

theorem forced_low (hc : 2 ≤ C n) (hu : u ∈ Ioc (0 : ℝ) (1 / 2))
    (hm : mixedMaximum S C f n ≤ u) :
    ∃ v : unitInterval, v.val = (1 + u) * switchPoint (C n) ∧
      3 / 4 ≤ lowProbability S f n v := by
  have hc' := zero_le_two.trans hc
  have hw : 0 < switchPoint (C n) := by unfold switchPoint; positivity
  have hu' := hu.1
  have he := switch_third hc
  have hv : (1 + u) * switchPoint (C n) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by nlinarith [hu.2]⟩
  let v : unitInterval := ⟨_, hv⟩
  have hl : location (C n) v = 1 + u := by
    change (1 + C n) * ((1 + u) * (1 + C n)⁻¹) = _
    field_simp
  refine ⟨v, rfl, ?_⟩
  have hh := (pointRisk_le f n C v).trans hm
  rw [pointRisk_eq, hl, add_sub_cancel_left, max_eq_left hu'.le] at hh
  exact (mul_le_mul_iff_right₀ hu').mp (by linarith only [hh])

theorem forced_endpoint (h : Geometry (contaminationLaw S n) (S.exposure n) k L)
    (hk : 0 < k) (hl : 0 < L) (hn : 0 < S.exposure n) (hc : 2 ≤ C n)
    (hu : u ∈ Ioc (0 : ℝ) (1 / 2)) (ha : 0 < a) (he : 3 * u * (L / k) ≤ a)
    (hm : mixedMaximum S C f n ≤ u) :
    exp (-((1 + 2 * a) * switchKL S n (C n))) ≤
      2 * exp (4 * (L / k) / a) * lowProbability S f n 0 := by
  obtain ⟨v, hv, hf⟩ := forced_low hc hu hm
  rw [switchKL_eq S n (zero_le_two.trans hc)]
  exact h.endpoint_floor hn hk hl hu (switch_third hc) hv ha he
    (g := fun y => 1 - f n y true)
    (fun y => ⟨sub_nonneg.mpr ((f n y).le_one true), sub_le_self _ ((f n y).nonneg true)⟩) hf

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
