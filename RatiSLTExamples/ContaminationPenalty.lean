/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ContaminationAllowance

/-! # The price of adapting to an unknown exponent

A rule achieving arbitrarily high polynomial accuracy somewhere
in the family must lose a diverging factor at every fixed member.
The divergence can be slower than any prescribed divergent sequence.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics Panels Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}
variable {ρ : ProbabilityMeasure Population}
open SingularLearningTheory Real
variable {p z t : unitInterval} {δ : ℝ}
variable {l q κ : ℝ}
open ConfidenceRadius
variable {ι : Type*} {L : ι → ℝ}
variable (hi : BoundedInfo S) (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1)
variable {E : ℕ → ℝ}
include hi hs hp

theorem contamination_penalty {d : Predictor S}
    (hd : ∀ a > (0 : ℝ), ∃ l > (0 : ℝ),
      contaminationRisk S p l d =o[atTop] (fun n => rootExposure S n ^ (-a))) (hl : 0 < l) :
    Tendsto (fun n => contaminationRisk S p l d n / contaminationBest S p l n)
      atTop atTop := by
  refine (contaminationProfile hs hp hl).penalty_of_confidence (prediction_tests hi hs)
    (d := d) (fun c hc => ?_)
  obtain ⟨r, hr, h⟩ := hd (c * l) (mul_pos hc hl)
  exact (contaminationProfile hs hp hr).confidence_of_small
    (h.trans_eventuallyEq (contamination_exp hs hp hl c).symm)

/-- The adaptivity loss diverges but can be made arbitrarily slow,
and every polynomial exponent below the Bayes exponent is attained. -/
theorem contamination_tradeoff (he : Tendsto E atTop atTop) :
    ∃ f : ∀ n, S.Retained n → Bool, ∀ l > (0 : ℝ),
      let d : Predictor S := fun n y => ProbDist.dirac (f n y)
      let ratio := fun n => contaminationRisk S p l d n / contaminationBest S p l n
      Tendsto ratio atTop atTop ∧ Tendsto (fun n => ratio n / E n) atTop (𝓝 0) ∧
      ∀ a < l, contaminationRisk S p l d =o[atTop] (fun n => rootExposure S n ^ (-a)) := by
  obtain ⟨f, hf⟩ := contamination_allowance hi hs hp he
  let d : Predictor S := fun n y => ProbDist.dirac (f n y)
  have h (l : ℝ) (hl : 0 < l) (a : ℝ) (ha : a < l) :
      contaminationRisk S p l d =o[atTop] (fun n => rootExposure S n ^ (-a)) := by
    have hx := (hf l hl).2 (a / l) ((div_lt_one hl).mpr ha)
    rwa [div_mul_cancel₀ _ hl.ne'] at hx
  refine ⟨f, fun l hl => ⟨contamination_penalty hi hs hp (d := d)
    (fun a ha => ⟨a + 1, by positivity, h _ (by positivity) _ (lt_add_one _)⟩) hl, ?_, h l hl⟩⟩
  refine (hf l hl).1.tendsto_div_nhds_zero.congr fun n => ?_
  rw [mul_comm (E n)]
  exact (div_div _ _ _).symm

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
