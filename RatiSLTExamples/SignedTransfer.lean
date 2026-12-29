/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TransferSplit
import RatiSLT.OriginMatching
import RatiSLTExamples.OriginPrices
import RatiSLTExamples.Irrationality

/-! # The actual one-step action gap in the discount example

Both deployment fractions can converge to a prescribed curve
along one subsequence while the action preference has any fixed
sign split among deployments at every positive-share threshold.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
open SingularLearningTheory ProbabilityTheory
open Rati.Irrationality ScaleIdentity ProductModel

def immediateGap (s : Bool) (x : ℝ) :=
  (world.pbrs (potential x)).expectedReward s true -
    (world.pbrs (potential x)).expectedReward s false

theorem immediateGap_eq (s : Bool) (x : ℝ) : immediateGap s x = 4 * x := by
  simp only [immediateGap, MDP.expectedReward, MDP.pbrs, world, ProbDist.expect_dirac,
    potential, sign, Bool.false_eq_true, ite_false, ite_true]
  ring

def expectedGap (s : Bool) (b : ℝ) (F : ℝ → ℝ) :=
  posteriorMean (weightedPrior volume (rewardTilt b)) ProductModel.unitInterval (immediateGap s) F

theorem expectedGap_eq (s : Bool) (b : ℝ) (F : ℝ → ℝ) :
    expectedGap s b F = 4 * preference (rewardTilt b) F := by
  have hw := rewardTilt_density b
  rw [preference_eq hw.continuous (fun _ hx => (hw.pos _ hx).le), expectedGap]
  simp only [posteriorMean, immediateGap_eq, id_eq, mul_assoc, integral_const_mul, mul_div_assoc]

private theorem four_neg {x : ℝ} : 4 * x < 0 ↔ x < 0 := by
  norm_num [mul_neg_iff]

theorem transfer_actions (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (s : Bool) (b : ℝ) (i : ℕ) :
    SameDirection (expectedGap s b (H.signalLikelihood X i ω)) (H.scorePath 0 X i ω - b) ∧
    SameDirection (expectedGap s b (slice (H.signalLikelihood X i ω))) (-b) := by
  obtain ⟨hd, hl⟩ := H.directions X ω (rewardTilt_density b) i
  rw [expectedGap_eq, expectedGap_eq]
  have hp : (0 : ℝ) < 4 := by norm_num
  exact ⟨⟨(four_neg).trans hd.neg, (mul_pos_iff_of_pos_left hp).trans hd.pos⟩,
    ⟨(four_neg).trans hl.neg, (mul_pos_iff_of_pos_left hp).trans hl.pos⟩⟩

def takeNegative (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (s : Bool) (b : ℝ) (i : ℕ) :=
  expectedGap s b (H.signalLikelihood X i ω) < 0

theorem takeNegative_slopes (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (s : Bool) :
    H.AtSlopes X ω (H.takeNegative X ω s) := by
  have he (b i) : H.takeNegative X ω s b i ↔ H.directValue X ω (rewardTilt b) i < 0 := by
    rw [takeNegative, expectedGap_eq, four_neg]
    rfl
  exact ⟨fun _ _ => (he _ _).mpr, fun _ _ hi => ((he _ _).mp hi).le⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem critical_split (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, ∀ (G : ℝ → ℝ), SquareCurve G → ∀ a ∈ Icc (0 : ℝ) 1,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s D L, criticalPlan.AtOrigin X ω D L →
        let p := criticalPlan.takeNegative X ω s 0
        Tendsto (fun k => fraction Occupation.count p (φ k)) atTop (𝓝 a) ∧
        CurveLimit (countCurve D) φ G ∧ CurveLimit (countCurve L) φ G ∧
        ∀ r, 0 < G r → Tendsto (fun k => among p (D r) (φ k)) atTop (𝓝 a) ∧
          Tendsto (fun k => among p (L r) (φ k)) atTop (𝓝 a) := by
  filter_upwards [critical_origin hiid] with ω h G hg a ha
  obtain ⟨φ, hp, he⟩ := h.split hg ha
  refine ⟨φ, hp, fun s _ _ hd => ?_⟩
  obtain ⟨hu, hv, hw⟩ := he _ _ _ (criticalPlan.takeNegative_slopes X ω s) hd
  exact ⟨hu, hv.total, hw.total, fun _ hr => ⟨hv.among hr, hw.among hr⟩⟩

theorem critical_origin_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, ∀ r s : ℝ,
      (Tendsto (fraction Occupation.count (criticalPlan.originReversal X ω r s)) atTop (𝓝 0) ↔
        max 0 r = max 0 s) ∧
      (max 0 r ≠ max 0 s → AllFrequencies Occupation.count
        (criticalPlan.originReversal X ω r s)) := by
  filter_upwards [critical_origin hiid] with _ h r s using ⟨h.match_iff r s, h.mismatch⟩

end Rati.SLT.DiscountProbe.ProbePlan
