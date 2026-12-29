/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PolicyComponents
import RatiSLT.FiniteAlarm
import RatiSLT.ObservedPanel

/-! # Protecting the pure population under any training prior

Fisher information controls the fourth-moment budget for
all horizons. The resulting estimate allows an atom of
mass zero, one, or any intermediate mass.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

def contaminationScores (S : Schedule) (n : ℕ) :=
  panelScores (S.people n) (S.person n) (point high) (point low)

theorem contamination_observed (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n, ObservedScore (contaminationLaw S n) (contaminationScores S n)
      (S.contaminationFisher n) (K * S.contaminationFisher n) := by
  obtain ⟨L, hl⟩ := hi
  let K := 256 * (81 / 2 * exp (81 / 2 * L))
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K / 4, by positivity, fun n => ?_⟩
  have he := panel_observed (S.people n) (S.person_affine n)
    (x := point high) (y := point low) (fun _ _ => record_positive _ _ _)
    (fun _ _ => record_positive _ _ _) (contamination_joint S n)
  refine he.mono ((panelFourth_budget _ (fun _ _ => record_positive _ _ _) _).trans
    ((panel_score_budget hl n).trans ?_))
  change K * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left (S.fisher_lower n) hk.le]

theorem posterior_low (S : Schedule) (P : ℕ → unitInterval) (C : ℕ → ℝ)
    (n : ℕ) (v : unitInterval) :
    lowProbability S (mixedPosterior S P C) n v = predictLow S (P n) n (C n) v := by
  unfold lowProbability predictLow miss
  refine congrArg (contaminationLaw S n v).expect ?_
  funext y
  simp only [mixedPosterior, ProbDist.dirac_apply]
  cases posteriorSwitch S (P n) n (C n) y <;> simp

theorem pure_no_alarm (hp : (P n).val = 1) (hn : 0 < S.exposure n) (hc : 0 ≤ C n) :
    lowProbability S (mixedPosterior S P C) n 0 = 0 := by
  have hh := (switch_fixed (P n) hn hc).2
  have he : switchRisk S (P n) n (C n) =
      predictionRisk S (equalMeanPrior (P n) uniformWeight 0) C (mixedPosterior S P C) n := by
    rw [posterior_average]
    rfl
  rw [he, mixed_decomposition, switchUnit, hp] at hh
  simp only [sub_self, zero_mul, zero_div, mul_zero, add_zero, mul_one] at hh
  exact le_antisymm (by linarith only [hh]) (lowProbability_mem _ _ _).1

theorem posterior_alarm_bound (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ C : ℕ → ℝ, 2 ≤ C n →
      1 ≤ switchPoint (C n) ^ 2 * S.contaminationFisher n → ∀ P : ℕ → unitInterval,
        let w := switchPoint (C n)
        let J := S.contaminationFisher n
        lowProbability S (mixedPosterior S P C) n 0 ≤
          exp (14 - w ^ 2 * J / 2) + (w ^ 4 + (w * (w ^ 2 * J)) ^ 4) * (K * J) := by
  obtain ⟨K, hk, he⟩ := contamination_observed hi
  refine ⟨K, hk, fun n hn C hc ha P => ?_⟩
  have hj := S.fisher_nonneg n
  have hc' := zero_le_two.trans hc
  rcases (P n).property.2.eq_or_lt with hp|hp
  · dsimp only
    rw [pure_no_alarm hp hn hc']
    positivity
  rw [posterior_low]
  exact (he n).alarm (posterior_optimal hp hn hc') hn (switchLog_nonneg _ hn.le hc')
    ⟨by unfold switchPoint; positivity, (switch_third hc).trans (by norm_num)⟩ ha

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
