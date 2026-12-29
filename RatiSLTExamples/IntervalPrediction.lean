/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EntropySeparation
import RatiSLT.PriorInterval

/-! # Unknown spike weight in the retained sign experiment

The finite interval problem uses the actual observation space,
loss and posterior of the sign predictor. Its value compares
the best common rule to the optimum at each evaluation prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
open DecisionInterval
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}
variable {R : ℕ → unitInterval}

def switchProblem (S : Schedule) (C : ℕ → ℝ) (n : ℕ) :=
  priorProblem (S.pooledFamily n) (equalMeanSlab uniformWeight 0)
    ⟨Measure.dirac (point high), inferInstance⟩ (prediction.bounded (C n))

def intervalValue (S : Schedule) (C : ℕ → ℝ) (P Q : ℕ → unitInterval) (n : ℕ) :=
  (switchProblem S C n).value (P n) (Q n)

def intervalRegret (S : Schedule) (C : ℕ → ℝ) (f : Predictor S)
    (P Q : ℕ → unitInterval) (n : ℕ) :=
  max (relativeRegret S C f P n) (relativeRegret S C f Q n)

theorem switchProblem_risk (S : Schedule) (C : ℕ → ℝ) (n : ℕ) (p : unitInterval)
    (f : Predictor S) :
    (switchProblem S C n).risk (f n) p = priorRisk S C f n p := rfl

theorem switchProblem_best (S : Schedule) (C : ℕ → ℝ) (n : ℕ) (p : unitInterval) :
    (switchProblem S C n).best p = switchRisk S p n (C n) := rfl

theorem switchProblem_ratio (S : Schedule) (C : ℕ → ℝ) (f : Predictor S)
    (P : ℕ → unitInterval) (n : ℕ) :
    (switchProblem S C n).ratio (f n) (P n) = relativeRegret S C f P n := rfl

theorem AtOffset.best_pos (h : AtOffset S C u) (hp : EffectiveOdds S P u v) :
    ∀ᶠ n in atTop, 0 < (switchProblem S C n).best (P n) := by
  filter_upwards [h.effective_positive hp (mixedPosterior S P C), hp.interior, h.price,
    h.pooled.exposure.eventually (eventually_gt_atTop 0)] with n hn he hc hb
  rw [scaledPolicy_posterior, lt_div_iff₀ (fisherUnit_pos he hb hc), zero_mul] at hn
  exact hn

theorem AtOffset.interval_upper (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (f : Predictor S) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (P n) (Q n),
      priorRisk S C f n x / switchRisk S x n (C n) ≤ intervalRegret S C f P Q n := by
  filter_upwards [h.best_pos hp, h.best_pos hq] with n ha hb
  exact fun _ hx => (switchProblem S C n).le_worst ha hb (f n) hx

theorem AtOffset.interval_lower (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (he : ∀ᶠ n in atTop, P n ≤ Q n) (f : Predictor S) :
    ∀ᶠ n in atTop, intervalValue S C P Q n ≤ intervalRegret S C f P Q n := by
  classical
  filter_upwards [h.best_pos hp, h.best_pos hq, he] with n ha hb hn
  exact ((switchProblem S C n).least hn ha hb).2 ⟨f n, rfl⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
