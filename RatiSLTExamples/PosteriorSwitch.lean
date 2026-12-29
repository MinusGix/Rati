/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OptimalDisagreement
import RatiSLTExamples.PriceRadius

/-! # The actual posterior prediction rule

The action chosen by posterior risk minimization is an
optimizer of the normalized switch problem. This includes
any ties resolved by the posterior action API.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}

def posteriorSwitch (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) : S.Retained n → Bool :=
  (S.pooledFamily n).posteriorAction (equalMeanPrior p uniformWeight 0 : Measure Population)
    (prediction.regret c)

def effectiveSwitch (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  max (priceRadius S p n c).val (switchPoint c)

def excessWidth (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  √(S.exposure n) * (effectiveSwitch S p n c - switchPoint c)

theorem switchUnit_pos (hp : p.val < 1) (hb : 0 < B) (hc : 0 ≤ c) : 0 < switchUnit p B c :=
  div_pos (mul_pos (sub_pos.mpr hp) (by positivity)) hb

theorem posterior_optimal_at (hp : p.val < 1) (hn : 0 < B) (hc : 0 ≤ c) :
    Switch.Optimal (contaminationLaw S n) (posteriorSwitch S p n c)
      B (switchLog p B c) (switchPoint c) := by
  intro g
  apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0 : ℝ) < 4)
    (switchUnit_pos hp hn hc))).mp
  rw [← price_policy_at hp hn hc, ← price_policy_at hp hn hc]
  exact (S.pooledFamily n).optimalRisk_le (prediction.bounded c) g

theorem posterior_optimal (hp : p.val < 1) (hn : 0 < S.exposure n) (hc : 0 ≤ c) :
    Switch.Optimal (contaminationLaw S n) (posteriorSwitch S p n c)
      (S.exposure n) (switchLog p (S.exposure n) c) (switchPoint c) :=
  posterior_optimal_at hp hn hc

theorem posterior_normalized_at (hp : p.val < 1) (hn : 0 < B) (hc : 0 ≤ c) :
    switchRisk S p n c / (2 * switchUnit p B c) =
    2 * Switch.loss (contaminationLaw S n) (posteriorSwitch S p n c)
      B (switchLog p B c) (switchPoint c) := by
  rw [div_eq_iff (mul_pos zero_lt_two (switchUnit_pos hp hn hc)).ne']
  refine (price_policy_at hp hn hc (posteriorSwitch S p n c)).trans ?_
  ring

theorem posterior_normalized (hp : p.val < 1) (hn : 0 < S.exposure n) (hc : 0 ≤ c) :
    switchRisk S p n c / (2 * switchUnit p (S.exposure n) c) =
    2 * Switch.loss (contaminationLaw S n) (posteriorSwitch S p n c)
      (S.exposure n) (switchLog p (S.exposure n) c) (switchPoint c) :=
  posterior_normalized_at hp hn hc

theorem effectiveSwitch_mem (hi : BoundedInfo S) (p : unitInterval) (n : ℕ) (hc : 2 ≤ c) :
    effectiveSwitch S p n c ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨le_max_of_le_right (switch_mem (zero_le_two.trans hc)).1,
    max_le (priceRadius_spec hi p n (zero_le_two.trans hc)).half
      ((switch_third hc).trans (by norm_num))⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
