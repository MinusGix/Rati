/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PointwiseSwitch
import Rati.Learning.PanelOrder
import RatiSLTExamples.EffectiveSwitch

/-! # More low signals increase the chance of predicting low

The posterior decision is monotone in distribution for every
finite informative panel. No bound on per-person exposure is
needed for this order.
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

theorem contamination_likelihood_order (S : Schedule) (n : ℕ) :
    LikelihoodOrder.Ordered (contaminationLaw S n) := by
  rw [show contaminationLaw S n = _ from funext (contamination_joint S n)]
  exact joint_ordered (S.people n) (S.person_affine n)
    (fun _ _ => record_positive _ _ _) (fun _ _ => record_positive _ _ _)

theorem posterior_miss_mono (hp : p.val < 1) (hn : 0 < S.exposure n) (hc : 0 ≤ c) :
    Monotone fun v => miss (contaminationLaw S n v) (posteriorSwitch S p n c) :=
  (posterior_optimal hp hn hc).miss_mono (continuous_contaminationLaw S n)
    hn (switchLog_nonneg _ hn.le hc) ⟨by unfold switchPoint; positivity, (switch_mem hc).2⟩
    (contamination_likelihood_order S n)

theorem posterior_accept_anti (hp : p.val < 1) (hn : 0 < S.exposure n) (hc : 0 ≤ c) :
    Antitone fun v => accept (contaminationLaw S n v) (posteriorSwitch S p n c) :=
  (posterior_optimal hp hn hc).accept_anti (continuous_contaminationLaw S n)
    hn (switchLog_nonneg _ hn.le hc) ⟨by unfold switchPoint; positivity, (switch_mem hc).2⟩
    (contamination_likelihood_order S n)

theorem posterior_pointwise (hi : BoundedInfo S) (hp : p.val < 1) (hn : 0 < S.exposure n)
    (hc : 2 ≤ c) (x : unitInterval) :
    cutRisk (contaminationLaw S n) (posteriorSwitch S p n c) (effectiveSwitch S p n c) x ≤
      disagreement (contaminationLaw S n) (posteriorSwitch S p n c) (effectiveSwitch S p n c) := by
  have hw := effectiveSwitch_mem hi p n hc
  have hc' := zero_le_two.trans hc
  exact (posterior_optimal hp hn hc').pointwise (continuous_contaminationLaw S n)
    hn (switchLog_nonneg _ hn.le hc') ⟨by unfold switchPoint; positivity, (switch_mem hc').2⟩
    (contamination_likelihood_order S n) ⟨hw.1, hw.2.trans (by norm_num)⟩ x

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
