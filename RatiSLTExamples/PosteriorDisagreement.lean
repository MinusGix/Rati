/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PosteriorOrder
import RatiSLT.DisagreementScale
import RatiSLT.MaximumLower
import RatiSLT.MaximumDisplacement

/-! # A sharp rate for disagreement with the effective switch

The same lower bound applies to all competitors measured
against that switch. The optimum for the original prior
achieves it up to a design-dependent constant.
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

def actionError (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  disagreement (contaminationLaw S n) (posteriorSwitch S p n c) (effectiveSwitch S p n c)

theorem actionError_nonneg (hi : BoundedInfo S) (p : unitInterval) (n : ℕ) (hc : 2 ≤ c) :
    0 ≤ actionError S p n c := by
  have he := effectiveSwitch_mem hi p n hc
  exact add_nonneg (leftError_nonneg _ _ he.1) (rightError_nonneg _ _ (he.2.trans (by norm_num)))

theorem segment_max_lower (hi : BoundedInfo S) :
    ∃ a > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ w ∈ Icc (0 : ℝ) (1 / 2),
      ∀ f, a * min w (1 / √(S.exposure n)) ≤ maxCut (contaminationLaw S n) f w := by
  obtain ⟨k, hk, hh⟩ := hi.segment_tv
  refine ⟨min 1 (1 / (4 * k)) / 4, by positivity, fun n hn w hw f => ?_⟩
  refine maxCut_lower (continuous_contaminationLaw S n) f (sqrt_pos.mpr hn) hk hw ?_
  intro u v huv
  rw [contaminationLaw, contaminationLaw, contamination_path, contamination_path]
  exact hh n u v huv

theorem actionError_upper (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval), p.val < 1 →
      ∀ c, 2 ≤ c → Switch.divergence (contaminationLaw S n) (priceRadius S p n c) =
        switchLog p (S.exposure n) c →
      actionError S p n c ≤ K * min (effectiveSwitch S p n c) (1 / √(S.exposure n)) := by
  obtain ⟨k, hk, L, hl, hg⟩ := contamination_geometry hi
  refine ⟨disagreementConstant k L, disagreementConstant_pos _ _, fun n hn p hp c hc he => ?_⟩
  have hc' := zero_le_two.trans hc
  exact (hg n).disagreement_scale (posterior_optimal hp hn hc') hn hk hl
    (switchLog_nonneg _ hn.le hc') (priceRadius_spec hi p n hc') he
    (by unfold switchPoint; positivity) (switch_third hc)

theorem posterior_at_effective (hi : BoundedInfo S) (hp : p.val < 1)
    (hn : 0 < S.exposure n) (hc : 2 ≤ c) :
    maxCut (contaminationLaw S n) (posteriorSwitch S p n c) (effectiveSwitch S p n c) ≤
      actionError S p n c :=
  ciSup_le (posterior_pointwise hi hp hn hc)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
