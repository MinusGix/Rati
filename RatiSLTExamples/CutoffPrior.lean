/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.OddsPrior
import RatiSLTExamples.PosteriorPredictor
import RatiSLTExamples.SwitchFormula

/-! # Set the information radius at the oracle cutoff

The input is just the experiment and the current price.
The prior makes the effective switch coincide with the
decision threshold, with positive protection of the endpoint.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {n : ℕ} {c : ℝ}

def cutoffMass (S : Schedule) (n : ℕ) (c : ℝ) :=
  stakeMass (S.exposure n) c (exp (switchKL S n c) - 1)

def cutoffRule (S : Schedule) (C : ℕ → ℝ) : Predictor S :=
  mixedPosterior S (fun n => cutoffMass S n (C n)) C

theorem cutoffMass_lt (S : Schedule) (n : ℕ) (c : ℝ) : (cutoffMass S n c).val < 1 :=
  stakeMass_lt _ _ _

theorem switchKL_nonneg (hi : BoundedInfo S) (n : ℕ) (hc : 2 ≤ c) :
    0 ≤ switchKL S n c := by
  obtain ⟨_, hk, _, _, h⟩ := contamination_geometry hi
  rw [switchKL_eq S n (zero_le_two.trans hc)]
  refine le_trans ?_ ((h n).bounds ((switch_third hc).trans (by norm_num))).1
  exact mul_nonneg (mul_nonneg hk.le (S.exposure_nonneg n)) (sq_nonneg _)

theorem cutoff_log (hi : BoundedInfo S) (hn : 0 < S.exposure n) (hc : 2 ≤ c) :
    switchLog (cutoffMass S n c) (S.exposure n) c = switchKL S n c :=
  stakeMass_log hn (zero_le_two.trans hc) (switchKL_nonneg hi _ hc)

theorem cutoff_radius (hi : BoundedInfo S) (hn : 0 < S.exposure n) (hc : 2 ≤ c) :
    priceRadius S (cutoffMass S n c) n c = ⟨switchPoint c, switch_mem (zero_le_two.trans hc)⟩ := by
  obtain ⟨_, hk, _, _, h⟩ := contamination_geometry hi
  have he := (cutoff_log hi hn hc).trans (switchKL_eq S n (zero_le_two.trans hc))
  exact (h n).radius_unique hn hk (priceRadius_spec hi _ n (zero_le_two.trans hc))
    ⟨(switch_third hc).trans (by norm_num), he.ge, Or.inl he.symm⟩

theorem cutoff_effective (hi : BoundedInfo S) (hn : 0 < S.exposure n) (hc : 2 ≤ c) :
    effectiveSwitch S (cutoffMass S n c) n c = switchPoint c := by
  rw [effectiveSwitch, cutoff_radius hi hn hc]
  exact max_self _

theorem cutoff_divergence (hi : BoundedInfo S) (hn : 0 < S.exposure n) (hc : 2 ≤ c) :
    Switch.divergence (contaminationLaw S n) (priceRadius S (cutoffMass S n c) n c) =
      switchLog (cutoffMass S n c) (S.exposure n) c := by
  rw [cutoff_radius hi hn hc, cutoff_log hi hn hc, switchKL_eq S n (zero_le_two.trans hc)]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
