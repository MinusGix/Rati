/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DisclosureGap
import Rati.Learning.LimitExperiment
import RatiSLT.AsymptoticSimulation
import RatiSLT.FeedbackComparison
import RatiSLT.StoppingGate

/-! # A stopping decision as a state-dependent disclosure

For two candidate signals, the limit of the stopped experiment
reports the correct state on continuation and stays silent on a
stop. It dominates every finite record. In the other direction
the record can simulate this report with vanishing error.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Rati.Math Channel.TwoState
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}

variable {d : ℝ}

def stopChance (d u v : ℝ) (b : Bool) := choice (d * if b then v else u) true

theorem stopChance_mem (d u v : ℝ) (b : Bool) :
    0 ≤ stopChance d u v b ∧ stopChance d u v b ≤ 1 :=
  ⟨(choice_pos _ _).le, (choice _).le_one _⟩

def stopReport (d u v : ℝ) : Channel Bool (Option Bool) ℝ :=
  Channel.disclosure (stopChance d u v) (stopChance_mem d u v)

theorem stopReport_risk (d u v : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Channel.TwoState.risk (stopReport d u v) 1 t =
      min (choice (d * u) true * t) (choice (d * v) true * (1 - t)) :=
  risk_disclosure _ _ ht

theorem stopReport_limit (hb : H.Bounded) (hg : H.FairGrowth) (hd : |d| ≤ 1) (huv : u ≠ v) :
    Channel.LimitExperiment ((H.gated d).pairChannel u (H.gated d) v) (stopReport d u v) := by
  apply ((pair_limit _ _ _ _).limit_iff _).mpr
  intro t ht
  rw [stopReport_risk _ _ _ ht, gated_risk hb hg hd huv ht.1]

theorem stopReport_dominates (hb : H.Bounded) (hg : H.FairGrowth) (hd : |d| ≤ 1)
    (huv : u ≠ v) (n : ℕ) :
    (stopReport d u v).BlackwellDominates ((H.gated d).pairChannel u (H.gated d) v n) :=
  (stopReport_limit hb hg hd huv).dominates (pair_refining _ _ _ _) n

theorem stopReport_minimal {Y : Type*} [Fintype Y] (hb : H.Bounded) (hg : H.FairGrowth)
    (hd : |d| ≤ 1) (huv : u ≠ v) (A : Channel Bool Y ℝ) :
    A.BlackwellDominates (stopReport d u v) ↔
      ∀ n, A.BlackwellDominates ((H.gated d).pairChannel u (H.gated d) v n) :=
  (stopReport_limit hb hg hd huv).dominates_iff (pair_refining _ _ _ _) A

/-- Priors, action sets and payoffs may all change with sample size. -/
theorem stopReport_decisions (hb : H.Bounded) (hg : H.FairGrowth) (hd : |d| ≤ 1)
    (huv : u ≠ v) {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (π : ℕ → ProbDist Bool ℝ) {w : ∀ n, Bool → A n → ℝ} (hw : ∀ n, Channel.UnitPayoff (w n)) :
    Tendsto (fun n => ((H.gated d).pairChannel u (H.gated d) v n).bayesValue (π n) (w n) -
      (stopReport d u v).bayesValue (π n) (w n)) atTop (𝓝 0) := by
  have h := stopReport_limit hb hg hd huv
  exact bayes_gap_of_deficiencies ((H.gated d).pairChannel u (H.gated d) v)
    (J := fun _ => Option Bool) (fun _ => stopReport d u v) h.to_limit h.from_limit π hw

theorem deficiency_to_perfect (hb : H.Bounded) (hg : H.FairGrowth) (hd : |d| ≤ 1)
    (huv : u ≠ v) :
    Tendsto (fun n => ((H.gated d).pairChannel u (H.gated d) v n).deficiency Channel.id)
      atTop (𝓝 (Coordinate.uncertainty (stopChance d u v))) := by
  have h := (stopReport_limit hb hg hd huv).compare
    (Channel.LimitExperiment.constant (Channel.id (Θ := Bool) (R := ℝ)))
  rwa [stopReport, Channel.deficiency_perfect] at h

theorem compare_gates (hb : H.Bounded) (hg : H.FairGrowth) (hd : |d| ≤ 1)
    (huv : u ≠ v) {e x y : ℝ}
    (hb' : J.Bounded) (hg' : J.FairGrowth) (he : |e| ≤ 1) (hxy : x ≠ y) :
    let a := stopChance d u v
    let b := stopChance e x y
    Tendsto (fun n => ((H.gated d).pairChannel u (H.gated d) v n).deficiency
      ((J.gated e).pairChannel x (J.gated e) y n)) atTop
      (𝓝 (max 0 ((a false * a true - min (a true * b false) (a false * b true)) /
        (a false + a true)))) := by
  have h := (stopReport_limit hb hg hd huv).compare (stopReport_limit hb' hg' he hxy)
  rw [stopReport, stopReport, Channel.disclosure_deficiency] at h
  exact h

end Rati.SLT.DiscountProbe.ProbePlan
