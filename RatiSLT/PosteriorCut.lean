/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScoreOptimal
import RatiSLT.SignalRanking
import RatiSLT.SignalWeights

/-! # One finite record cutoff minimizes every positive moment

Fix a retained share of posterior non-null mass. Sorting on absolute
score and breaking boundary ties uniformly minimizes every positive
signal and reward moment. An optimum for any one of the moments must
coincide with that cut off the boundary.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom

variable {n : ℕ} {b : ℝ}

def absScore (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) (ω : Ω) :=
  |score (D n) 0 (fun i => Y n i ω)|

omit [MeasurableSpace Ω] in
theorem absScore_finite (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) :
    (range (absScore D Y n)).Finite :=
  (finite_range (fun a => |score (D n) 0 a|)).subset fun _ ⟨ω, he⟩ => ⟨fun i => Y n i ω, he⟩

variable (hx : IsProbeSample P (D n) 0 (Y n)) (hr : 0 ≤ R n) (hs : 0 ≤ S n)

omit [IsProbabilityMeasure P] in
include hx in
theorem absScore_measurable : Measurable (absScore D Y n) :=
  (measurable_of_finite (fun a => |score (D n) 0 a|)).comp hx.joint_law.measurable

include hx hr hs

theorem ranked_signal (hp : 0 ≤ p) (hpq : p < q) :
    RankedReports P (signalReport D Y R S p n) (signalReport D Y R S q n) (absScore D Y n) :=
  ⟨signal_weight hx hr hs hp, signal_weight hx hr hs (hp.trans hpq.le),
    fun _ => signalMoment_pos (continuous_likelihood _ _) (likelihood_pos _ _) hr hs hp,
    absScore_measurable hx, fun _ _ => signal_rank_iff hr hs hp hpq⟩

theorem ranked_reward (hp : 0 < p) :
    RankedReports P (signalReport D Y R S 0 n) (fullReport D Y R S p n) (absScore D Y n) :=
  ⟨signal_weight hx hr hs le_rfl, reward_weight hx hr hs hp.le,
    fun _ => signalMoment_pos (continuous_likelihood _ _) (likelihood_pos _ _) hr hs le_rfl,
    absScore_measurable hx, fun _ _ => reward_rank_iff hr hs hp⟩

/-- The cutoff and the tie probability are chosen before the power p.
Every other measurable rule is allowed to use the full sample space. -/
theorem simultaneous_cut (hb : b ∈ Icc (0 : ℝ) 1) :
    ∃ (z t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
      let V := scoreCut (absScore D Y n) z t
      let B := signalReport D Y R S 0 n
      Retention V ∧ weightedMean P V B = b ∧
      ∀ U : Ω → ℝ, Retention U → weightedMean P U B = b →
        ∀ p : ℝ, 0 < p →
          ∀ g ∈ ({signalReport D Y R S p n, fullReport D Y R S p n} : Set (Ω → ℝ)),
            weightedMean P V g ≤ weightedMean P U g ∧
            (weightedMean P V g = weightedMean P U g ↔
              ∀ᵐ x ∂P, absScore D Y n x ≠ z → U x = V x) := by
  let := nonempty_of_isProbabilityMeasure P
  have hm := absScore_measurable hx
  obtain ⟨ω, t, ht, he⟩ := (signal_weight hx hr hs le_rfl).exists_cut hm
    (absScore_finite _ _ _) hb
  refine ⟨_, t, ht, Retention.cut hm _ ht, he, ?_⟩
  intro U hu ha p hp g hg
  simp only [mem_insert_iff, mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · exact (ranked_signal hx hr hs le_rfl hp).optimal hu ht (he.trans ha.symm)
  exact (ranked_reward hx hr hs hp).optimal hu ht (he.trans ha.symm)

end Rati.SLT.DiscountProbe.Local
