/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DisclosureProduct
import RatiSLT.DelayedStop
import RatiSLT.OverlapVariation

/-! # Decision value of inconclusive data

All delayed stopping rules identify the signal on half the
histories. Their remaining error and their pairwise simulation
costs are exactly half the corresponding quantities on the prefixes
before the fair coin. In particular these errors can be arbitrarily
small while the probability of identification is fixed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Rati.Math Channel.TwoState
open ProbabilityTheory
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {t : ℝ}

theorem delayed_limit (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v) (k : ℕ) :
    Channel.LimitExperiment
      ((H.delayedStop k).pairChannel u (H.delayedStop k) v)
      ((H.pairChannel u H v k).supplement (a := 1 / 2) (by norm_num)) := by
  apply ((pair_limit _ _ _ _).limit_iff _).mpr
  intro t ht
  rw [supplement_risk _ _ ht, delayed_risk hb hg huv k ht]
  ring

theorem compare_delays (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v)
    {x y : ℝ} (hb' : J.Bounded) (hg' : J.FairGrowth) (hxy : x ≠ y) (k l : ℕ) :
    Tendsto (fun n => ((H.delayedStop k).pairChannel u (H.delayedStop k) v n).deficiency
      ((J.delayedStop l).pairChannel x (J.delayedStop l) y n)) atTop
      (𝓝 ((H.pairChannel u H v k).deficiency (J.pairChannel x J y l) / 2)) := by
  have h := (delayed_limit hb hg huv k).compare (delayed_limit hb' hg' hxy l)
  rwa [Channel.supplement_deficiency, one_div, inv_mul_eq_div] at h

theorem delayed_fair_error (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v) (k : ℕ) :
    (H.delayedStop k).residualRisk u (H.delayedStop k) v (1 / 2) =
      (1 - Rati.Learning.tvDist (H.law u k) (H.law v k)) / 4 := by
  rw [delayed_risk hb hg huv k (by norm_num), fair_risk]
  simp only [pairChannel, Bool.false_eq_true, ↓reduceIte]
  ring

theorem delayed_variation (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v) (k : ℕ) :
    (H.delayedStop k).commonVariation u (H.delayedStop k) v =
      Rati.Learning.tvDist (H.law u k) (H.law v k) := by
  have hp := delayed_commonMass hb hg huv k
  have h := tie_error (commonMass_pos_iff.mp
    (show 0 < (H.delayedStop k).commonMass u (H.delayedStop k) v by rw [hp]; norm_num))
  dsimp only at h
  rw [hp, delayed_commonMass hb hg huv.symm k,
    show (1 / 2 : ℝ) / (1 / 2 + 1 / 2) = 1 / 2 by norm_num,
    delayed_fair_error hb hg huv] at h
  linarith only [h]

theorem delayed_erasure_iff (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v) (k : ℕ) :
    let G := H.delayedStop k
    Channel.LimitExperiment (G.pairChannel u G v) (G.overlapReport u G v) ↔
      H.law u k = H.law v k := by
  dsimp only
  rw [overlapReport_limit_iff, ← commonVariation_zero_iff, delayed_variation hb hg huv,
    Rati.Learning.tvDist_eq_zero_iff]

end Rati.SLT.DiscountProbe.ProbePlan
