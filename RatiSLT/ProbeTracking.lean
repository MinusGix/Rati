/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SimulatedShape
import RatiSLT.ProbeReweight
import RatiSLT.MovingScore
import RatiSLT.LocalScore

/-! # Observable reports of the local discrepancy

The null score and the risk computed under a uniform direct signal model
both track J f(w)²/2 under nearby alternatives. The data-generating model
may itself be singular in w.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R U J : ℕ → ℝ} {l m : ℝ} {W : Type*} {f : W → ℝ} {S : Set W}
open SingularLearningTheory

def scorePosition (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (U : ℕ → ℝ)
    (n : ℕ) (ω : Ω) := statistic D Y n ω ^ 2 / (2 * Real.log (U n))

def riskPosition (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (J : ℕ → ℝ)
    (n : ℕ) (ω : Ω) := J n * directCost (likelihood (D n) (fun i => Y n i ω)) / 2

theorem score_tracks (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1)
    (hw : Spike.Window l m (fun n => time (D n)) R U J) (f : W → ℝ) (S : Set W) :
    Spike.TracksLoss P S (fun w => f w ^ 2 / 2) J (rowRatio D Y f) (scorePosition D Y U) := by
  have hm (n) : Measurable (scorePosition D Y U n) :=
    (measurable_of_finite fun a => tilt (D n) a ^ 2 / (2 * Real.log (U n))).comp
      (hx n).joint_law.measurable
  refine ⟨hm, fun δ hδ ε hε => ?_⟩
  filter_upwards [hw.clock, hw.basic, (Real.tendsto_log_atTop.comp hw.grows).eventually
    (eventually_ge_atTop 1), (scoreGap_zero hw ε⁻¹).eventually (gt_mem_nhds hδ)]
    with n ht hn hb he w _ hw'
  have hg := measurableSet_le (measurable_const (a := δ))
    (((hm n).sub (measurable_const (a := J n * (f w ^ 2 / 2)))).abs)
  refine le_trans ((hx n).ratio_tail (f w) (inv_pos.mpr hε) hg ?_) (inv_inv ε).le
  intro ω hω
  by_contra! h
  exact (not_lt_of_ge hω) ((squared_score (hd n) (zero_lt_one.trans hn.2.1)
    hb ht hw' h.le).trans_lt he)

theorem risk_tracks (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1)
    (hw : Spike.Window l m (fun n => time (D n)) R U J) (f : W → ℝ) (S : Set W) :
    Spike.TracksLoss P S (fun w => f w ^ 2 / 2) J (rowRatio D Y f) (riskPosition D Y J) := by
  have hm (n) : Measurable (riskPosition D Y J n) :=
    (measurable_of_finite fun a => J n * directCost (likelihood (D n) a) / 2).comp
      (hx n).joint_law.measurable
  refine ⟨hm, fun δ hδ ε hε => ?_⟩
  have hh := scoreGap_zero hw ε⁻¹
  have hu := (riskGap_zero hw).add hh
  rw [zero_add] at hu
  filter_upwards [hw.clock, hw.basic, (Real.tendsto_log_atTop.comp hw.grows).eventually
    (eventually_ge_atTop 1), hu.eventually (gt_mem_nhds hδ),
    hh.eventually (gt_mem_nhds zero_lt_one)] with n ht hn hb he hu w _ hw'
  have hg := measurableSet_le (measurable_const (a := δ))
    (((hm n).sub (measurable_const (a := J n * (f w ^ 2 / 2)))).abs)
  refine le_trans ((hx n).ratio_tail (f w) (inv_pos.mpr hε) hg ?_) (inv_inv ε).le
  intro ω hω
  by_contra! h
  exact (not_lt_of_ge hω) ((scaled_cost (hd n) (zero_lt_one.trans hn.2.1)
    hb ht hw' h.le hu.le).trans_lt he)

end Rati.SLT.DiscountProbe.Local
