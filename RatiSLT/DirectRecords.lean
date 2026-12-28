/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingDirect
import RatiSLT.ProbeTracking
import RatiSLT.RecordPowers

/-! # Which binary records contribute to the posterior moments?

For a dominant local atom, weight each record by the baseline posterior
p-th absolute moment on the direct branch. The squared score in units of
twice the log atom size has limiting CDF x^((p+1)/2) on (0,1].
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S : ℕ → ℝ} {p c x : ℝ}
open SingularLearningTheory

def momentReport (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (R : ℕ → ℝ)
    (p : ℝ) (n : ℕ) (ω : Ω) :=
  Atom.directMoment (R n) p (likelihood (D n) (fun i => Y n i ω))

def eventScore (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (R : ℕ → ℝ)
    (n : ℕ) (x : ℝ) := {ω | scorePosition D Y (atomSize D R) n ω ≤ x}

def eventRisk (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (R : ℕ → ℝ)
    (n : ℕ) (x : ℝ) := {ω | riskPosition D Y (atomPrecision D R) n ω ≤ x}

theorem momentReport_share (P : Measure Ω) (D : Design)
    (Y : (n : ℕ) → Fin n → Ω → Bool) (R : ℕ → ℝ) (p : ℝ) (n : ℕ) (G : Set Ω) :
    massShare P (momentReport D Y R p n) G =
      massShare P (fun ω => Spike.movingCost (Atom.directPrior 1)
        (weightedPrior (Atom.directPrior 1) (fun x => Atom.localLoss x ^ (p / 2)))
        ProductModel.unitInterval (R n) (rowRatio D Y id n ω)) G := by
  rw [← massShare_scale (show (2 : ℝ) ^ (p / 2) ≠ 0 by positivity) P
    (fun ω => Spike.movingCost _ _ _ _ _) G]
  refine congrArg (fun f => massShare P f G) (funext fun ω => ?_)
  have hf : 0 < likelihood (D n) (fun i => Y n i ω) 0 := likelihood_pos _ _ _
  rw [momentReport, Atom.directMoment_prior zero_lt_one (R n) p hf, div_one]
  rfl

theorem direct_simulation (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    let ν := weightedPrior (Atom.directPrior 1) (fun x => Atom.localLoss x ^ (p / 2))
    ∀ᶠ n in atTop, ∀ G : Set Ω, |massShare P (momentReport D Y R p n) G -
      Spike.simulated P ν (ProductModel.unitInterval ∩
        {x | Atom.localLoss x ≤ 1 / atomPrecision D R n}) (rowRatio D Y id n) G| < ε := by
  intro ν
  have hw := h.window ht
  have hu := hw.power_records (direct_law hx hd ht)
    (probe_tests_at hx (hw.grows.eventually (eventually_gt_atTop 1)) id _)
    (Atom.direct_volume zero_lt_one) (by positivity) (by norm_num)
    measurableSet_Icc (Atom.directPrior_finite 1) Atom.localLoss_measurable
    (fun x _ => Atom.localLoss_nonneg x) (r := p / 2) (by positivity)
    (Atom.localLoss_finite (by positivity)) hε
  filter_upwards [hu] with n hn G
  rw [momentReport_share]
  exact hn G

theorem moment_shape (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p)
    {X : ℕ → Ω → ℝ}
    (hz : Spike.TracksLoss P ProductModel.unitInterval Atom.localLoss (atomPrecision D R)
      (rowRatio D Y id) X)
    (hx' : x ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n => massShare P (momentReport D Y R p n) {ω | X n ω ≤ x})
      atTop (𝓝 (x ^ ((p + 1) / 2))) := by
  have hw := h.window ht
  have hu := hw.power_shape (direct_law hx hd ht)
    (probe_tests_at hx (hw.grows.eventually (eventually_gt_atTop 1)) id _)
    (Atom.direct_volume zero_lt_one) (by positivity) (by norm_num)
    measurableSet_Icc (Atom.directPrior_finite 1) Atom.localLoss_measurable
    (fun x _ => Atom.localLoss_nonneg x) (r := p / 2) (by positivity)
    (Atom.localLoss_finite (by positivity)) hz hx'
  rw [show (1 / 2 : ℝ) + p / 2 = (p + 1) / 2 by ring] at hu
  exact hu.congr fun n => (momentReport_share _ _ _ _ _ _ _).symm

theorem score_shape (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p)
    (hx' : x ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n => massShare P (momentReport D Y R p n) (eventScore D Y R n x))
      atTop (𝓝 (x ^ ((p + 1) / 2))) :=
  moment_shape hx hd ht h hp (score_tracks hx hd (h.window ht) id _) hx'

theorem risk_shape (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p)
    (hx' : x ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n => massShare P (momentReport D Y R p n) (eventRisk D Y R n x))
      atTop (𝓝 (x ^ ((p + 1) / 2))) :=
  moment_shape hx hd ht h hp (risk_tracks hx hd (h.window ht) id _) hx'

end Rati.SLT.DiscountProbe.Local
