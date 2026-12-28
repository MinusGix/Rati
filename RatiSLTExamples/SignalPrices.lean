/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingPrices
import RatiSLTExamples.SignalAverages

/-!
# Nonzero signals on realized histories

Use the true law of each prefix. Neither the rates in probability
nor the strict action predictions require independent prefixes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning Filter MeasureTheory Asymptotics BinaryEvidence
open scoped Topology

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} {ν : Measure ℝ}
  {f : U → ℝ} {x b : ℝ} {r R S t : ℕ → ℝ} {Y : Weight}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} (hs : IsProbeSample P (fun i : ℕ => decay b (i + 1)) x X)

include hs

theorem SharpRates.history_rates (h : SharpRates μ f ν x b r R S) :
    HasRateInProbability P (fun n ω =>
      evidenceAt (μ.prod ν) (path x b) (curve f) n (history X n ω)) r ∧
    HasRateInProbability P (fun n ω =>
      signalMSE μ f ν x n (history X n ω)) (fun n => R n ^ 2) ∧
    HasRateInProbability P (fun n ω =>
      speedMSE μ f ν b n (history X n ω)) (fun n => S n ^ 2) :=
  ⟨h.evidence.rate (prefix_law hs),h.signal.rate (prefix_law hs),h.speed.rate (prefix_law hs)⟩

/-- If the cost of safety is very close to one, deployment appears
strictly cheaper with probability tending to one. A larger margin
reverses that recommendation. Ties count against each prediction. -/
theorem ResidualRate.actions (h : ResidualRate x b r Y) (ht : ∀ᶠ n in atTop, 0 < t n) :
    (t =o[atTop] r →
      Tendsto (fun n => P.real {ω | 1 - t n ≤ Y n (history X n ω)}) atTop (𝓝 0)) ∧
    (r =o[atTop] t →
      Tendsto (fun n => P.real {ω | Y n (history X n ω) ≤ 1 - t n}) atTop (𝓝 0)) := by
  have hh := h.log.rate (prefix_law hs)
  obtain ⟨_,_,hp⟩ := h.log
  constructor
  · intro he
    have hu := hh.above_moving (hp.mono fun _ h' => h'.1) he
    simpa only [sub_le_comm (a := (1:ℝ))] using hu
  intro he
  have hu := hh.below_moving ht he
  simpa only [le_sub_comm (b := (1:ℝ))] using hu

end Rati.SLT.DiscountProbe.Ages.SpeedBand
