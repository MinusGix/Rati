/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ChannelProjection
import Rati.Condensation.SignedLift
import Rati.Learning.Precompose

/-!
# A refinement that changes neither reports nor the target

Averaging a proposed instrument over each visible state preserves
the error guarantee. Conversely, repeating a row of an instrument
costs no information when the two reports agree on that fibre.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F D X : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {p : F → E} {x : Bool → E → X}
    {K : Channel E D ℝ} {v t : ℝ}

def onStates (K : Channel E D ℝ) (p : F → E) : Channel F D ℝ :=
  ⟨K.kernel ∘ p⟩

theorem onStates_average (K : Channel E D ℝ) (h : ν.Push μ p) :
    (onStates K p).comp h.conditional = K := by
  ext a d
  exact h.conditional_fixed a (fun i => K i d)

variable [Nonempty D]

theorem region_average (x : Bool → E → X) (h : ν.Push μ p) {L : Channel F D ℝ}
    (r : Region ν (fun i => x i ∘ p) L v t) : Region μ x (L.comp h.conditional) v t := by
  obtain ⟨M,c,a⟩ := r.realize
  have l := (projection_exact x h M).mp c
  refine region_iff_exact.mpr ⟨_,l.mono (sub_le_self _ (loss_nonneg h M)),fun e => ?_⟩
  exact (Channel.tvDist_precomp _ _ _ e).trans
    (((h.conditional e).expect_mono a).trans_eq ((h.conditional e).expect_const t))

theorem region_repeated (x : Bool → E → X) (K : Channel E D ℝ) (h : ν.Push μ p) :
    Region ν (fun i => x i ∘ p) (onStates K p) v t ↔ Region μ x K v t := by
  constructor
  · intro c
    simpa only [onStates_average K h] using region_average x h c
  intro c
  obtain ⟨L,l,a⟩ := c.realize
  refine region_iff_exact.mpr ⟨onStates L p,(projection_exact x h _).mpr ?_,fun b => a (p b)⟩
  have e : loss h (onStates L p) = 0 :=
    (loss_iff h _).mpr (fun _ _ eq => congrArg L.kernel eq)
  rwa [onStates_average,e,sub_zero]

theorem price_repeated (x : Bool → E → X) (K : Channel E D ℝ) (h : ν.Push μ p)
    (t : ℝ) : minimumPrice ν (fun i => x i ∘ p) (onStates K p) t = minimumPrice μ x K t := by
  simp only [minimumPrice,region_repeated x K h]

end Rati.Condensation.TwoReader.Experiment
