/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SimulatedShape

/-! # Contribution of low reported losses to a mean posterior moment

Weighting by the r-th power of discrepancy adds r to the exponent
of the observed distribution, just as it does for latent draws.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open Rati.Learning
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K g : W → ℝ} {F : ℕ → Ω → W → ℝ}
  {T R U J : ℕ → ℝ} {l m u v a b c B r d : ℝ}

namespace Window

variable (hw : Window l m T R U J)
include hw

theorem power_records (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCOn μ S K l m c) (hc : 0 < c) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hr : 0 ≤ r)
    (hν : weightedPrior μ (fun w => K w ^ r) S ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    let ν := weightedPrior μ (fun w => K w ^ r)
    ∀ᶠ n in atTop, ∀ G : Set Ω,
      |massShare P (fun ω => movingCost μ ν S (R n) (F n ω)) G -
        simulated P ν (S ∩ {w | K w ≤ 1 / J n}) (F n) G| < ε :=
  hw.record_uniform h htest (hm.hasLLCExponentsOn hc) hl hS hμ hK h₀ (hK.pow_const _) hν
    zero_le_one (fun w hw => ⟨Real.rpow_nonneg (h₀ w hw) r, (one_mul _).ge⟩) hr
    (weightedPrior_constant hm hl hS hμ hK h₀ hr) (by positivity) hε

theorem power_shape (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCOn μ S K l m c) (hc : 0 < c) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hr : 0 ≤ r)
    (hν : weightedPrior μ (fun w => K w ^ r) S ≠ ⊤)
    {X : ℕ → Ω → ℝ} (hz : TracksLoss P S K J F X)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n => massShare P (fun ω =>
      movingCost μ (weightedPrior μ (fun w => K w ^ r)) S (R n) (F n ω))
      {ω | X n ω ≤ x}) atTop (𝓝 (x ^ (l + r))) :=
  hw.record_shape h htest (hm.hasLLCExponentsOn hc) hl hS hμ hK h₀ (hK.pow_const _) hν
    zero_le_one (fun w hw => ⟨Real.rpow_nonneg (h₀ w hw) r, (one_mul _).ge⟩) hr
    (weightedPrior_constant hm hl hS hμ hK h₀ hr) (by positivity) hz hx

end Window
end Rati.SLT.Spike
