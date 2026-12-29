/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFittedLimit
import Rati.Condensation.ParityDistortionNumbers

/-!
# Saving an eighth at the gate's prediction accuracy

A finite comparison at the crossing. The same deterministic table
meets the gate's error at every noise and preserves the complete
experiment for a user studying the noise.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Fitted
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Universal Distortion Priority

theorem crossing_bound :
    ((1000:ℕ):ℝ) * Distortion.cost crossingNoise.p ((1/2) * crossingNoise.p) + bound 1000 <
      (7/8) * (1000 * optimum crossingNoise) := by
  rw [optimum_eq_pinScore,crossing_score,bound,one_div,inv_mul_eq_div]
  change ((1000:ℕ):ℝ) * Distortion.cost star.p (star.p/2) + _ < _
  norm_num
  linarith only [thousand_fee,gate_at_star.2,Trial.peak_short.1.1]

set_option maxRecDepth 2500 in
theorem thousand :
    ∃ s : Input 1000 → Input 1000, Meets s (1/2) (bound 1000) ∧
      (∀ (x : Noise) i, forecasts s x i ≤ 1000 * (x.p/2)) ∧
      ∀ {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V),
        bill s μ ν crossingNoise < (7/8) * (1000 * optimum crossingNoise) := by
  obtain ⟨s,h⟩ := fitted (n:=1000) (c:=1/2) (by decide) (by norm_num)
  refine ⟨s,h,fun x i => ?_,fun {_ _} _ _ μ ν => ?_⟩
  · have a := ((h (Masks.uniform Bool) (Masks.uniform Bool)).2.2 x).1 i
    simpa only [one_div,inv_mul_eq_div,Nat.cast_ofNat] using a
  exact ((h μ ν).2.2 crossingNoise).2.2.trans_lt crossing_bound

end Rati.Condensation.NoisyParity.Words.Fitted
