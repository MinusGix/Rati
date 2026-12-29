/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.AdaptiveLogRisk
import RatiSLTExamples.UniformExponent

/-! # One learner attains every feasible power of decay

Choose any positive reference scale. At any moving prices
and evaluation weights, a power is feasible with uniform
success exactly when the cutoff rule achieves it.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {C : ℕ → ℝ} {f : Predictor S} {p : unitInterval} {a b : ℝ}

variable {T : ℕ → ℝ}

theorem proxy_decay (hi : BoundedInfo S) (hs : Pooled S 1) (P : ℕ → unitInterval)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) (hf : Tendsto (mixedMaximum S C f) atTop (𝓝 0))
    (ht : ∀ᶠ n in atTop, 0 < T n) (hr : PowerDecay T (varyingRisk S P C f) a) :
    PowerDecay T (proxyRisk S P C) a :=
  hr.of_powers ht ((proxy_pos hs P hc).mono fun _ h => h.le)
    (fun _ => proxy_floor hi hs P hc hf)

theorem adaptive_exponent (hi : BoundedInfo S) (hs : Pooled S 1) (P : ℕ → unitInterval)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) (ht : ∀ᶠ n in atTop, 0 < T n) :
    (∃ f : Predictor S, PowerDecay T (varyingRisk S P C f) a ∧
      Tendsto (mixedMaximum S C f) atTop (𝓝 0)) ↔
    Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0) ∧
      PowerDecay T (proxyRisk S P C) a := by
  constructor
  · rintro ⟨f, hr, hf⟩
    exact ⟨resolution_necessary hi hs hc hf, proxy_decay hi hs P hc hf ht hr⟩
  rintro ⟨hx, hr⟩
  exact ⟨cutoffRule S C, hr.of_isBigO (cutoff_proxy hi hs P hc),
    (cutoff_zero_iff hi hs hc).mpr hx⟩

theorem cutoff_universal (hi : BoundedInfo S) (hs : Pooled S 1) (P : ℕ → unitInterval)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) (ht : ∀ᶠ n in atTop, 0 < T n) :
    (∃ f : Predictor S, PowerDecay T (varyingRisk S P C f) a ∧
      Tendsto (mixedMaximum S C f) atTop (𝓝 0)) ↔
    PowerDecay T (varyingRisk S P C (cutoffRule S C)) a ∧
      Tendsto (mixedMaximum S C (cutoffRule S C)) atTop (𝓝 0) := by
  refine ⟨fun h => ?_, fun h => ⟨_, h⟩⟩
  obtain ⟨hx, hr⟩ := (adaptive_exponent hi hs P hc ht).mp h
  exact ⟨hr.of_isBigO (cutoff_proxy hi hs P hc), (cutoff_zero_iff hi hs hc).mpr hx⟩

theorem cutoff_critical (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    PowerDecay S.exposure
      (predictionRisk S (equalMeanPrior p uniformWeight 0) C (cutoffRule S C))
      (min (1 / 2) (1 / (2 * b ^ 2))) ∧
    Tendsto (mixedMaximum S C (cutoffRule S C)) atTop (𝓝 0) := by
  have ht := ((critical_window hi hs).of_ratio hs hb he).grows hs
  exact (cutoff_universal hi hs (fun _ => p) (ht.eventually (eventually_ge_atTop 2))
    (hs.exposure.eventually (eventually_gt_atTop 0))).mp
      ((uniform_exponent hi hs hp hp' hb he).mpr le_rfl)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
