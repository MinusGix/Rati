/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MovingDivergence
import RatiSLTExamples.EndpointExponent

/-! # Predictions forced by the average rate

At every location strictly inside the information radius
for an exponent, every predictor achieving the exponent
predicts high with probability tending to one. This pins
down its conditional regret even on moving populations.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {p : unitInterval} {C : ℕ → ℝ} {f : Predictor S} {Vn : ℕ → unitInterval}
    {b u α : ℝ}

theorem forced_low_zero (hi : BoundedInfo S) (hs : Pooled S 1) (hp : 0 < p.val)
    (hb : 0 < b) (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b))
    (hv : Tendsto (fun n => location (C n) (Vn n)) atTop (𝓝 u))
    (hd : (u / b) ^ 2 / 2 < α)
    (hr : PowerDecay S.exposure (predictionRisk S (equalMeanPrior p uniformWeight 0) C f) α) :
    Tendsto (fun n => lowProbability S f n (Vn n)) atTop (𝓝 0) := by
  obtain ⟨k, hk, L, hl, h⟩ := contamination_geometry hi
  have ht := ((critical_window hi hs).of_ratio hs hb he).grows hs
  exact transfer_decay h hs.exposure hk hl
    ((location_zero ht hv).eventually (ge_mem_nhds (half_pos one_pos)))
    (moving_divergence hi hs hb he hv) hd (g := fun n y => 1 - f n y true)
    (fun n y => ⟨sub_nonneg.mpr ((f n y).le_one true), sub_le_self _ ((f n y).nonneg true)⟩)
    (endpoint_exponent hs hp hr)

theorem forced_regret (hi : BoundedInfo S) (hs : Pooled S 1) (hp : 0 < p.val)
    (hb : 0 < b) (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b))
    (hv : Tendsto (fun n => location (C n) (Vn n)) atTop (𝓝 u))
    (hd : (u / b) ^ 2 / 2 < α)
    (hr : PowerDecay S.exposure (predictionRisk S (equalMeanPrior p uniformWeight 0) C f) α) :
    Tendsto (fun n => pointRisk S C f n (Vn n)) atTop (𝓝 (4 * max (u - 1) 0)) := by
  have hz := forced_low_zero hi hs hp hb he hv hd hr
  have hh := (((hv.sub_const 1).max (tendsto_const_nhds (x := (0 : ℝ)))).add
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hv).mul hz)).const_mul 4
  simpa only [pointRisk_eq, mul_zero, add_zero] using hh


def probeFraction (c u : ℝ) : unitInterval :=
  projIcc (0 : ℝ) 1 zero_le_one (u / (1 + c))

theorem probe_location (ht : Tendsto C atTop atTop) (hu : 0 ≤ u) :
    Tendsto (fun n => location (C n) (probeFraction (C n) u)) atTop (𝓝 u) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop u)] with n hn
  have hh : 0 < 1 + C n := by linarith
  have hm : u / (1 + C n) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu hh.le, (div_le_one hh).mpr (by linarith)⟩
  rw [location, probeFraction, projIcc_of_mem _ hm]
  exact (mul_div_cancel₀ _ hh.ne').symm

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
