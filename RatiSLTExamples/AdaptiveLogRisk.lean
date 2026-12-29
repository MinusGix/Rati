/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MixedMaximum
import RatiSLTExamples.CutoffMaximum
import RatiSLTExamples.CutoffAverage
import RatiSLT.LogarithmicRisk

/-! # The logarithm of the best uniformly consistent regret

An arbitrary sequence of evaluation weights is allowed,
including a pure atom. Every uniformly successful learner
obeys the same bound on the logarithm of risk. The cutoff
prior attains equality to leading order.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {C : ℕ → ℝ} {f : Predictor S} {a : ℝ}

def proxyRisk (S : Schedule) (P : ℕ → unitInterval) (C : ℕ → ℝ) (n : ℕ) :=
  uniformProxy S (P n) n (C n)

theorem proxy_pos (hs : Pooled S 1) (P : ℕ → unitInterval) (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    ∀ᶠ n in atTop, 0 < proxyRisk S P C n := by
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc] with n hn hc'
  exact uniformProxy_pos (P n) hn (zero_le_two.trans hc')

theorem proxy_zero (hi : BoundedInfo S) (hs : Pooled S 1) (P : ℕ → unitInterval)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) (hf : Tendsto (mixedMaximum S C f) atTop (𝓝 0)) :
    Tendsto (proxyRisk S P C) atTop (𝓝 0) := by
  have h := (proxy_floor hi hs P hc hf (by norm_num : (1 : ℝ) < 2)).trans_tendsto
    (varying_zero P hf)
  have hh := h.sqrt
  rw [sqrt_zero] at hh
  refine hh.congr' ?_
  filter_upwards [proxy_pos hs P hc] with n hn
  rw [Real.rpow_two]
  exact sqrt_sq hn.le

theorem uniform_log_bound (hi : BoundedInfo S) (hs : Pooled S 1) (P : ℕ → unitInterval)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) (hf : Tendsto (mixedMaximum S C f) atTop (𝓝 0))
    (ha : 1 < a) :
    ∀ᶠ n in atTop, 0 < varyingRisk S P C f n ∧
      log (varyingRisk S P C f n) / log (proxyRisk S P C n) < a :=
  log_ratio_upper (proxy_zero hi hs P hc hf) (proxy_pos hs P hc)
    (.of_forall fun n => average_nonneg S (P n) C f n) (fun _ => proxy_floor hi hs P hc hf) ha

theorem cutoff_log_limit (hi : BoundedInfo S) (hs : Pooled S 1) (P : ℕ → unitInterval)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => log (varyingRisk S P C (cutoffRule S C) n) /
      log (proxyRisk S P C n)) atTop (𝓝 1) := by
  have hf := (cutoff_zero_iff hi hs hc).mpr ht
  exact log_ratio_limit (proxy_zero hi hs P hc hf) (proxy_pos hs P hc)
    (.of_forall fun n => average_nonneg S (P n) C _ n) (fun _ => proxy_floor hi hs P hc hf)
    (cutoff_proxy hi hs P hc)

theorem cutoff_slack (hi : BoundedInfo S) (hs : Pooled S 1) (P : ℕ → unitInterval)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) (hf : Tendsto (mixedMaximum S C f) atTop (𝓝 0))
    (ha : 1 < a) :
    (fun n => varyingRisk S P C (cutoffRule S C) n ^ a) =o[atTop] varyingRisk S P C f :=
  ((cutoff_proxy hi hs P hc).rpow (zero_lt_one.trans ha).le
    ((proxy_pos hs P hc).mono fun _ h => h.le)).trans_isLittleO
      (power_slack (proxy_zero hi hs P hc hf) (proxy_pos hs P hc)
        (fun _ => proxy_floor hi hs P hc hf) ha)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
