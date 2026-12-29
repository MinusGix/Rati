/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MovingPopulation

/-! # Every fixed population can have small regret

For diverging prices and finite limiting switch location,
each positive fixed contamination fraction eventually lies
above the moving cutoff. The pure population always lies
below the limiting cutoff.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}
variable {K d q : ℝ}
variable {v : unitInterval} {Vn : ℕ → unitInterval} {z : ℝ}

theorem ActionLimit.one_le (h : ActionLimit S P C z) : 1 ≤ z :=
  ge_of_tendsto h.location_limit (h.valid.mono fun n hn =>
    effectiveLocation_one S (P n) n (zero_le_two.trans hn.2.2))

theorem ActionLimit.fixed (h : ActionLimit S P C z) (ht : Tendsto C atTop atTop)
    (v : unitInterval) :
    Tendsto (fun n => conditionalRisk S (P n) n (C n) v) atTop (𝓝 0) := by
  rcases v.property.1.eq_or_lt with he|he
  · have hv : Tendsto (fun n => location (C n) v) atTop (𝓝 0) := by
      simp only [location, ← he, mul_zero]
      exact tendsto_const_nhds
    simpa [excessCost] using h.risk_below (Vn := fun _ => v) hv
      (zero_lt_one.trans_le h.one_le)
  have hh : Tendsto (fun n => location (C n) v) atTop atTop :=
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) ht)
      |>.atTop_mul_const he
  exact h.risk_above (Vn := fun _ => v) (lt_add_one z) (hh.eventually (eventually_ge_atTop _))

theorem fixed_population_limit (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) (v : unitInterval) :
    Tendsto (fun n => conditionalRisk S p n (C n) v) atTop (𝓝 0) :=
  (critical_action_limit hi hs hp hp' hb he).fixed
    (((critical_window hi hs).of_ratio hs hb he).grows hs) v

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
