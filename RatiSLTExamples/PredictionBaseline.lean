/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionBounds
import RatiSLT.PooledThreshold
import RatiSLT.BinaryBaseline

/-! # Absolute and relative prediction regret for arbitrary costs

Let the price vary without any upper or positive lower bound.
Divide by the exact price of deciding without data to ask
whether learning removes almost all of the original risk.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics
local instance : Nonempty Population := ⟨neutral⟩

def baseline (c : ℝ) := 4*c / (1+c)

def relative (S : Schedule) (n : ℕ) (c : ℝ) := risk S n c / baseline c

theorem baseline_pos (hc : 0 < c) : 0 < baseline c := by unfold baseline; positivity

theorem baseline_eq (hc : 0 < c) : baseline c = (4*c)*4 / (4*c+4) := by
  have hh : 0 < 4*c+4 := by positivity
  unfold baseline
  field_simp
  ring

theorem risk_le_baseline (S : Schedule) (n : ℕ) (hc : 0 < c) :
    risk S n c ≤ baseline c := by
  have : Nonempty (ProbabilityMeasure Population) := ⟨⟨Measure.dirac neutral, inferInstance⟩⟩
  rw [baseline_eq hc]
  exact (S.pooledFamily n).binary_baseline_upper (bounded_regret (utility_continuous c))
    (by positivity) (by norm_num) (gap_range hc)

theorem baseline_le_risk (S : Schedule) (n : ℕ) (hc : 0 < c) :
    baseline c * (1 - tvDist (S.pooled n (point high)) (S.pooled n (point low))) ≤ risk S n c := by
  rw [baseline_eq hc]
  have hl : gap c (point low) = -(4 * c) := by rw [gap_point]; norm_num [atSignal, low]; ring
  have hu : gap c (point high) = 4 := by rw [gap_point]; norm_num [atSignal, high]; ring
  exact (S.pooledFamily n).binary_baseline_lower (bounded_regret (utility_continuous c))
    (by positivity) (by norm_num) (x := point high) (y := point low) hu.ge hl.le

theorem baseline_zero (S : Schedule) (hc : 0 < c) : risk S 0 c = baseline c := by
  refine le_antisymm (risk_le_baseline S 0 hc) ?_
  have hh := baseline_le_risk S 0 hc
  have he : S.pooled 0 (point high) = S.pooled 0 (point low) := by
    ext a
    simp [Schedule.pooled, accumulated, ProbDist.pi_apply]
  rwa [he, tvDist_self, sub_zero, mul_one] at hh

theorem relative_mem (S : Schedule) (n : ℕ) (hc : 0 < c) :
    relative S n c ∈ Icc (0 : ℝ) 1 := by
  have : Nonempty (ProbabilityMeasure Population) := ⟨⟨Measure.dirac neutral, inferInstance⟩⟩
  have hn : 0 ≤ risk S n c := (S.pooledFamily n).worstRisk_nonneg
    (bounded_regret (utility_continuous _))
  exact ⟨div_nonneg hn (baseline_pos hc).le, (div_le_one (baseline_pos hc)).mpr
    (risk_le_baseline S n hc)⟩

theorem crossing_bounds (S : Schedule) (n : ℕ) (c : ℝ) :
    S.crossing n (gap c) / 8 ≤ risk S n c ∧ risk S n c ≤ 2 * S.crossing n (gap c) :=
  S.binary_bounds (u := utility c) n (continuous_gap c) (affine_gap c)

theorem crossing_rate (S : Schedule) (C : ℕ → ℝ) :
    (fun n => risk S n (C n)) =Θ[atTop] fun n => S.crossing n (gap (C n)) :=
  S.binary_rate (U := fun n => utility (C n)) (fun _ => continuous_gap _) (fun _ => affine_gap _)

theorem relative_iff (S : Schedule) (hc : ∀ᶠ n in atTop, 0 < C n) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ K > 0, ∀ᶠ n in atTop, ∀ μ ν, ε * baseline (C n) ≤ gap (C n) μ →
        gap (C n) ν ≤ -(ε * baseline (C n)) → K < S.contrast n μ ν :=
  S.binary_separation (U := fun n => utility (C n)) (b := fun n => baseline (C n))
    (fun _ => continuous_gap _) (fun _ => affine_gap _) (hc.mono fun _ hn => baseline_pos hn)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
