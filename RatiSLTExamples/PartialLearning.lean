/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FixedHellinger
import RatiSLT.StoppingGate
import RatiSLTExamples.DriftingReward

/-! # Three regimes for testing two signals from a binary record

Power probes give full identification or equivalent stream laws.
Letting the first fair action stop probing gives a genuine mixture
of the two regimes, even though the probe goes to zero on all paths.
Unbounded log odds also demonstrate the need for a probability-based
criterion.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}

variable {α t : ℝ}

theorem power_tests_iff (ha : 0 ≤ α) (huv : u ≠ v) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => Channel.TwoState.risk
      ((powerPlan α).pairChannel u (powerPlan α) v n) 1 t) atTop (𝓝 0) ↔ α ≤ 1 / 2 := by
  rw [pair_risk_zero_iff ht, stationary_singular_iff (power_bounded ha) huv]
  refine ⟨fun h => ?_, power_fair⟩
  obtain ⟨s, hs⟩ := h.exists
  exact (power_growing_iff α coord s).mp hs

theorem gated_power_vanishes (ha : 0 < α) (s : Stream) :
    Tendsto (fun i => ((powerPlan α).gated 0).pick i (history coord i s)) atTop (𝓝 0) := by
  have h : Tendsto (fun i => decay α (i + 1)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  by_cases hs : s 0 = true
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    cases i with
    | zero => omega
    | succ i => exact (ite_eq_left hs).symm
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  cases i with
  | zero => omega
  | succ i => exact (ite_eq_right hs).symm

theorem half_identification (ha : α ∈ Ioc (0 : ℝ) (1 / 2)) (huv : u ≠ v) :
    let G := (powerPlan α).gated 0
    (¬ G.actionLaw u ≪ G.actionLaw v) ∧ (¬ G.actionLaw u ⟂ₘ G.actionLaw v) ∧
    Tendsto (fun n => Channel.TwoState.risk (G.pairChannel u G v n) 1 (1 / 2))
      atTop (𝓝 (1 / 4)) := by
  have hb := power_bounded ha.1.le
  have hg := power_fair ha.2
  obtain ⟨hn, hs⟩ := gated_partial hb hg (d := 0) (by simp) huv
  exact ⟨hn, hs, fair_gate_error hb hg huv⟩

theorem increasing_errors {x : ℕ → ℝ} (hx : ∀ i : ℕ, (i : ℝ) ≤ x i) :
    Summable (fun i => choice (x i) false) := by
  refine (summable_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))).of_nonneg_of_le
    (fun i => (choice_pos _ _).le) ?_
  intro i
  rw [← Real.exp_nat_mul, mul_neg_one]
  simp only [choice, Rati.Irrationality.boltzPolicy_apply, Fintype.sum_bool, sign,
    ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
  have he := Real.one_le_exp (le_trans (Nat.cast_nonneg _) (hx i))
  exact (div_le_self (Real.exp_pos _).le (he.trans (le_add_of_nonneg_right
    (Real.exp_pos _).le))).trans (Real.exp_le_exp.mpr (neg_le_neg (hx i)))

/-- A unit gap at every step can coexist with equivalent stream laws. -/
theorem saturation :
    let x := fun i : ℕ => (i : ℝ)
    let y := fun i : ℕ => (i : ℝ) + 1
    (¬Summable fun i => (y i - x i) ^ 2) ∧ streamLaw x ≪ streamLaw y ∧
      streamLaw y ≪ streamLaw x := by
  have hx := increasing_errors (x := fun i => (i : ℝ)) (fun _ => le_rfl)
  have hy := increasing_errors (x := fun i => (i : ℝ) + 1) (fun _ => by linarith)
  exact ⟨by simp [summable_const_iff], summable_errors_ac hx hy, summable_errors_ac hy hx⟩

end Rati.SLT.DiscountProbe.ProbePlan
