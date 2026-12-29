/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CountableChallenges
import RatiSLT.UniversalRule

/-! # A single prior dominating any list of priors

Give every component positive mass. Integrated regret is
nonnegative and linear in the prior. Learning under the
mixture implies learning under each component separately.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory ProbabilityTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {x : W}
    (ρ : ℕ → ProbabilityMeasure W)

theorem geometric_sum : (∑' j, ENNReal.ofReal (challengeWeight 0 j)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (challengeWeight_pos zero_lt_one j).le)
    (summable_geometric_two' (1 - 0)),
    show (∑' j, challengeWeight 0 j) = 1 - 0 from tsum_geometric_two' _]
  simp

def geometricMixture : ProbabilityMeasure W :=
  ⟨Measure.sum (fun j => ENNReal.ofReal (challengeWeight 0 j) • (ρ j : Measure W)), by
    constructor
    simp [Measure.sum_apply, geometric_sum]⟩

theorem geometric_component (j : ℕ) :
    ENNReal.ofReal (challengeWeight 0 j) • (ρ j : Measure W) ≤
      (geometricMixture ρ : Measure W) :=
  Measure.le_sum (fun j => ENNReal.ofReal (challengeWeight 0 j) • (ρ j : Measure W)) j

theorem geometric_event {s : Set W} (hs : MeasurableSet s) {p : ℝ}
    (hp : ∀ j, (ρ j : Measure W).real s = p) :
    (geometricMixture ρ : Measure W).real s = p := by
  have h (j : ℕ) : (ρ j : Measure W) s = (ρ 0 : Measure W) s := by
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      ((hp j).trans (hp 0).symm)
  change ((Measure.sum (fun j => ENNReal.ofReal (challengeWeight 0 j) •
    (ρ j : Measure W))) s).toReal = _
  rw [Measure.sum_apply _ hs]
  simp_rw [smul_apply, smul_eq_mul, h]
  rw [ENNReal.tsum_mul_right, geometric_sum, one_mul]
  exact hp 0

namespace PricedChoice

variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {d : ∀ n, Y n → ProbDist Bool ℝ} {C : ℕ → ℝ}

theorem mixture_risk {A : Type*} [Fintype A] (Q : LawFamily W A) (q : A → ProbDist Bool ℝ)
    (c : ℝ) (j : ℕ) :
    challengeWeight 0 j * D.ruleRisk Q (ρ j : Measure W) q c ≤
      D.ruleRisk Q (geometricMixture ρ : Measure W) q c := by
  have hi := Q.actionLoss_integrable (π := (geometricMixture ρ : Measure W))
    (D.bounded c).mixed q
  have hu := integral_mono_measure (geometric_component ρ j)
    (.of_forall fun w => Finset.sum_nonneg fun y _ =>
      mul_nonneg ((Q.law w).nonneg y) ((D.bounded c).mixed.nonneg w (q y))) hi
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal
    (challengeWeight_pos zero_lt_one j).le] at hu
  exact hu

theorem component_learns
    (h : Tendsto (fun n => D.ruleRisk (P n) (geometricMixture ρ : Measure W) (d n) (C n))
      atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => D.ruleRisk (P n) (ρ j : Measure W) (d n) (C n)) atTop (𝓝 0) := by
  have ht := h.div_const (challengeWeight 0 j)
  rw [zero_div] at ht
  exact squeeze_zero (fun n => D.ruleRisk_nonneg _ _ _ _) (fun n =>
    (le_div_iff₀' (challengeWeight_pos zero_lt_one j)).mpr (D.mixture_risk ρ _ _ _ j)) ht

end PricedChoice

end Rati.SLT.LawFamily
