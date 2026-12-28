/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionAverage
import RatiSLT.PosteriorRisk

/-!
# Prior-averaged reward recovery

The same effective strength controls a posterior draw and the posterior
mean when the truth is itself sampled uniformly. This is a statement
about averaging over truths, distinct from the singular rate at zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open Rati.Learning BinaryRegression MeasureTheory Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Intervention ι)

def experiment (z : ℝ × ℝ) := law (D.logits z.1 z.2)

theorem continuous_experiment (a : ι → Bool) : Continuous (fun z => D.experiment z a) :=
  (continuous_law a).comp (show Continuous (fun z : ℝ × ℝ => D.logits z.1 z.2) by
    unfold logits mismatch; fun_prop)

theorem moments (a : ι → Bool) :
    PosteriorRisk.Moments volume square Prod.fst (fun z => D.experiment z a) :=
  .of_compact compact_square continuous_fst (D.continuous_experiment a) (fun _ => (law_pos _ _).le)

def bayes := PosteriorRisk.report volume square Prod.fst D.experiment

theorem bayes_optimal (est : (ι → Bool) → ℝ) : D.averageRisk D.bayes ≤ D.averageRisk est :=
  div_le_div_of_nonneg_right (PosteriorRisk.optimal D.moments est) (by norm_num)

theorem bayes_bounds :
    1 / (4096 * D.rewardScale) ≤ D.averageRisk D.bayes ∧
    D.averageRisk D.bayes ≤ (32 + 2 / curvature ^ 2) / D.rewardScale := by
  obtain ⟨est, _, he⟩ := D.minimax_upper
  refine ⟨D.average_lower _, (D.bayes_optimal est).trans ?_⟩
  let C := (32 + 2 / curvature ^ 2) / D.rewardScale
  have h : (∫ z in square, D.risk est z.1 z.2) ≤ ∫ _z in square, C :=
    setIntegral_mono_on ((D.continuous_risk est).continuousOn.integrableOn_compact compact_square)
      (continuous_const.continuousOn.integrableOn_compact compact_square)
      compact_square.measurableSet (fun z hz => he _ _ (square_mem.mp hz).1 (square_mem.mp hz).2)
  unfold averageRisk
  refine (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  rw [setIntegral_const, Measure.real, square, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc]
  norm_num [C]

/-- Mean posterior squared error when the truth is drawn from the
uniform prior and the observation is drawn from the specified law. -/
def posteriorError := PosteriorRisk.drawRisk volume square Prod.fst D.experiment / 4

theorem posteriorError_eq : D.posteriorError = 2 * D.averageRisk D.bayes := by
  rw [posteriorError, PosteriorRisk.drawRisk_eq D.moments, mul_div_assoc]
  rfl

theorem posteriorError_bounds :
    1 / (2048 * D.rewardScale) ≤ D.posteriorError ∧
    D.posteriorError ≤ (64 + 4 / curvature ^ 2) / D.rewardScale := by
  rw [D.posteriorError_eq]
  obtain ⟨h₁, h₂⟩ := D.bayes_bounds
  exact ⟨(le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 2)),
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)⟩

theorem posteriorError_tendsto_iff {I : ℕ → Type*} [∀ n, Fintype (I n)]
    [∀ n, DecidableEq (I n)] (Q : ∀ n, Intervention (I n)) :
    Tendsto (fun n => (Q n).posteriorError) atTop (𝓝 0) ↔
    Tendsto (fun n => (Q n).rewardScale) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.mpr fun B => ?_
    let C := max 1 B
    have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [h.eventually (gt_mem_nhds (show 0 < 1 / (2048 * C) by positivity))]
      with n hn
    have hp := (Q n).rewardScale_pos
    have hu := (Q n).posteriorError_bounds.1.trans_lt hn
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul,
      mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2048)] at hu
    exact (le_max_right 1 B).trans hu.le
  · intro h
    have ht := h.inv_tendsto_atTop.const_mul (64 + 4 / curvature ^ 2)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
    · exact fun n => (by have := (Q n).rewardScale_pos; positivity :
        0 ≤ 1 / (2048 * (Q n).rewardScale)).trans (Q n).posteriorError_bounds.1
    · intro n
      simpa only [div_eq_mul_inv, Pi.inv_apply] using (Q n).posteriorError_bounds.2

end Rati.SLT.DiscountProbe.Intervention
