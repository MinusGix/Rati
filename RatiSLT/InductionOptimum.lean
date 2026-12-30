/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionPosterior

/-!
# Optimal prior mass and the constant term in one-share profit

Positive prior mass on exact fits bounds all funded settled profits.
With zero mass, buying a share per day earns arbitrarily much. Under a
sharp volume law the centered profit has a limit. It includes a correction
for the entire sequence of one-step discounts.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Filter MeasureTheory SingularLearningTheory
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
    {K : W → ℝ} {l m : ℝ}

namespace Volume

variable (h : Volume μ S K l m)
include h

theorem limit : Tendsto (Z μ S K) atTop (𝓝 ((μ.restrict S).real {w | K w = 0})) := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using h.finite.lt_top⟩
  have hT : MeasurableSet {w | K w = 0} := measurableSet_eq_fun h.measurable measurable_const
  rw [← integral_indicator_one hT]
  have hm := h.measurable
  unfold Z laplaceIntegral
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => by fun_prop) (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem h.region] with w hw
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (Nat.cast_nonneg _) (h.nonneg w hw)
  · filter_upwards [ae_restrict_mem h.region] with w hw
    rcases (h.nonneg w hw).eq_or_lt with e|e
    · simp [← e]
    · simpa [Set.indicator, e.ne', Function.comp_def] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const e)

theorem atom_iff :
    (∃ q, Efficient q ∧ Settled (missing (Z μ S K)) q) ↔
      (μ.restrict S) {w | K w = 0} = 0 := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using h.finite.lt_top⟩
  rw [efficient_settled_iff h.evidence.nonneg, h.evidence.finite_iff,
    ← measureReal_eq_zero_iff]
  constructor
  · intro no
    apply le_antisymm _ measureReal_nonneg
    by_contra! hp
    refine no ⟨_, hp, fun n => ?_⟩
    exact le_of_tendsto h.limit ((eventually_ge_atTop n).mono
      fun _ hn => antitone_nat_of_succ_le h.evidence.step hn)
  · rintro eq ⟨a, ha, hn⟩
    have ht := ge_of_tendsto h.limit (Eventually.of_forall hn)
    linarith

theorem centered {c : ℝ} (hc : 0 < c) (sharp : HasLLCOn μ S K l m c) :
    Tendsto (fun n => profit (missing (Z μ S K)) (fun _ => 1) n -
      (l * Real.log n - (m-1) * Real.log (Real.log n))) atTop
      (𝓝 (Real.log (Z μ S K 0) - (∑' i, excess (Z μ S K) i) -
        Real.log (c * Real.Gamma (l+1)))) := by
  have ha := (h.evidence.summable_excess h.square_sum).hasSum.tendsto_sum_nat
  have hz := (sharp.log_laplace_tendsto hc h.measurable.aemeasurable
    ((ae_restrict_mem h.region).mono h.nonneg) h.finite).comp tendsto_natCast_atTop_atTop
  refine ((tendsto_const_nhds (x := Real.log (Z μ S K 0)) |>.sub ha).sub hz).congr fun n => ?_
  rw [h.evidence.excess_sum,
    Real.log_div (h.evidence.pos 0).ne' (h.evidence.pos n).ne']
  simp only [Function.comp_apply, Z, laplaceIntegral]
  ring

end Volume

end Rati.SLT.Disclosure
