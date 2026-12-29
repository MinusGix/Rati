/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorSelection
import RatiSLT.EdgeWeight
import RatiSLT.SliceSeparation

/-! # The largest reward magnitude in the prior

If every feasible reward is too small or just reaches the signal,
posterior square cost tends to the largest supported square. A
continuous payoff only needs to agree on maximizing rewards that
actually belong to the support.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g w : ℝ → ℝ} {x y a b c C : ℝ}
  {L K : ℕ → ℝ → ℝ} {n : ℕ}
variable {r p q : ℝ}
variable {l u v ε : ℝ}
open Edge

def priorRadius (μ : Measure ℝ) := priorMax μ unitInterval abs

theorem reward_compact (hμ : μ unitInterval ≠ 0) : CompactPrior μ unitInterval :=
  ⟨isCompact_Icc, hμ⟩

theorem priorRadius_mem (hμ : μ unitInterval ≠ 0) : priorRadius μ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨x, hx, he⟩ := (reward_compact hμ).attains continuous_abs
  rw [priorRadius, ← he]
  exact ⟨abs_nonneg _, abs_le.mpr ((reward_compact hμ).subset hx)⟩

theorem lt_priorRadius (hμ : μ unitInterval ≠ 0) :
    r < priorRadius μ ↔ μ (outside r ∩ unitInterval) ≠ 0 := by
  rw [priorRadius, (reward_compact hμ).lt_max_iff continuous_abs,
    ← Measure.restrict_apply (outside_measurable r)]
  rfl

theorem priorRadius_pos (hμ : μ unitInterval ≠ 0) :
    0 < priorRadius μ ↔ OffZero μ := by
  have he : outside 0 ∩ unitInterval = unitInterval \ {0} := by
    ext x
    simp [outside, abs_pos, and_comm]
  rw [lt_priorRadius hμ, he, OffZero]

theorem outer_radius_iff [IsFiniteMeasure μ] (hμ : μ unitInterval ≠ 0) (hr : 0 < r) :
    0 < outerMass μ r ↔ r < priorRadius μ :=
  (outer_pos hr).trans (lt_priorRadius hμ).symm

namespace RadialSelection
variable (h : RadialSelection L r) (hμ : μ unitInterval ≠ 0) (hr : priorRadius μ ≤ r)
include h hμ hr

theorem selects : SelectsMaximum μ unitInterval abs (fun n => slice (L n)) := by
  refine ⟨reward_compact hμ, continuous_abs, fun n => continuous_slice (h.cont n),
    fun n => slice_positive (h.cont n) (h.pos n), fun a b ha hb ε he => ?_⟩
  by_cases hn : 0 ≤ a
  · filter_upwards [h.gap a b hn ha (hb.le.trans hr) ε he] with n hh x hx y hy h₁ h₂
    exact hh x y h₁ h₂ (abs_le.mpr ((reward_compact hμ).subset hy))
  exact Eventually.of_forall fun _ x _ _ _ h₁ => (hn ((abs_nonneg x).trans h₁)).elim

variable [IsFiniteMeasure μ]

theorem payoff (hg : Continuous g)
    (he : ∀ x ∈ (μ.restrict unitInterval).support, |x| = priorRadius μ → g x = c) :
    Tendsto (fun n => posteriorMean μ unitInterval g (slice (L n))) atTop (𝓝 c) :=
  (h.selects hμ hr).payoff hg he

theorem continuous_radius (hg : Continuous g) :
    Tendsto (fun n => posteriorMean μ unitInterval (fun x => g |x|) (slice (L n)))
      atTop (𝓝 (g (priorRadius μ))) :=
  h.payoff hμ hr (hg.comp continuous_abs) fun _ _ he => congrArg g he

theorem cost :
    Tendsto (fun n => priorCost μ (slice (L n))) atTop (𝓝 (priorRadius μ ^ 2)) :=
  h.payoff hμ hr (g := fun x => x ^ 2) (by fun_prop) fun x _ he => by rw [← he, sq_abs]

end RadialSelection
end Rati.SLT.ProductModel
