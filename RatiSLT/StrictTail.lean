/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TailRange
import RatiSLT.EdgeReport

/-! # From interior responses to ordinary prior tails

At rank zero the posterior gives reciprocal weight to the strict
outer tail. Near the largest feasible reward, normalization makes
that weighting immaterial, uniformly over bounded payoffs.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g : ℝ → ℝ} {a b c x y u l r t ε : ℝ}
  {L : ℕ → ℝ → ℝ} {n : ℕ}
open SignRule
variable {φ : ℕ → ℕ} {p : ℝ}

namespace Tail
variable [IsFiniteMeasure μ] (hμ : μ unitInterval ≠ 0)
include hμ

theorem strict_error (ha : 0 < a) (hr : a < priorRadius μ)
    (hg : AEStronglyMeasurable g (μ.restrict unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict unitInterval, g x ∈ Icc (0 : ℝ) 1) :
    |report μ a g 0 - mean μ a g| ≤ 1 - a / priorRadius μ := by
  let I := (outside a).indicator (fun _ => (1 : ℝ))
  have hR := ha.trans hr
  have hi : IntegrableOn I unitInterval μ :=
    (integrable_const _).indicator (outside_measurable _)
  have he : (∫ x in unitInterval, I x ∂μ) = mass μ a := by
    unfold I
    rw [← value_one, value, integral_indicator (outside_measurable _)]
  have hp : 0 < ∫ x in unitInterval, I x ∂μ := he.symm ▸ (mass_pos hμ).mpr hr
  have hl : ∀ᵐ x ∂μ.restrict unitInterval, a / priorRadius μ * I x ≤ a * outerWeight a x := by
    filter_upwards [(reward_compact hμ).ae_le continuous_abs] with x hx
    by_cases hy : x ∈ outside a
    · unfold I
      rw [indicator_of_mem hy, outerWeight, indicator_of_mem hy, reciprocalWeight,
        mul_one, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (ha.trans hy) hx) ha.le
    simp [I, outerWeight, indicator_of_notMem hy]
  have hu : (fun x => a * outerWeight a x) ≤ᵐ[μ.restrict unitInterval] I := by
    refine ae_of_all _ fun x => ?_
    change a * outerWeight a x ≤ I x
    by_cases hy : x ∈ outside a
    · unfold I
      rw [indicator_of_mem hy, outerWeight, indicator_of_mem hy, reciprocalWeight,
        ← div_eq_mul_inv]
      exact div_le_one_of_le₀ (le_of_lt hy) (ha.trans hy).le
    simp [I, outerWeight, indicator_of_notMem hy]
  have hj := (outer_integrable μ ha).const_mul a
  have hh := integral_mono_ae (hi.const_mul _) hj hl
  rw [integral_const_mul] at hh
  have hu' := posteriorMean_domination hj hi
    (ae_of_all _ fun x => mul_nonneg ha.le (outer_nonneg _ x)) hu
    ((mul_pos (div_pos ha hR) hp).trans_le hh) hg hb
  have hI : posteriorMean μ unitInterval g I = mean μ a g := by
    rw [posteriorMean, he, mean, value, ← integral_indicator (outside_measurable _)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ outside a <;> simp [I, indicator, hx])
  rw [posteriorMean_scale ha.ne', hI, sub_zero, one_mul] at hu'
  rw [report_zero]
  exact hu'.trans (sub_le_sub_left ((le_div_iff₀ hp).mpr hh) _)


theorem strict_cluster (hp : 0 < priorRadius μ)
    (hc : MapClusterPt p (𝓝[<] (priorRadius μ)) (share μ)) :
    MapClusterPt p (𝓝[<] (priorRadius μ)) (fun t => report μ t positiveReward.chance 0) := by
  have ht : Tendsto (fun t => 1 - t / priorRadius μ) (𝓝[<] (priorRadius μ)) (𝓝 0) := by
    have hx : Tendsto id (𝓝[<] (priorRadius μ)) (𝓝 (priorRadius μ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub (hx.div_const (priorRadius μ))
    simpa only [id_eq, div_self hp.ne', sub_self] using hh
  refine mapClusterPt_iff_frequently.mpr fun s hs => ?_
  obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.mp hs
  have hh := hc.frequently (Metric.ball_mem_nhds p (half_pos he))
  have hs' : ∀ᶠ t in 𝓝[<] (priorRadius μ), t ∈ Ioo 0 (priorRadius μ) :=
    Ioo_mem_nhdsLT hp
  refine (hh.and_eventually (hs'.and
    (ht.eventually (gt_mem_nhds (half_pos he))))).mono ?_
  rintro t ⟨h₁, h₂, h₃⟩
  apply hsub
  rw [Metric.mem_ball]
  rw [Real.dist_eq] at h₁ ⊢
  have he' : |report μ t positiveReward.chance 0 - share μ t| < e / 2 :=
    (strict_error hμ h₂.1 h₂.2 positiveReward.measurable.aestronglyMeasurable
      (ae_of_all _ positiveReward.unit)).trans_lt h₃
  exact (abs_sub_le _ (share μ t) _).trans_lt
    ((add_lt_add he' h₁).trans_eq (add_halves _))

end Tail
end Rati.SLT.ProductModel
