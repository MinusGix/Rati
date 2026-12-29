/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FisherDensity
import RatiSLT.FisherCoverage
import RatiSLT.EdgeWeight

/-! # Approximation of the full reward posterior at a nonzero signal

For each fixed reward magnitude, the normalized slice approaches
zero below the signal and reciprocal weight above it. On the
boundary we keep the actual one-sided probability. The uniform
density estimate near zero allows any finite reward prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Fisher
open MeasureTheory Set Filter Real
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w x y z r b c : ℝ}
variable {D : Design} {A : (n : ℕ) → Fin n → Bool} {n : ℕ}
  {g f : ℝ → ℝ}
open ProbabilityTheory
open ProductModel
open ProductModel.Edge
variable {μ : Measure ℝ}

def marginal (D : Design) (A : (n : ℕ) → Fin n → Bool) (n : ℕ) :=
  sliceWeight (likelihood (D n) (A n))

def share (D : Design) (A : (n : ℕ) → Fin n → Bool) (u : ℝ) (n : ℕ) :=
  probability (D n) (A n) 1 (Icc (-|u|) |u|)

def approximation (D : Design) (A : (n : ℕ) → Fin n → Bool) (u : ℝ) (n : ℕ) :=
  Edge.weight |u| (share D A u n)

theorem share_eq (D : Design) (A : (n : ℕ) → Fin n → Bool) (u : ℝ) (n : ℕ) :
    share D A u n = radial (likelihood (D n) (A n)) |u| := by
  simp only [share, radial, probability, Pi.one_apply, one_mul]

theorem share_mem (D : Design) (A : (n : ℕ) → Fin n → Bool) (hu : |u| ≤ 1) (n : ℕ) :
    share D A u n ∈ Icc (0 : ℝ) 1 := by
  rw [share_eq]
  exact radial_mem (continuous_likelihood _ _) (likelihood_pos _ _) ⟨abs_nonneg _, hu⟩

theorem marginal_eq (D : Design) (A : (n : ℕ) → Fin n → Bool)
    (hx : x ∈ ProductModel.unitInterval) (hn : x ≠ 0) (n : ℕ) :
    marginal D A n x = reciprocalWeight x *
      probability (D n) (A n) 1 (Icc (-|x|) |x|) := by
  rw [marginal, sliceWeight_radial _ hx hn]
  simp only [radial, probability, Pi.one_apply, one_mul]

theorem marginal_pos (D : Design) (A : (n : ℕ) → Fin n → Bool) (n : ℕ) (x : ℝ) :
    0 < marginal D A n x :=
  sliceWeight_pos (continuous_likelihood _ _) (likelihood_pos _ _) _

theorem marginal_continuous (D : Design) (A : (n : ℕ) → Fin n → Bool) (n : ℕ) :
    Continuous (marginal D A n) := sliceWeight_continuous (continuous_likelihood _ _)

namespace Regular
variable (h : Regular D A u) (hu : u ≠ 0)
include h hu

theorem marginal_zero : Tendsto (fun n => marginal D A n 0) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.slice_small hu (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (marginal_pos _ _ _ _)]
  exact (hn 0 (by rw [abs_zero]; positivity)).trans_lt (half_lt_self hε)

theorem pointwise (hx : x ∈ ProductModel.unitInterval) :
    Tendsto (fun n => marginal D A n x - approximation D A u n x) atTop (𝓝 0) := by
  rcases lt_trichotomy |x| |u| with hh | hh | hh
  · simp only [approximation, Edge.lt hh, sub_zero]
    rcases eq_or_ne x 0 with rfl | hn
    · exact h.marginal_zero hu
    have ht := (h.inner (LocalPrior.flat _) (abs_nonneg x) hh).const_mul (reciprocalWeight x)
    simpa only [marginal_eq _ _ hx hn, mul_zero] using ht
  · have hn := abs_pos.mp (hh.trans_gt (abs_pos.mpr hu))
    simp only [marginal_eq _ _ hx hn, approximation, Edge.eq hh, hh, share,
      mul_comm (reciprocalWeight x), sub_self]
    exact tendsto_const_nhds
  have hn := abs_pos.mp ((abs_nonneg _).trans_lt hh)
  have ht := ((h.outer (LocalPrior.flat _) hh).const_mul (reciprocalWeight x)).sub_const
    (reciprocalWeight x)
  simpa only [marginal_eq _ _ hx hn, approximation, Edge.gt hh, mul_one, sub_self] using ht

theorem marginal_bound :
    ∀ᶠ n in atTop, ∀ x ∈ ProductModel.unitInterval, |marginal D A n x| ≤ (|u| / 2)⁻¹ := by
  have hp := half_pos (abs_pos.mpr hu)
  filter_upwards [h.slice_small hu (inv_pos.mpr hp)] with n hn x hx
  rw [abs_of_pos (marginal_pos _ _ _ _)]
  rcases le_or_gt |x| (|u| / 2) with hh | hh
  · exact hn x hh
  have h₁ := abs_pos.mp (hp.trans hh)
  exact (sliceWeight_bounds (continuous_likelihood _ _) (likelihood_pos _ _) hx h₁).2.trans
    (inv_anti₀ hp hh.le)

variable [IsFiniteMeasure μ]

theorem integrated_marginal (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ x in ProductModel.unitInterval,
      |marginal D A n x - approximation D A u n x| ∂μ) atTop (𝓝 0) := by
  refine integrated_error_zero (U := marginal D A) (V := approximation D A u)
    (Eventually.of_forall fun _ => (marginal_continuous _ _ _).aestronglyMeasurable)
    (Eventually.of_forall fun _ => (Edge.measurable _ _).aestronglyMeasurable)
    (integrable_const ((|u| / 2)⁻¹)) ?_ ?_ ?_
  · filter_upwards [h.marginal_bound hu] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hn x hx
  · refine Eventually.of_forall fun n => ae_of_all _ fun x => ?_
    have hs := share_mem D A h.interior.le n
    rw [approximation, abs_of_nonneg (Edge.nonneg hs.1 _ _)]
    exact (Edge.bound (abs_pos.mpr hu) hs _).trans
      (inv_anti₀ (half_pos (abs_pos.mpr hu)) (half_le_self (abs_nonneg _)))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with _ hx using h.pointwise hu hx

/-- Total variation control of the posterior even when the
fraction of boundary mass fails to converge. -/
theorem posterior_reward (ho : 0 < outerMass μ |u|) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ g : ℝ → ℝ,
      AEStronglyMeasurable g (μ.restrict ProductModel.unitInterval) →
      (∀ᵐ x ∂μ.restrict ProductModel.unitInterval, |g x| ≤ 1) →
      |posteriorMean μ ProductModel.unitInterval g
        (ScaleIdentity.slice (likelihood (D n) (A n))) -
        posteriorMean μ ProductModel.unitInterval g (approximation D A u n)| < ε := by
  intro ε hε
  have hs := share_mem D A h.interior.le
  have ht := posteriorMean_uniform
    (U := marginal D A) (V := approximation D A u) (S := ProductModel.unitInterval)
    (Eventually.of_forall fun _ => (marginal_continuous _ _ _).integrableOn_Icc)
    (Eventually.of_forall fun n => Edge.integrable μ (abs_pos.mpr hu) (hs n))
    (Eventually.of_forall fun n => ae_of_all _ (Edge.nonneg (hs n).1 _))
    ho (Eventually.of_forall fun n => by
      rw [approximation, Edge.total _ (abs_pos.mpr hu)]
      exact le_add_of_nonneg_right (mul_nonneg (hs n).1 (edgeMass_nonneg _ _)))
    (h.integrated_marginal hu μ) ε hε
  filter_upwards [ht] with n hn g hg hb
  rw [← sliceWeight_posterior (continuous_likelihood _ _) (likelihood_pos _ _)]
  exact hn g hg hb

theorem posterior_cost (ho : 0 < outerMass μ |u|) :
    Tendsto (fun n => priorCost μ (ScaleIdentity.slice (likelihood (D n) (A n))) -
      priorCost μ (approximation D A u n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.posterior_reward hu ho ε hε] with n hn
  rw [Real.dist_eq, sub_zero]
  refine hn (fun x => x ^ 2) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [abs_of_nonneg (sq_nonneg x)]
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2

end Regular
end Rati.SLT.DiscountProbe.Fisher
