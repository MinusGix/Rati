/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorConcentration

/-! # Posterior normalization for a latent amplitude

A normalized product likelihood approaches 1/|x| away from zero.
Domination gives convergence when the reciprocal is integrable.
Fatou's lemma proves divergence in every remaining case.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {x : ℝ} {K : ℕ → ℝ → ℝ}

structure SliceLimit (K : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ n, Continuous (K n)
  pos : ∀ n x, 0 < K n x
  bound : ∀ n x, x ∈ unitInterval → x ≠ 0 → K n x ≤ reciprocalWeight x
  away : ∀ x ∈ unitInterval, x ≠ 0 → Tendsto (fun n => K n x) atTop (𝓝 (reciprocalWeight x))
  peak : Tendsto (fun n => K n 0) atTop atTop

def sliceMass (μ : Measure ℝ) (K : ℕ → ℝ → ℝ) (n : ℕ) := ∫ x in unitInterval, K n x ∂μ

namespace SliceLimit
variable (hs : SliceLimit K)
include hs

theorem finite (hf : inverseMass μ ≠ ∞) :
    Tendsto (sliceMass μ K) atTop (𝓝 (∫ x in unitInterval, reciprocalWeight x ∂μ)) := by
  obtain ⟨hz, hi⟩ := inverseMass_finite.mp hf
  refine tendsto_integral_of_dominated_convergence reciprocalWeight
    (fun n => (hs.cont n).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_reward_ne.mpr hz] with x hx hn
    rw [Real.norm_of_nonneg (hs.pos n x).le]
    exact hs.bound n x hx hn
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_reward_ne.mpr hz] with x hx hn
  exact hs.away x hx hn

theorem pointwise (hx : x ∈ unitInterval) :
    Tendsto (fun n => ENNReal.ofReal (K n x)) atTop (𝓝 (ENNReal.ofReal |x|)⁻¹) := by
  rcases eq_or_ne x 0 with rfl | hn
  · simp only [abs_zero, ENNReal.ofReal_zero, ENNReal.inv_zero]
    exact ENNReal.tendsto_ofReal_atTop.comp hs.peak
  rw [← ENNReal.ofReal_inv_of_pos (abs_pos.mpr hn)]
  exact (ENNReal.continuous_ofReal.tendsto _).comp (hs.away x hx hn)

variable [IsFiniteMeasure μ]

theorem mass_pos (hμ : μ unitInterval ≠ 0) (n : ℕ) : 0 < sliceMass μ K n :=
  prior_mass_pos hμ (hs.cont n) (hs.pos n)

theorem fatou (μ : Measure ℝ) [IsFiniteMeasure μ] :
    inverseMass μ ≤ liminf (fun n => ENNReal.ofReal (sliceMass μ K n)) atTop := by
  have he (n) : ENNReal.ofReal (sliceMass μ K n) =
      ∫⁻ x in unitInterval, ENNReal.ofReal (K n x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hs.cont n).integrableOn_Icc
      (ae_of_all _ fun x => (hs.pos n x).le)
  simp_rw [he]
  refine le_trans ?_ (lintegral_liminf_le (f := fun n x => ENNReal.ofReal (K n x))
    (fun n => (hs.cont n).measurable.ennreal_ofReal))
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (hs.pointwise hx).liminf_eq.symm.le

theorem infinite (hi : inverseMass μ = ∞) : Tendsto (sliceMass μ K) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have hh := hs.fatou μ
  rw [hi] at hh
  filter_upwards [eventually_lt_of_lt_liminf
    ((ENNReal.ofReal_lt_top (r := b)).trans_le hh)] with n hn
  exact le_of_not_gt fun he => hn.not_ge (ENNReal.ofReal_le_ofReal he.le)

end SliceLimit
end Rati.SLT.ProductModel
