/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TailLimits
import RatiSLT.SignMixture

/-! # Tail balance and the limiting reward law

The prior mass ratio at large magnitudes controls a posterior over
two signs. A single limiting ratio determines the limiting posterior
of every continuous reward payoff. The signal likelihoods need only
drive the square cost to its largest feasible value.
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

/-- The payoff one for a strictly positive reward and zero otherwise. -/
def positiveReward : SignRule where
  chance := (Ioi 0).indicator (fun _ => 1)
  measurable := measurable_const.indicator measurableSet_Ioi
  unit x := by simp only [indicator]; split <;> simp

def share (μ : Measure ℝ) (a : ℝ) := mean μ a positiveReward.chance

def Balanced (μ : Measure ℝ) (p : ℝ) :=
  Tendsto (share μ) (𝓝[<] (priorRadius μ)) (𝓝 p)

def probability (μ : Measure ℝ) (F : ℝ → ℝ) :=
  posteriorMean μ unitInterval positiveReward.chance (slice F)

theorem share_eq (μ : Measure ℝ) (ha : 0 ≤ a) :
    share μ a = (μ.restrict unitInterval).real (Ioi a) /
      (μ.restrict unitInterval).real (outside a) := by
  have he : outside a ∩ Ioi 0 = Ioi a := by
    ext x
    constructor
    · rintro ⟨h, hx⟩
      exact (show a < |x| from h).trans_eq (abs_of_pos hx)
    intro hx
    have hp := ha.trans_lt (show a < x from hx)
    exact ⟨show a < |x| by rwa [abs_of_pos hp], hp⟩
  rw [share, mean, value, positiveReward, setIntegral_indicator measurableSet_Ioi,
    he, setIntegral_const, smul_eq_mul, mul_one, mass]

theorem probability_eq (μ : Measure ℝ) (F : ℝ → ℝ) :
    probability μ F = (∫ x in Ioi 0, slice F x ∂μ.restrict unitInterval) /
      ∫ x in unitInterval, slice F x ∂μ := by
  rw [probability, posteriorMean, ← integral_indicator measurableSet_Ioi]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => by
    by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [positiveReward, indicator, hx])

theorem share_mem (μ : Measure ℝ) [IsFiniteMeasure μ] (ha : 0 ≤ a) : share μ a ∈ Icc (0 : ℝ) 1 := by
  rw [share_eq μ ha]
  refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
  have he : Ioi a ⊆ outside a := fun x hx => lt_of_lt_of_le hx (le_abs_self x)
  exact div_le_one_of_le₀ (measureReal_mono he) measureReal_nonneg

theorem probability_mem [IsFiniteMeasure μ] (hμ : μ unitInterval ≠ 0)
    (hF : Continuous F) (hf : ∀ x, 0 < F x) : probability μ F ∈ Icc (0 : ℝ) 1 := by
  have he := prior_mass_pos hμ (continuous_slice hF) (slice_positive hF hf)
  have hm := (integral_payoff_bounds (continuous_slice hF).integrableOn_Icc
    (ae_of_all _ fun _ => (slice_positive hF hf _).le)
      positiveReward.measurable.aestronglyMeasurable
      (ae_of_all _ positiveReward.unit) (μ := μ.restrict unitInterval)).2
  exact ⟨(le_div_iff₀ he).mpr hm.1, (div_le_iff₀ he).mpr hm.2⟩

theorem average_id (g : ℝ → ℝ) : positiveReward.average g = g := by
  ext x
  rcases le_or_gt x 0 with hx | hx
  · simp [SignRule.average, mix, positiveReward, indicator, hx.not_gt, abs_of_nonpos hx]
  simp [SignRule.average, mix, positiveReward, indicator, hx, abs_of_pos hx]

end Tail

namespace AtRadius
open Tail
variable [IsFiniteMeasure μ] (h : AtRadius μ L)
include h

theorem balance (hb : Balanced μ p) :
    Tendsto (fun n => probability μ (L n)) atTop (𝓝 p) :=
  h.payoff positiveReward.measurable.aestronglyMeasurable
    (ae_of_all _ positiveReward.unit) zero_le_one hb

theorem mixture_error (hg : Continuous g) :
    Tendsto (fun n => posteriorMean μ unitInterval g (slice (L n)) -
      mix (probability μ (L n)) (g (priorRadius μ)) (g (-priorRadius μ))) atTop (𝓝 0) := by
  have he : Tendsto (fun n => posteriorMean μ unitInterval (deviation g (priorRadius μ))
      (slice (L n))) atTop (𝓝 0) := by
    apply h.at_maximum (by unfold deviation; fun_prop)
    intro x _ hx
    simp [deviation, hx]
  refine squeeze_zero_norm (fun n => ?_) he
  rw [Real.norm_eq_abs]
  simpa only [average_id, probability] using positiveReward.mean_error
    (continuous_slice (h.cont n)) (slice_positive (h.cont n) (h.pos n))
    (prior_mass_pos h.nonzero (continuous_slice (h.cont n))
      (slice_positive (h.cont n) (h.pos n))) hg (priorRadius μ)

theorem along (hφ : Tendsto φ atTop atTop)
    (hp : Tendsto (fun n => probability μ (L (φ n))) atTop (𝓝 p)) (hg : Continuous g) :
    Tendsto (fun n => posteriorMean μ unitInterval g (slice (L (φ n)))) atTop
      (𝓝 (mix p (g (priorRadius μ)) (g (-priorRadius μ)))) := by
  have hc : Continuous (fun t => mix t (g (priorRadius μ)) (g (-priorRadius μ))) := by
    unfold mix
    fun_prop
  have he := ((h.mixture_error hg).comp hφ).add ((hc.tendsto p).comp hp)
  rw [zero_add] at he
  exact he.congr fun n => sub_add_cancel _ _

theorem posterior (hb : Balanced μ p) (hg : Continuous g) :
    Tendsto (fun n => posteriorMean μ unitInterval g (slice (L n))) atTop
      (𝓝 (mix p (g (priorRadius μ)) (g (-priorRadius μ)))) :=
  h.along (φ := id) tendsto_id (h.balance hb) hg

end AtRadius
end Rati.SLT.ProductModel
