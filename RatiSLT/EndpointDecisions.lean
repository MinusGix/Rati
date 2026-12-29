/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointPriors
import RatiSLT.ReportRange
import Rati.Learning.MarginCrossing

/-! # Exactly which continuous payoffs fail to settle

An interior signal can give an unstable payoff through an atom at
the signal magnitude. At the outer radius and beyond, the constructed
priors instead give instability for every payoff that distinguishes
the two signs. Both statements hold along one adaptive history.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Filter Set ProductModel ProductModel.Edge SignRule
open scoped ENNReal Topology

variable {μ : Measure ℝ} {u r a b c ε t : ℝ} {g : ℝ → ℝ}
  {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω} {W : ℕ → ℝ → ℝ}
open Rati.Learning ScaleIdentity

namespace EndpointPrior
variable (D : EndpointPrior μ W) [IsFiniteMeasure μ] (h : H.SignalPath u X ω)
  (hu : |u| ≤ 1) (hr : priorRadius μ ≤ |u|) (hμ : μ ProductModel.unitInterval ≠ 0)
include h hu hr hμ

theorem settles_iff (hg : Continuous g) :
    H.Settles X ω (D.rule.prior μ) g ↔ g (priorRadius μ) = g (-priorRadius μ) := by
  constructor
  · rintro ⟨c, hc⟩
    have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        mix t (g (priorRadius μ)) (g (-priorRadius μ)) = c :=
      (cluster_of_limit hc _).mp ((D.report_cluster h hu hr hμ hg _).mpr ⟨t, ht, rfl⟩)
    simpa only [mix, one_mul, sub_self, zero_mul, add_zero, sub_zero, zero_add] using
      (he 1 (right_mem_Icc.mpr zero_le_one)).trans (he 0 (left_mem_Icc.mpr zero_le_one)).symm
  intro he
  have hd := D.rule.radius hμ
  refine ⟨g (priorRadius μ), h.radius_payoff hu ((D.rule.normalized μ).trans_ne hμ)
    (hd.trans_le hr) hg ?_⟩
  intro x _ hx
  rw [hd] at hx
  rcases le_total 0 x with hl | hl
  · rw [← hx, abs_of_nonneg hl]
  rw [he, ← hx, abs_of_nonpos hl, neg_neg]

theorem range_cluster (hg : Continuous g) (c : ℝ) :
    MapClusterPt c atTop (H.latentReport X ω (D.rule.prior μ) g) ↔
      c ∈ uIcc (g (-priorRadius μ)) (g (priorRadius μ)) := by
  rw [D.report_cluster h hu hr hμ hg, ← segment_eq_uIcc, segment_eq_image, mem_image]
  simp only [mix, smul_eq_mul, add_comm]

theorem signed_cluster (c : ℝ) :
    MapClusterPt c atTop (H.latentReport X ω (D.rule.prior μ) id) ↔
      c ∈ Icc (-priorRadius μ) (priorRadius μ) := by
  rw [D.range_cluster h hu hr hμ continuous_id, id_eq, id_eq,
    uIcc_of_le (neg_le_self (priorRadius_mem hμ).1)]

theorem signed_crossing (c : ℝ) :
    CrossesWithMargin (H.latentReport X ω (D.rule.prior μ) id) c ↔
      c ∈ Ioo (-priorRadius μ) (priorRadius μ) :=
  crosses_iff_between (l := -1) (u := 1)
    (latent_bounds ((D.rule.normalized μ).trans_ne hμ) H X ω continuous_id
      (ae_restrict_mem measurableSet_Icc)) (D.signed_cluster h hu hr hμ)

theorem signed_interior (hp : 0 < priorRadius μ) (n : ℕ) :
    H.latentReport X ω (D.rule.prior μ) id n ∈ Ioo (-priorRadius μ) (priorRadius μ) := by
  have hm := (D.rule.normalized μ).trans_ne hμ
  have hh := (reward_compact hm).ae_le continuous_abs
  change ∀ᵐ x ∂(D.rule.prior μ).restrict ProductModel.unitInterval,
    |x| ≤ priorRadius (D.rule.prior μ) at hh
  rw [D.rule.radius hμ] at hh
  exact latent_strict hm continuous_id (hh.mono fun _ hx => abs_le.mp hx)
    (fun he => (neg_lt_self hp).ne' ((D.settles_iff h hu hr hμ continuous_id).mp he)) n

end EndpointPrior

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- This one event is independent of the base prior, the choice of bands,
the sign rule, and the continuous payoff being reported. -/
theorem Follows.ae_endpoint_criterion (hx : Follows P H u X) (hb : H.Bounded)
    (hu : |u| ≤ 1) :
    ∀ᵐ ω ∂P, ∀ μ : Measure ℝ, IsFiniteMeasure μ → μ ProductModel.unitInterval ≠ 0 →
      ∀ (W) (D : EndpointPrior μ W) (g : ℝ → ℝ), Continuous g →
        ((¬ H.Settles X ω (D.rule.prior μ) g) ↔ H.Growing X ω ∧ u ≠ 0 ∧
          if |u| < priorRadius μ then determinant (D.rule.prior μ) |u| g ≠ 0
          else g (priorRadius μ) ≠ g (-priorRadius μ)) := by
  by_cases hn : u = 0
  · subst u
    filter_upwards [hx.ae_typical hb, hx.ae_finite] with ω ht hf μ hi hm W D g hg
    have hh := (D.rule.normalized μ).trans_ne hm
    suffices H.Settles X ω (D.rule.prior μ) g by simp [this]
    by_cases he : H.Growing X ω
    · exact (ht he).continuous_settles hh hg
    obtain ⟨z, hz⟩ := hf he
    exact hz.continuous_settles hh hu hg
  filter_upwards [hx.ae_normal_signal hb hu, hx.ae_finite] with ω ht hf μ hi hm W D g hg
  have hh := (D.rule.normalized μ).trans_ne hm
  by_cases he : H.Growing X ω
  · simp only [he, hn, ne_eq, not_false_eq_true, true_and]
    split
    · next hr =>
      exact not_congr ((ht he).interior_settles_iff hh hn
        (hr.trans_eq (D.rule.radius hm).symm) hg)
    next hr =>
      exact not_congr (D.settles_iff (ht he).toSignalPath hu (le_of_not_gt hr) hm hg)
  obtain ⟨z, hz⟩ := hf he
  simp [he, hz.continuous_settles hh hu hg]

theorem Follows.ae_diffuse_criterion (hx : Follows P H u X) (hb : H.Bounded)
    (hu : |u| ≤ 1) :
    ∀ᵐ ω ∂P, ∀ μ : Measure ℝ, IsFiniteMeasure μ → NullSingletonClass μ →
      μ ProductModel.unitInterval ≠ 0 →
      ∀ (W) (D : EndpointPrior μ W) (g : ℝ → ℝ), Continuous g →
        ((¬ H.Settles X ω (D.rule.prior μ) g) ↔ H.Growing X ω ∧
          priorRadius μ ≤ |u| ∧ g (priorRadius μ) ≠ g (-priorRadius μ)) := by
  filter_upwards [hx.ae_endpoint_criterion hb hu] with ω h μ hi hd hm W D g hg
  rw [h μ hi hm W D g hg, diffuse_determinant]
  rcases lt_or_ge |u| (priorRadius μ) with hl | hl
  · simp [hl, hl.not_ge]
  simp only [hl, hl.not_gt, ite_false, true_and]
  refine and_congr_right fun _ => and_iff_right_of_imp fun hh hn => ?_
  subst u
  rw [abs_zero] at hl
  have hr := hl.antisymm (priorRadius_mem hm).1
  exact hh (by rw [hr, neg_zero])

end Rati.SLT.DiscountProbe.ProbePlan
