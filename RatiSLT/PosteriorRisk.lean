/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Decision
import Rati.Learning.Channel

/-!
# Squared error of a posterior draw

For any finite observation law with finite prior second moments, the
posterior mean minimizes integrated squared error. A fresh posterior
draw has exactly twice that risk. The prior need not be normalized and
records of zero marginal probability need no special convention.
-/

noncomputable section
namespace Rati.SLT.PosteriorRisk

open Rati.Learning MeasureTheory

variable {W Y : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {g F : W → ℝ}

/-- Integrability required for one weighted posterior. -/
structure Moments (μ : Measure W) (S : Set W) (g F : W → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ F w
  mass : IntegrableOn F S μ
  first : IntegrableOn (fun w => g w * F w) S μ
  second : IntegrableOn (fun w => g w ^ 2 * F w) S μ

theorem Moments.of_compact [TopologicalSpace W] [T2Space W] [OpensMeasurableSpace W]
    [IsFiniteMeasureOnCompacts μ] (hc : IsCompact S) (hg : Continuous g)
    (hF : Continuous F) (hn : ∀ w, 0 ≤ F w) : Moments μ S g F :=
  ⟨hn, hF.continuousOn.integrableOn_compact hc,
    (hg.mul hF).continuousOn.integrableOn_compact hc,
    ((hg.pow 2).mul hF).continuousOn.integrableOn_compact hc⟩

namespace Moments

variable (h : Moments μ S g F)
include h

private theorem zero_ae (hz : (∫ w in S, F w ∂μ) = 0) :
    F =ᵐ[μ.restrict S] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall h.nonneg) h.mass).mp hz

theorem mean_mul : posteriorMean μ S g F * (∫ w in S, F w ∂μ) = ∫ w in S, g w * F w ∂μ := by
  by_cases hz : (∫ w in S, F w ∂μ) = 0
  · rw [hz, mul_zero]
    symm
    exact integral_eq_zero_of_ae (by filter_upwards [h.zero_ae hz] with w hw; simp [hw])
  exact div_mul_cancel₀ _ hz

private theorem loss_expansion (t : ℝ) :
    IntegrableOn (fun w => F w * (t - g w) ^ 2) S μ ∧
    (∫ w in S, F w * (t - g w) ^ 2 ∂μ) =
      t ^ 2 * (∫ w in S, F w ∂μ) - 2 * t * (∫ w in S, g w * F w ∂μ) +
        ∫ w in S, g w ^ 2 * F w ∂μ := by
  have he (w) : F w * (t - g w) ^ 2 =
      t ^ 2 * F w - 2 * t * (g w * F w) + g w ^ 2 * F w := by ring
  have h₁ := h.mass.const_mul (t ^ 2)
  have h₂ := h.first.const_mul (2 * t)
  simp_rw [he]
  exact ⟨(h₁.sub h₂).add h.second, by
    rw [integral_add (h₁.sub' h₂) h.second, integral_sub h₁ h₂, integral_const_mul,
      integral_const_mul]⟩

/-- The excess risk on a single observation is an exact square times
the evidence. -/
theorem split (t : ℝ) :
    (∫ w in S, F w * (t - g w) ^ 2 ∂μ) =
      (∫ w in S, F w * (posteriorMean μ S g F - g w) ^ 2 ∂μ) +
      (∫ w in S, F w ∂μ) * (t - posteriorMean μ S g F) ^ 2 := by
  rw [(h.loss_expansion t).2, (h.loss_expansion _).2, ← h.mean_mul]
  ring

theorem draw :
    IntegrableOn (fun w => F w * posteriorMean μ S (fun v => (g v - g w) ^ 2) F) S μ ∧
    (∫ w in S, F w * posteriorMean μ S (fun v => (g v - g w) ^ 2) F ∂μ) =
      2 * ∫ w in S, F w * (posteriorMean μ S g F - g w) ^ 2 ∂μ := by
  by_cases hz : (∫ w in S, F w ∂μ) = 0
  · have hz' (f : W → ℝ) : (fun w => F w * f w) =ᵐ[μ.restrict S] 0 := by
      filter_upwards [h.zero_ae hz] with w hw
      simp [hw]
    exact ⟨(integrable_zero _ _ _).congr (hz' _).symm, by
      rw [integral_eq_zero_of_ae (hz' _), integral_eq_zero_of_ae (hz' _), mul_zero]⟩
  let m := posteriorMean μ S g F
  let V := ∫ w in S, F w * (m - g w) ^ 2 ∂μ
  let r := V / ∫ w in S, F w ∂μ
  have he (w) : F w * posteriorMean μ S (fun v => (g v - g w) ^ 2) F =
      r * F w + F w * (m - g w) ^ 2 := by
    have hv (v) : (g v - g w) ^ 2 * F v = F v * (g w - g v) ^ 2 := by ring
    rw [posteriorMean]
    simp_rw [hv]
    rw [h.split (g w)]
    unfold r V m
    field_simp
    ring
  simp_rw [he]
  have h₁ := h.mass.const_mul r
  have h₂ := (h.loss_expansion m).1
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_const_mul, show r * (∫ w in S, F w ∂μ) = V from
    div_mul_cancel₀ _ hz]
  exact (two_mul V).symm

end Moments

variable [Fintype Y]

/-- Posterior report for a scalar quantity of interest g. -/
def report (μ : Measure W) (S : Set W) (g : W → ℝ) (p : W → ProbDist Y ℝ) (y : Y) :=
  posteriorMean μ S g (fun w => p w y)

/-- Squared error integrated over the prior and observations. -/
def risk (μ : Measure W) (S : Set W) (g : W → ℝ) (p : W → ProbDist Y ℝ) (est : Y → ℝ) :=
  ∫ w in S, (p w).expect (fun y => (est y - g w) ^ 2) ∂μ

/-- Error between the actual quantity and that of a new posterior draw. -/
def drawRisk (μ : Measure W) (S : Set W) (g : W → ℝ) (p : W → ProbDist Y ℝ) :=
  ∫ w in S, (p w).expect (fun y =>
    posteriorMean μ S (fun v => (g v - g w) ^ 2) (fun v => p v y)) ∂μ

variable {p : W → ProbDist Y ℝ} (h : ∀ y, Moments μ S g (fun w => p w y))

include h

theorem decomposition (est : Y → ℝ) :
    risk μ S g p est = risk μ S g p (report μ S g p) +
      ∑ y, (∫ w in S, p w y ∂μ) * (est y - report μ S g p y) ^ 2 := by
  unfold risk ProbDist.expect
  rw [integral_finsetSum _ (fun y _ => ((h y).loss_expansion (est y)).1),
    integral_finsetSum _ (fun y _ => ((h y).loss_expansion _).1), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => (h y).split _

theorem optimal (est : Y → ℝ) : risk μ S g p (report μ S g p) ≤ risk μ S g p est := by
  rw [decomposition h est]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (integral_nonneg fun w => (p w).nonneg _) (sq_nonneg _))

theorem drawRisk_eq : drawRisk μ S g p = 2 * risk μ S g p (report μ S g p) := by
  unfold drawRisk risk ProbDist.expect
  rw [integral_finsetSum _ (fun y _ => (h y).draw.1),
    integral_finsetSum _ (fun y _ => ((h y).loss_expansion _).1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => (h y).draw.2

end Rati.SLT.PosteriorRisk
