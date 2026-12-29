/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorAdvantage

/-! # A finite bound on the endpoint approximation

The price multiplies the posterior expectation of costly loss.
When this exceeds the maximum safe loss, both advantages vanish.
In the complementary region the posterior mass outside the
endpoint is small on average at high prices.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y]
    {π : Measure W} [IsProbabilityMeasure π] {g : W → ℝ}
    (P : LawFamily W Y)

namespace PricedChoice

variable {q t z a A M r U c : ℝ}

private theorem clip_error (hr : 0 < r) (hM : 0 ≤ M) (ha : a ≤ M)
    (ht : 0 ≤ t) (hq : t ≤ q) (hz : 0 ≤ z)
    (hl : t * a ≤ A) (hu : A - t * a ≤ M * (q - t))
    (hv : t * M ≤ U) (hb : q * M - q * z / r ≤ U) :
    |max (A - q * z) 0 - t * max (a - z) 0| ≤ U - t * M + q * (M / r) := by
  have hp := ht.trans hq
  have hn := sub_nonneg.mpr hq
  rcases le_total M z with he | he
  · have h₁ : A ≤ q * z := by
      linarith only [hu, mul_le_mul_of_nonneg_left ha ht, mul_le_mul_of_nonneg_left he hp]
    rw [max_eq_right (sub_nonpos.mpr h₁), max_eq_right (sub_nonpos.mpr (ha.trans he)),
      mul_zero, sub_zero, abs_zero]
    exact add_nonneg (sub_nonneg.mpr hv) (by positivity)
  rw [mul_max_of_nonneg _ _ ht, mul_zero]
  apply (abs_max_sub_max_le_max (A - q * z) 0 (t * (a - z)) 0).trans
  have hs : M * (q - t) ≤ U - t * M + q * (M / r) := by
    rw [← mul_div_assoc]
    linarith only [hb, div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hp) hr.le]
  apply le_trans _ hs
  refine max_le (abs_le.mpr ⟨?_, ?_⟩) (by rw [sub_zero, abs_zero]; exact mul_nonneg hM hn)
  · linarith only [hl, mul_le_mul_of_nonneg_left he hn]
  linarith only [hu, mul_nonneg hn hz]

variable [TopologicalSpace W] (D : PricedChoice W)

/-- The comparison problem keeps the same expensive action and
sets the safe loss equal to a fixed upper bound. -/
def ceiling (hM : 0 < M) : PricedChoice W :=
  { D with
    safe := fun _ => M
    safe_nonneg := fun _ => hM.le
    safe_continuous := continuous_const
    safe_pos := hM }

variable [OpensMeasurableSpace W] [CompactSpace W]

theorem ceiling_moment (hM : 0 < M) (r c : ℝ) (y : Y) :
    P.average π y * M - P.average π y * (c * P.posterior π D.costly y) / r ≤
      P.predictiveMoment π (fun w => (D.ceiling hM).regret (c / r) w false) y := by
  have hb := BoundedReport.of_continuous D.costly_continuous
  rw [mul_left_comm (P.average π y) c, ← P.predictiveMoment_eq hb,
    mul_comm (P.average π y) M, mul_div_right_comm, predictiveMoment, average_apply,
    ← integral_const_mul, ← integral_const_mul]
  rw [← integral_sub ((P.integrable π y).const_mul _)
    ((P.predictiveMoment_integrable hb y).const_mul _)]
  refine integral_mono (((P.integrable π y).const_mul _).sub
    ((P.predictiveMoment_integrable hb y).const_mul _))
    (P.predictiveMoment_integrable (((D.ceiling hM).bounded _).report false) y) ?_
  intro w
  simp only [safe_regret, ceiling, ← mul_assoc, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) ((P.law w).nonneg _)

variable [MeasurableSingletonClass W]

theorem advantage_error (hM : 0 < M) (hu : ∀ w, D.safe w ≤ M)
    (hc : 0 ≤ c) (hr : 0 < r) (y : Y) :
    |D.advantage P c π y - π.real {D.endpoint} * P.law D.endpoint y *
      max (D.safe D.endpoint - c * P.posterior π D.costly y) 0| ≤
    P.predictiveMoment π (fun w => (D.ceiling hM).regret (c / r) w false) y -
      π.real {D.endpoint} * P.law D.endpoint y * M + P.average π y * (M / r) := by
  have ha := BoundedReport.of_continuous D.safe_continuous
  refine clip_error hr hM.le (hu D.endpoint)
    (mul_nonneg measureReal_nonneg ((P.law _).nonneg _)) (P.atom_le_average π _ _)
    (mul_nonneg hc (P.posterior_nonnegative π D.costly_nonneg _))
    (P.atom_le_moment ha D.safe_nonneg _ _) (P.moment_above_atom ha hu _ _)
    ?_ (D.ceiling_moment P hM r c y)
  have hh := P.atom_le_moment (π := π) (((D.ceiling hM).bounded (c / r)).report false)
    (fun w => ((D.ceiling hM).bounded _).nonneg w false) (D.ceiling hM).endpoint y
  rw [endpoint_safe] at hh
  exact hh

end PricedChoice

end Rati.SLT.LawFamily
