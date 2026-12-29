/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ScaledRadius

/-! # An approximation principle for maximum regret

Any sufficiently accurate approximation to the scaled
information radius gives a square-root approximation to
the worst population loss.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}
variable {K d q : ℝ}

def excessCost (r : ℝ) := 4 * max (r - 1) 0

theorem excessCost_nonneg (r : ℝ) : 0 ≤ excessCost r := by unfold excessCost; positivity

theorem shift_proxy (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (hx : Tendsto (fun n => radiusRatio S (P n) n (C n) - X n) atTop (𝓝 0)) :
    Tendsto (fun n => populationShift S (P n) n (C n) - excessCost (X n))
    atTop (𝓝 0) := by
  have ha := hx.abs.const_mul 4
  rw [abs_zero, mul_zero] at ha
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ha
  filter_upwards [hc] with n h
  rw [sub_zero, Real.norm_eq_abs, populationShift_eq _ _ _ (zero_le_two.trans h), excessCost,
    ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left
    ((abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [sub_sub_sub_cancel_right])) (by norm_num)

theorem maximum_proxy (hi : BoundedInfo S) (hs : Pooled S 1)
    (P : ℕ → unitInterval) (hp : ∀ᶠ n in atTop, (P n).val < 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (he : ∀ᶠ n in atTop, Switch.divergence (contaminationLaw S n) (priceRadius S (P n) n (C n)) =
      switchLog (P n) (S.exposure n) (C n))
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0))
    (hx : Tendsto (fun n => radiusRatio S (P n) n (C n) - X n) atTop (𝓝 0)) :
    Tendsto (fun n => √(posteriorMaximum S (P n) n (C n)) - √(excessCost (X n)))
      atTop (𝓝 0) := by
  have hh := shift_proxy hc hx
  have h₁ := root_close (hc.mono fun n h => populationShift_nonneg _ _ _ (zero_le_two.trans h))
    (.of_forall fun _ => excessCost_nonneg _) hh
  have h₂ := (maximum_displacement hi hs P hp hc he ht).add h₁
  simpa only [sub_add_sub_cancel, add_zero] using h₂

theorem maximum_fisher (hi : BoundedInfo S) (hs : Pooled S 1)
    (P : ℕ → unitInterval) (hp : ∀ᶠ n in atTop, (P n).val < 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (hu : ∀ᶠ n in atTop, switchLog (P n) (S.exposure n) (C n) ≤ K * √(S.exposure n))
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => √(posteriorMaximum S (P n) n (C n)) -
      √(excessCost (fisherRatio S (P n) n (C n)))) atTop (𝓝 0) := by
  have hc' := hc.mono fun _ h => zero_le_two.trans h
  exact maximum_proxy hi hs P hp hc (radius_exact hi hs P hc' hu) ht
    (scaled_radius_error hi hs P hc' hu ht)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
