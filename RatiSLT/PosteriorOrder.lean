/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionMean
import RatiSLT.LocalPosterior
import RatiSLT.ProductAtom
import RatiSLT.EvenOrder

/-! # Ordering action records by evidence and loss

Pair opposite signs of reward. The resulting cosh likelihood ratio
is monotone in absolute reward. This is a finite-design statement.
It needs no approximation and no upper bound on probe magnitudes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {x y : ℝ}

def scaledEvidence (d : ι → ℝ) (a : ι → Bool) :=
  root d * (direct (likelihood d a) 1 / likelihood d a 0)

def scaledRisk (d : ι → ℝ) (a : ι → Bool) := time d * directCost (likelihood d a)

theorem scaledEvidence_pos (d : ι → ℝ) (a : ι → Bool) : 0 < scaledEvidence d a :=
  mul_pos (root_pos _) (div_pos (direct_pos (continuous_likelihood d a) (likelihood_pos d a))
    (likelihood_pos _ _ _))

theorem scaledRisk_pos (d : ι → ℝ) (a : ι → Bool) : 0 < scaledRisk d a :=
  mul_pos (time_pos d) (directCost_pos (continuous_likelihood d a) (likelihood_pos d a))

theorem share_eq_slab (d : ι → ℝ) (a : ι → Bool) (r : ℝ) :
    Selection.share (root d * r) (scaledEvidence d a) = slab r (likelihood d a) := by
  have hp := likelihood_pos d a 0
  rw [Selection.share, scaledEvidence, ← mul_add, mul_div_mul_left _ _ (root_pos d).ne',
    slab, ← div_div_div_cancel_right₀ (b := r * likelihood d a 0 + direct (likelihood d a) 1)
      hp.ne',
    add_div, mul_div_cancel_right₀ _ hp.ne']

theorem scaledEvidence_eq (d : ι → ℝ) (a : ι → Bool) :
    scaledEvidence d a = evidence d (tilt d a) / 2 := by
  rw [evidence, moment_eq]
  change _ = 2 * root d / likelihood d a 0 * direct (likelihood d a) 1 / 2
  unfold scaledEvidence
  ring

theorem evidence_mono (hs : |score d 0 a| ≤ |score d 0 b|) :
    scaledEvidence d a ≤ scaledEvidence d b :=
  mul_le_mul_of_nonneg_left (direct_evidence_mono hs) (root_pos _).le

variable {f g : ℝ → ℝ}

/-- Tilt by any even continuous prior factor, then use any continuous
loss increasing in absolute reward. -/
theorem direct_ratio_mono (hs : |score d 0 a| ≤ |score d 0 b|)
    (hf : Continuous f) (hg : Continuous g) (he : ∀ x, f (-x) = f x)
    (hn : ∀ x, 0 ≤ f x) (hp : ∀ x, 0 < x → 0 < f x)
    (hm : ∀ x y, |x| ≤ |y| → g x ≤ g y) :
    direct (likelihood d a) (fun x => g x * f x) / direct (likelihood d a) f ≤
      direct (likelihood d b) (fun x => g x * f x) / direct (likelihood d b) f := by
  have he' (x) : g (-x) = g x := le_antisymm (hm _ _ (abs_neg _).le) (hm _ _ (abs_neg _).ge)
  have hw : EvenWeight f := ⟨hf.integrableOn_Icc, he⟩
  have hw' : EvenWeight (fun x => g x * f x) :=
    ⟨(hg.mul hf).integrableOn_Icc, fun x => by rw [he, he']⟩
  have h₁ (a : ι → Bool) : 0 < direct (likelihood d a) f :=
    half_pos (unit_integral_pos (hf.mul (continuous_likelihood d a))
      (fun x => mul_nonneg (hn x) (likelihood_pos _ _ _).le)
      (fun x hx => mul_pos (hp x hx) (likelihood_pos _ _ _)))
  rw [div_le_div_iff₀ (h₁ a) (h₁ b), mul_comm (direct (likelihood d b) (fun x => g x * f x))]
  refine hw.order hw' hs fun x y _ _ hxy => ?_
  linarith only [mul_le_mul_of_nonneg_right (hm x y hxy.le) (mul_nonneg (hn x) (hn y))]

theorem risk_mono (hs : |score d 0 a| ≤ |score d 0 b|) :
    scaledRisk d a ≤ scaledRisk d b := by
  refine mul_le_mul_of_nonneg_left ?_ (time_pos _).le
  simpa only [Pi.one_apply, mul_one, directCost] using direct_ratio_mono hs
    (f := 1) (g := fun x => x ^ 2) continuous_const (by fun_prop) (fun _ => rfl)
    (fun _ => zero_le_one) (fun _ _ => zero_lt_one) (fun _ _ hh => sq_le_sq.mpr hh)

theorem evidence_order (d : ι → ℝ) (a b : ι → Bool)
    (h : scaledRisk d a < scaledRisk d b) : scaledEvidence d a ≤ scaledEvidence d b :=
  evidence_mono (le_of_not_ge fun he => h.not_ge (risk_mono he))

end Rati.SLT.DiscountProbe.Local
