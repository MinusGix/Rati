/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionMean
import RatiSLT.LocalPosterior
import RatiSLT.ProductAtom
import RatiSLT.SymmetricTilt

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

private def folded (d : ι → ℝ) (a : ι → Bool) (x : ℝ) :=
  Real.exp (-divergence d 0 x) * Real.cosh (score d 0 a * x)

private theorem folded_pos (d : ι → ℝ) (a : ι → Bool) (x : ℝ) : 0 < folded d a x :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

private theorem continuous_div (d : ι → ℝ) : Continuous (divergence d 0) := by
  change Continuous (fun x => divergence d 0 x)
  simp only [divergence, mul_zero, kl_choice]
  refine continuous_finsetSum _ fun _ _ => ?_
  exact Continuous.log (by fun_prop) (fun _ => (Real.cosh_pos _).ne')

private theorem continuous_folded (d : ι → ℝ) (a : ι → Bool) :
    Continuous (folded d a) :=
  (continuous_div d).neg.rexp.mul (by fun_prop)

private theorem fold {g : ℝ → ℝ} (hg : Continuous g) (he : ∀ x, g (-x) = g x)
    (d : ι → ℝ) (a : ι → Bool) :
    direct (likelihood d a) g / likelihood d a 0 = direct (folded d a) g := by
  let f := fun x => g x * Real.exp (-divergence d 0 x)
  have hf : Continuous f := hg.mul (continuous_div d).neg.rexp
  have hh (x) : f (-x) = f x := by
    simp only [f, he, divergence, mul_zero, kl_choice, mul_neg, Real.cosh_neg]
  have h (x) : g x * likelihood d a x / likelihood d a 0 = f x * Real.exp (score d 0 a * x) := by
    rw [mul_div_assoc, likelihood_ratio, sub_zero, sub_eq_neg_add, Real.exp_add, ← mul_assoc]
  unfold direct
  rw [div_right_comm, ← integral_div]
  simp_rw [h]
  rw [SymmetricTilt.even_integral _ hf hh]
  simp only [f, folded, mul_assoc]

theorem evidence_mono (hs : |score d 0 a| ≤ |score d 0 b|) :
    scaledEvidence d a ≤ scaledEvidence d b := by
  refine mul_le_mul_of_nonneg_left ?_ (root_pos _).le
  rw [fold (g := 1) continuous_const (fun _ => rfl), fold (g := 1) continuous_const (fun _ => rfl)]
  simp only [direct, Pi.one_apply, one_mul]
  refine div_le_div_of_nonneg_right (integral_mono (continuous_folded _ _).integrableOn_Icc
    (continuous_folded _ _).integrableOn_Icc (fun x => ?_)) zero_le_two
  refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) (Real.exp_pos _).le
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

private theorem folded_mean (d : ι → ℝ) (a : ι → Bool) :
    directCost (likelihood d a) =
      weightedMean (volume.restrict ProductModel.unitInterval) (fun x => x ^ 2) (folded d a) := by
  rw [directCost, ← div_div_div_cancel_right₀ (c := likelihood d a 0) (likelihood_pos _ _ _).ne',
    fold (by fun_prop) (fun x => by simp), fold (g := 1) continuous_const (fun _ => rfl),
    ← directCost, directCost_eq]
  rfl

private theorem folded_weight (d : ι → ℝ) (a : ι → Bool) :
    MeanWeight (volume.restrict ProductModel.unitInterval) (fun x => x ^ 2) (folded d a) :=
  ⟨(continuous_folded d a).integrableOn_Icc,
    ((continuous_id'.pow 2).mul (continuous_folded d a)).integrableOn_Icc,
    unit_integral_pos (continuous_folded d a) (fun _ => (folded_pos _ _ _).le)
      (fun _ _ => folded_pos _ _ _)⟩

private theorem folded_order (hs : |score d 0 a| ≤ |score d 0 b|) (hx : |x| ≤ |y|) :
    folded d b x * folded d a y ≤ folded d a x * folded d b y := by
  unfold folded
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.exp _) (Real.cosh (score d 0 a * x)),
    mul_comm (Real.cosh (score d 0 a * x))]
  exact mul_le_mul_of_nonneg_left (SymmetricTilt.cosh_ratio hs hx) (by positivity)

theorem risk_mono (hs : |score d 0 a| ≤ |score d 0 b|) :
    scaledRisk d a ≤ scaledRisk d b := by
  unfold scaledRisk
  rw [folded_mean, folded_mean]
  refine mul_le_mul_of_nonneg_left ((folded_weight d a).le (folded_weight d b)
    (ae_of_all _ fun x => ae_of_all _ fun y => ?_)) (time_pos _).le
  rcases le_total (x ^ 2) (y ^ 2) with hl | hl
  · exact mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (folded_order hs (sq_le_sq.mp hl)))
  refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl) (sub_nonpos.mpr ?_)
  rw [mul_comm (folded d a x), mul_comm (folded d b x)]
  exact folded_order hs (sq_le_sq.mp hl)

theorem evidence_order (d : ι → ℝ) (a b : ι → Bool)
    (h : scaledRisk d a < scaledRisk d b) : scaledEvidence d a ≤ scaledEvidence d b :=
  evidence_mono (le_of_not_ge fun he => h.not_ge (risk_mono he))

end Rati.SLT.DiscountProbe.Local
