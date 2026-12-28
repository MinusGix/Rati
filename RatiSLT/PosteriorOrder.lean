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

private theorem folded_order (hs : |score d 0 a| ≤ |score d 0 b|) (hx : |x| ≤ |y|) :
    folded d b x * folded d a y ≤ folded d a x * folded d b y := by
  unfold folded
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.exp _) (Real.cosh (score d 0 a * x)),
    mul_comm (Real.cosh (score d 0 a * x))]
  exact mul_le_mul_of_nonneg_left (SymmetricTilt.cosh_ratio hs hx) (by positivity)

variable {f g : ℝ → ℝ}

private theorem folded_mean (hf : Continuous f) (hg : Continuous g) (he : ∀ x, f (-x) = f x)
    (he' : ∀ x, g (-x) = g x) (d : ι → ℝ) (a : ι → Bool) :
    direct (likelihood d a) (fun x => g x * f x) / direct (likelihood d a) f =
      weightedMean (volume.restrict ProductModel.unitInterval) g
        (fun x => f x * folded d a x) := by
  rw [← div_div_div_cancel_right₀ (c := likelihood d a 0) (likelihood_pos _ _ _).ne',
    fold (g := fun x => g x * f x) (hg.mul hf) (fun x => by simp [he, he']), fold hf he]
  simp only [direct, mul_assoc, weightedMean,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem folded_weight (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x, 0 ≤ f x) (hp : ∀ x, 0 < x → 0 < f x) (d : ι → ℝ) (a : ι → Bool) :
    MeanWeight (volume.restrict ProductModel.unitInterval) g (fun x => f x * folded d a x) :=
  ⟨(hf.mul (continuous_folded d a)).integrableOn_Icc,
    (hg.mul (hf.mul (continuous_folded d a))).integrableOn_Icc,
    unit_integral_pos (hf.mul (continuous_folded d a))
      (fun x => mul_nonneg (hn x) (folded_pos _ _ _).le)
      (fun x hx => mul_pos (hp x hx) (folded_pos _ _ _))⟩

/-- Tilt by any even continuous prior factor, then use any continuous
loss increasing in absolute reward. -/
theorem direct_ratio_mono (hs : |score d 0 a| ≤ |score d 0 b|)
    (hf : Continuous f) (hg : Continuous g) (he : ∀ x, f (-x) = f x)
    (hn : ∀ x, 0 ≤ f x) (hp : ∀ x, 0 < x → 0 < f x)
    (hm : ∀ x y, |x| ≤ |y| → g x ≤ g y) :
    direct (likelihood d a) (fun x => g x * f x) / direct (likelihood d a) f ≤
      direct (likelihood d b) (fun x => g x * f x) / direct (likelihood d b) f := by
  have he' (x) : g (-x) = g x := le_antisymm (hm _ _ (abs_neg _).le) (hm _ _ (abs_neg _).ge)
  rw [folded_mean hf hg he he', folded_mean hf hg he he']
  refine (folded_weight hf hg hn hp d a).le (folded_weight hf hg hn hp d b)
    (ae_of_all _ fun x => ae_of_all _ fun y => ?_)
  have ho {x y : ℝ} (hx : |x| ≤ |y|) :
      f x * folded d b x * (f y * folded d a y) ≤ f x * folded d a x * (f y * folded d b y) := by
    rw [mul_mul_mul_comm, mul_mul_mul_comm (f x) (folded d a x)]
    exact mul_le_mul_of_nonneg_left (folded_order hs hx) (mul_nonneg (hn _) (hn _))
  rcases le_total |x| |y| with hl | hl
  · exact mul_nonneg (sub_nonneg.mpr (hm x y hl)) (sub_nonneg.mpr (ho hl))
  refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm y x hl)) (sub_nonpos.mpr ?_)
  exact (mul_comm _ _).trans_le ((ho hl).trans_eq (mul_comm _ _))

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
