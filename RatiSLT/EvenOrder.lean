/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.IntegralOrder
import RatiSLT.ProductProbe

/-! # A score orders integrated losses for even, possibly singular weights

Folding the likelihood makes the absolute score a likelihood ratio
ordering in absolute signal. It suffices to compare the weights on
the punctured interval. Equal absolute values form a null set.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {x y : ℝ}

private def folded (d : ι → ℝ) (a : ι → Bool) (x : ℝ) :=
  Real.exp (-divergence d 0 x) * Real.cosh (score d 0 a * x)

private theorem continuous_div (d : ι → ℝ) : Continuous (divergence d 0) := by
  change Continuous (fun x => divergence d 0 x)
  simp only [divergence, mul_zero, kl_choice]
  refine continuous_finsetSum _ fun _ _ => ?_
  exact Continuous.log (by fun_prop) (fun _ => (Real.cosh_pos _).ne')

private theorem continuous_folded (d : ι → ℝ) (a : ι → Bool) :
    Continuous (folded d a) :=
  (continuous_div d).neg.rexp.mul (by fun_prop)

private theorem fold {g : ℝ → ℝ} (hg : IntegrableOn g ProductModel.unitInterval)
    (he : ∀ x, g (-x) = g x)
    (d : ι → ℝ) (a : ι → Bool) :
    direct (likelihood d a) g / likelihood d a 0 = direct (folded d a) g := by
  let f := fun x => g x * Real.exp (-divergence d 0 x)
  have hf : IntegrableOn f ProductModel.unitInterval :=
    hg.mul_continuousOn (continuous_div d).neg.rexp.continuousOn isCompact_Icc
  have hh (x) : f (-x) = f x := by
    simp only [f, he, divergence, mul_zero, kl_choice, mul_neg, Real.cosh_neg]
  have h (x) : g x * likelihood d a x / likelihood d a 0 = f x * Real.exp (score d 0 a * x) := by
    rw [mul_div_assoc, likelihood_ratio, sub_zero, sub_eq_neg_add, Real.exp_add, ← mul_assoc]
  unfold direct
  rw [div_right_comm, ← integral_div]
  simp_rw [h]
  rw [SymmetricTilt.even_integral_of_integrable _ hf hh]
  simp only [f, folded, mul_assoc]

theorem direct_evidence_mono (hs : |score d 0 a| ≤ |score d 0 b|) :
    direct (likelihood d a) 1 / likelihood d a 0 ≤
      direct (likelihood d b) 1 / likelihood d b 0 := by
  have hi : IntegrableOn (1 : ℝ → ℝ) ProductModel.unitInterval :=
    continuous_const.integrableOn_Icc
  rw [fold hi (fun _ => rfl), fold hi (fun _ => rfl)]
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

private theorem folded_strict (hs : |score d 0 a| < |score d 0 b|) (hx : |x| < |y|) :
    folded d b x * folded d a y < folded d a x * folded d b y := by
  unfold folded
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.exp _) (Real.cosh (score d 0 a * x)),
    mul_comm (Real.cosh (score d 0 a * x))]
  exact mul_lt_mul_of_pos_left (SymmetricTilt.cosh_ratio_lt hs hx) (by positivity)

structure EvenWeight (f : ℝ → ℝ) : Prop where
  integrable : IntegrableOn f ProductModel.unitInterval
  even : ∀ x, f (-x) = f x

variable {f g : ℝ → ℝ}

private abbrev base := volume.restrict ProductModel.unitInterval

private theorem pair_ae {P : ℝ → ℝ → Prop}
    (h : ∀ x y, |x| ∈ Ioc (0 : ℝ) 1 → |y| ∈ Ioc (0 : ℝ) 1 → |x| < |y| →
      P x y ∧ P y x) :
    ∀ᵐ x ∂base, ∀ᵐ y ∂base, P x y := by
  filter_upwards [ae_restrict_mem (μ := volume) (s := ProductModel.unitInterval)
    measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with x hx hx'
  filter_upwards [ae_restrict_mem (μ := volume) (s := ProductModel.unitInterval)
    measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ)),
    ae_restrict_of_ae (Measure.ae_ne volume x), ae_restrict_of_ae (Measure.ae_ne volume (-x))]
    with y hy hy' h₁ h₂
  have hx₀ : |x| ∈ Ioc (0 : ℝ) 1 := ⟨abs_pos.mpr hx', abs_le.mpr hx⟩
  have hy₀ : |y| ∈ Ioc (0 : ℝ) 1 := ⟨abs_pos.mpr hy', abs_le.mpr hy⟩
  have hn : |y| ≠ |x| := fun he => (not_or.mpr ⟨h₁, h₂⟩)
    (sq_eq_sq_iff_eq_or_eq_neg.mp ((sq_eq_sq_iff_abs_eq_abs _ _).mpr he))
  rcases hn.lt_or_gt with hl | hl
  · exact (h y x hy₀ hx₀ hl).2
  exact (h x y hx₀ hy₀ hl).1

namespace EvenWeight

theorem evidence_mono (hf : EvenWeight f)
    (hp : ∀ x, |x| ∈ Ioc (0 : ℝ) 1 → 0 ≤ f x) (hs : |score d 0 a| ≤ |score d 0 b|) :
    direct (likelihood d a) f / likelihood d a 0 ≤
      direct (likelihood d b) f / likelihood d b 0 := by
  rw [fold hf.integrable hf.even, fold hf.integrable hf.even]
  unfold direct
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine integral_mono_ae
    (hf.integrable.mul_continuousOn (continuous_folded _ _).continuousOn isCompact_Icc)
    (hf.integrable.mul_continuousOn (continuous_folded _ _).continuousOn isCompact_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae
    (Measure.ae_ne volume (0 : ℝ))] with x hx hn
  have hh : |x| ∈ Ioc (0 : ℝ) 1 := ⟨abs_pos.mpr hn, abs_le.mpr hx⟩
  apply mul_le_mul_of_nonneg_left _ (hp x hh)
  refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) (Real.exp_pos _).le
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

variable (hf : EvenWeight f) (hg : EvenWeight g)
include hf hg

private theorem pairs (d : ι → ℝ) (a b : ι → Bool) :
    IntegrablePairs base f g (folded d a) (folded d b) :=
  ⟨hf.integrable.mul_continuousOn (continuous_folded _ _).continuousOn isCompact_Icc,
    hf.integrable.mul_continuousOn (continuous_folded _ _).continuousOn isCompact_Icc,
    hg.integrable.mul_continuousOn (continuous_folded _ _).continuousOn isCompact_Icc,
    hg.integrable.mul_continuousOn (continuous_folded _ _).continuousOn isCompact_Icc⟩

private theorem cross (d : ι → ℝ) (a b : ι → Bool) :
    direct (likelihood d a) g * direct (likelihood d b) f =
      likelihood d a 0 * likelihood d b 0 / 4 *
        ((∫ x, g x * folded d a x ∂base) * (∫ x, f x * folded d b x ∂base)) := by
  rw [(div_eq_iff (likelihood_pos _ _ _).ne').mp (fold hg.integrable hg.even d a),
    (div_eq_iff (likelihood_pos _ _ _).ne').mp (fold hf.integrable hf.even d b)]
  unfold direct base
  ring

omit hf hg in
private theorem flip (x y : ℝ) (f g u v : ℝ → ℝ) :
    pairDet f g y x * pairDet u v y x = pairDet f g x y * pairDet u v x y := by
  unfold pairDet
  ring

theorem order (hs : |score d 0 a| ≤ |score d 0 b|)
    (ho : ∀ x y, |x| ∈ Ioc (0 : ℝ) 1 → |y| ∈ Ioc (0 : ℝ) 1 → |x| < |y| →
      g x * f y ≤ f x * g y) :
    direct (likelihood d a) g * direct (likelihood d b) f ≤
      direct (likelihood d a) f * direct (likelihood d b) g := by
  have h₁ := likelihood_pos d a 0
  have h₂ := likelihood_pos d b 0
  rw [mul_comm (direct (likelihood d a) f), hf.cross hg, hf.cross hg,
    mul_comm (likelihood d b 0)]
  refine mul_le_mul_of_nonneg_left ((hf.pairs hg d a b).le (pair_ae ?_)) (by positivity)
  intro x y hx hy hxy
  rw [flip x y]
  exact and_self_iff.mpr (mul_nonneg (sub_nonneg.mpr (ho x y hx hy hxy))
    (sub_nonneg.mpr (folded_order hs hxy.le)))

theorem strict (hs : |score d 0 a| < |score d 0 b|)
    (ho : ∀ x y, |x| ∈ Ioc (0 : ℝ) 1 → |y| ∈ Ioc (0 : ℝ) 1 → |x| < |y| →
      g x * f y < f x * g y) :
    direct (likelihood d a) g * direct (likelihood d b) f <
      direct (likelihood d a) f * direct (likelihood d b) g := by
  have h₁ := likelihood_pos d a 0
  have h₂ := likelihood_pos d b 0
  have : NeZero base := ⟨by
    intro he
    have hh : base univ = 0 := by rw [he]; rfl
    norm_num [base, ProductModel.unitInterval, Real.volume_Icc] at hh⟩
  rw [mul_comm (direct (likelihood d a) f), hf.cross hg, hf.cross hg,
    mul_comm (likelihood d b 0)]
  refine mul_lt_mul_of_pos_left ((hf.pairs hg d a b).lt (pair_ae ?_)) (by positivity)
  intro x y hx hy hxy
  rw [flip x y]
  exact and_self_iff.mpr (mul_pos (sub_pos.mpr (ho x y hx hy hxy))
    (sub_pos.mpr (folded_strict hs hxy)))

end EvenWeight
end Rati.SLT.DiscountProbe.Local
