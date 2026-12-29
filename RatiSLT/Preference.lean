/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductLoss

/-! # Preferences for the sign of a reward

With an exponential tilt of any positive symmetric reward prior, the
reward posterior has log odds linear in the signed reward. The direct
model adds the raw score to the prior tilt. The product model leaves
the prior tilt unchanged, for every action record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open ProductModel ScaleIdentity MeasureTheory Set Real Filter
open scoped Topology

variable {w F G : ℝ → ℝ} {s t b x : ℝ} {ι : Type*} [Fintype ι]

/-- The signed transfer payoff per four units of reward gap. -/
def preference (w F : ℝ → ℝ) :=
  posteriorMean volume ProductModel.unitInterval id (fun x => w x * F x)

theorem preference_eq (hw : Continuous w) (hn : ∀ x ∈ ProductModel.unitInterval, 0 ≤ w x)
    (F : ℝ → ℝ) :
    preference w F = posteriorMean (weightedPrior volume w) ProductModel.unitInterval id F := by
  have he (g : ℝ → ℝ) : (∫ x in ProductModel.unitInterval, g x ∂weightedPrior volume w) =
      ∫ x in ProductModel.unitInterval, w x * g x := by
    rw [weightedPrior, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (f := fun x => ENNReal.ofReal (w x)) hw.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Icc]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx => by
      simp only [ENNReal.toReal_ofReal (hn x hx), smul_eq_mul]
  simp only [preference, posteriorMean, he, mul_left_comm]

/-- A positive density with a given log odds slope between x and -x.
The density need not be normalized. -/
structure TiltedDensity (F : ℝ → ℝ) (s : ℝ) : Prop where
  continuous : Continuous F
  pos : ∀ x ∈ ProductModel.unitInterval, 0 < F x
  ratio : ∀ x ∈ ProductModel.unitInterval, F x = exp (2 * s * x) * F (-x)

structure SameDirection (x s : ℝ) : Prop where
  neg : x < 0 ↔ s < 0
  pos : 0 < x ↔ 0 < s

theorem SameDirection.zero (h : SameDirection x s) : x = 0 ↔ s = 0 := by
  have hn := h.neg
  have hp := h.pos
  grind

namespace TiltedDensity

theorem mul (h : TiltedDensity F s) (h' : TiltedDensity G t) :
    TiltedDensity (fun x => F x * G x) (s + t) := by
  refine ⟨h.continuous.mul h'.continuous, fun x hx => mul_pos (h.pos x hx) (h'.pos x hx), ?_⟩
  intro x hx
  rw [h.ratio x hx, h'.ratio x hx, mul_add, add_mul, exp_add]
  ring

theorem reflection (h : TiltedDensity F s) : TiltedDensity (fun x => F (-x)) (-s) := by
  have hm (x) (hx : x ∈ ProductModel.unitInterval) : -x ∈ ProductModel.unitInterval := by
    rw [ProductModel.unitInterval, mem_Icc] at hx ⊢
    constructor <;> linarith only [hx.1, hx.2]
  refine ⟨h.continuous.comp continuous_neg, fun x hx => h.pos _ (hm x hx), fun x hx => ?_⟩
  rw [h.ratio _ (hm x hx), mul_neg, mul_neg, neg_mul]

private theorem reflect_integral (F : ℝ → ℝ) :
    (∫ x in ProductModel.unitInterval, x * F (-x)) =
      -(∫ x in ProductModel.unitInterval, x * F x) := by
  have hi := intervalIntegral.integral_comp_neg (a := -1) (b := 1) (fun t => t * F t)
  simp only [neg_mul, neg_neg, intervalIntegral.integral_neg] at hi
  rw [ProductModel.unitInterval, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  linarith only [hi]

theorem integral_pos (h : TiltedDensity F s) : 0 < ∫ x in ProductModel.unitInterval, F x := by
  simpa only [integral_zero] using SymmetricTilt.integral_strict
    (continuous_const (y := (0 : ℝ))) h.continuous (fun x hx => (h.pos x hx).le)
    ⟨0, by norm_num, h.pos 0 (by norm_num [ProductModel.unitInterval])⟩

theorem first_pos (h : TiltedDensity F s) (hs : 0 < s) :
    0 < ∫ x in ProductModel.unitInterval, x * F x := by
  have he (x) (hx : x ∈ ProductModel.unitInterval) (hn : x ≠ 0) :
      x * F (-x) < x * F x := by
    have hp := h.reflection.pos x hx
    rw [h.ratio x hx]
    rcases hn.lt_or_gt with ht | ht
    · exact mul_lt_mul_of_neg_left (mul_lt_of_lt_one_left hp
        (exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by positivity) ht))) ht
    exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left hp
      (one_lt_exp_iff.mpr (by positivity))) ht
  have hi := SymmetricTilt.integral_strict
    (continuous_id'.mul (h.continuous.comp continuous_neg)) (continuous_id'.mul h.continuous)
    (fun x hx => by
      by_cases hn : x = 0
      · simp [hn]
      exact (he x hx hn).le)
    ⟨1, by norm_num, he 1 (by norm_num [ProductModel.unitInterval]) one_ne_zero⟩
  change (∫ x in ProductModel.unitInterval, x * F (-x)) <
    ∫ x in ProductModel.unitInterval, x * F x at hi
  rw [reflect_integral] at hi
  linarith only [hi]

theorem direction (h : TiltedDensity F s) :
    SameDirection (posteriorMean volume ProductModel.unitInterval id F) s := by
  simp only [posteriorMean, id_eq]
  have hp := h.integral_pos
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have hv := h.reflection.first_pos (neg_pos.mpr hs)
    rw [reflect_integral] at hv
    have hh := div_neg_of_neg_of_pos (neg_pos.mp hv) hp
    exact ⟨iff_of_true hh hs, iff_of_false hh.not_gt hs.not_gt⟩
  · subst s
    have he : (∫ x in ProductModel.unitInterval, x * F (-x)) =
        ∫ x in ProductModel.unitInterval, x * F x := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      rw [h.ratio x hx, mul_zero, zero_mul, exp_zero, one_mul]
    rw [reflect_integral] at he
    have hz := neg_eq_self.mp he
    rw [hz, zero_div]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hh := div_pos (h.first_pos hs) hp
  exact ⟨iff_of_false hh.not_gt hs.not_gt, iff_of_true hh hs⟩

end TiltedDensity

/-- A slope b moves the direct indifference point to raw score b. -/
def rewardTilt (b x : ℝ) := exp (-(b * x))

theorem rewardTilt_density (b : ℝ) : TiltedDensity (rewardTilt b) (-b) := by
  refine ⟨by unfold rewardTilt; fun_prop, fun _ _ => exp_pos _, fun x _ => ?_⟩
  rw [rewardTilt, rewardTilt, ← exp_add]
  congr 1
  ring

theorem uniform_density : TiltedDensity 1 0 :=
  ⟨continuous_const, fun _ _ => zero_lt_one, fun _ _ => by simp⟩

theorem likelihood_density (d : ι → ℝ) (a : ι → Bool) :
    TiltedDensity (likelihood d a) (score d 0 a) := by
  refine ⟨continuous_likelihood d a, fun x _ => likelihood_pos _ _ _, fun x _ => ?_⟩
  have hd : divergence d 0 (-x) = divergence d 0 x := by
    simp only [divergence, mul_zero, kl_choice, mul_neg, cosh_neg]
  rw [← div_left_inj₀ (likelihood_pos d a 0).ne', mul_div_assoc, likelihood_ratio,
    likelihood_ratio, hd, ← exp_add]
  congr 1
  ring

theorem symmetric_slice (hc : Continuous F) (hf : ∀ x, 0 < F x) :
    TiltedDensity (slice F) 0 := by
  refine ⟨continuous_slice hc, fun x _ => ?_, fun x _ => by simp [slice_even]⟩
  exact unit_integral_pos (g := fun y => F (x * y)) (by fun_prop) (fun _ => (hf _).le)
    (fun _ _ => hf _)

theorem TiltedDensity.direct (h : TiltedDensity w (-b)) (d : ι → ℝ) (a : ι → Bool) :
    SameDirection (preference w (likelihood d a)) (score d 0 a - b) := by
  rw [sub_eq_neg_add]
  exact (h.mul (likelihood_density d a)).direction

theorem TiltedDensity.latent (h : TiltedDensity w s) (hc : Continuous F) (hf : ∀ x, 0 < F x) :
    SameDirection (preference w (slice F)) s := by
  simpa only [add_zero, preference] using (h.mul (symmetric_slice hc hf)).direction

theorem preference_direct (d : ι → ℝ) (a : ι → Bool) :
    SameDirection (preference 1 (likelihood d a)) (score d 0 a) := by
  simpa only [zero_add, preference] using (uniform_density.mul (likelihood_density d a)).direction

theorem preference_latent (F : ℝ → ℝ) : preference 1 (slice F) = 0 := by
  simp only [preference, posteriorMean, Pi.one_apply, one_mul, id_eq, odd_moment, zero_div]

end Rati.SLT.DiscountProbe
