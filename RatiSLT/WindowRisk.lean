/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreStep
import RatiSLT.LeftError
import RatiSLT.CalibratedLoss

/-! # Risk in coordinates centered on a candidate test

G is the square root of information and m is the candidate
cutoff in these units. The domain in the new coordinate t is
[-m,G-m]. Projection outside that interval keeps the profile
continuous on the real line.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}

def localFraction (G a : ℝ) := projIcc (0 : ℝ) 1 zero_le_one (a / G)

def windowRisk (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (G w m t : ℝ) :=
  G * cutRisk P f w (localFraction G (m + t))

theorem localFraction_val (hg : 0 < G) (ha : a ∈ Icc 0 G) :
    (localFraction G a).val = a / G := by
  unfold localFraction
  rw [projIcc_of_mem _ (show a / G ∈ Icc (0 : ℝ) 1 from
    ⟨div_nonneg ha.1 hg.le, (div_le_one hg).mpr ha.2⟩)]

theorem localFraction_mul (hg : 0 < G) (ha : a ∈ Icc 0 G) :
    G * (localFraction G a).val = a := by
  rw [localFraction_val hg ha, mul_div_cancel₀ _ hg.ne']

theorem windowRisk_continuous (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool)
    (G w m : ℝ) : Continuous (windowRisk P f G w m) :=
  continuous_const.mul ((cutRisk_continuous hc w f).comp
    (continuous_projIcc.comp (by fun_prop)))

theorem windowRisk_hinge (P : unitInterval → ProbDist A ℝ) (f : A → Bool)
    (hg : 0 < G) (hm : m = G * w + b) (ht : m + t ∈ Icc 0 G) :
    windowRisk P f G w m t =
      hingeLoss b t (miss (P (localFraction G (m + t))) f) := by
  let v := localFraction G (m + t)
  have he : G * v.val = m + t := localFraction_mul hg ht
  change G * cutRisk P f w v = _
  unfold hingeLoss
  rcases le_total v.val w with h|h
  · rw [cutRisk_miss_left P f v h, max_eq_right (by nlinarith only [h, hg, he, hm]), zero_sub]
    change _ = -((t + b) * miss (P v) f)
    linear_combination -miss (P v) f * (he + hm)
  rw [cutRisk_miss_right P f v h, max_eq_left (by nlinarith only [h, hg, he, hm])]
  change _ = t + b - (t + b) * miss (P v) f
  linear_combination (1 - miss (P v) f) * (he + hm)

theorem windowRisk_integral (P : unitInterval → ProbDist A ℝ) (f : A → Bool)
    (hg : 0 < G) (w m : ℝ) :
    (∫ t in -m..G - m, windowRisk P f G w m t) = G ^ 2 * slab P f w := by
  let r x := cutRisk P f w (projIcc (0 : ℝ) 1 zero_le_one x)
  change (∫ t in -m..G - m, G * r ((m + t) / G)) = _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun t => r (t / G)),
    intervalIntegral.integral_comp_div r hg.ne', smul_eq_mul, add_neg_cancel, zero_div,
    add_sub_cancel, div_self hg.ne', slab, integral_unit, sq, mul_assoc]

end Rati.SLT.Switch
