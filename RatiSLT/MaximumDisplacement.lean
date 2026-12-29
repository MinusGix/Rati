/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MaximumCutRisk

/-! # Bounding worst loss by the displacement of the switch

For the lower bound choose a population exactly halfway from
the putative upper bound on oracle error to the displaced
switch. The shortfall squared is bounded by a product.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool} {g : A → Bool}
variable {i j : A}
open LikelihoodOrder

theorem maxCut_shortfall (hc : ∀ i, Continuous fun u => P u i)
    (hw : 0 ≤ w) (hz : z ≤ 1) (hh : ∀ x, cutRisk P f z x ≤ a)
    (hm : maxCut P f w ≤ z - w) :
    (z - w - maxCut P f w) ^ 2 ≤ 4 * ((z - w) * a) := by
  let m := maxCut P f w
  have h₀ : 0 ≤ m := maxCut_nonneg hc f w
  have ht : m ≤ z - w := hm
  let x : unitInterval := ⟨(w + m + z) / 2, by linarith, by linarith⟩
  have hv : x.val = (w + m + z) / 2 := rfl
  have hl : w ≤ x.val := by linarith
  have hr : x.val ≤ z := by linarith
  have h₁ : cutRisk P f w x ≤ m := cutRisk_le_maxCut hc f _ x
  have h₂ := hh x
  rw [cutRisk_accept _ _ _ hl] at h₁
  rw [cutRisk_miss_left _ _ _ hr] at h₂
  have h₃ : z - x.val ≤ (z - w) * miss (P x) f := by
    have he := congrArg ((x.val - w) * ·) (accept_add_miss (P x) f)
    linarith only [he, h₁, hv, mul_nonneg (sub_nonneg.mpr hr) (miss_nonneg (P x) f)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hr)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (hl.trans hr))
  change (z - w - m) ^ 2 ≤ _
  rw [hv] at h₄ h₅
  linarith only [h₄, h₅]

theorem maxCut_displacement (hc : ∀ i, Continuous fun u => P u i)
    (hw : 0 ≤ w) (hwz : w ≤ z) (hz : z ≤ 1) (hh : ∀ x, cutRisk P f z x ≤ a)
    (ht : 0 ≤ t) :
    |t * maxCut P f w - t * (z - w)| ≤
      t * a + √(4 * (t * (z - w) * (t * a))) := by
  have ha := (cutRisk_nonneg _ _ _ _).trans (hh 0)
  rcases le_total (z - w) (maxCut P f w) with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left he ht))]
    linarith only [mul_le_mul_of_nonneg_left (maxCut_upper hwz hh) ht,
      sqrt_nonneg (4 * (t * (z - w) * (t * a)))]
  refine le_add_of_nonneg_of_le (mul_nonneg ht ha) (le_sqrt_of_sq_le ?_)
  rw [sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (maxCut_shortfall hc hw hz hh he) (sq_nonneg t)]

theorem maxCut_half_of_left (hc : ∀ i, Continuous fun u => P u i)
    (hw : 0 ≤ w) (hwz : w ≤ z) (hz : z ≤ 1)
    (hh : ∀ x : unitInterval, x.val ≤ z → cutRisk P f z x ≤ a) :
    z - w ≤ 2 * (maxCut P f w + a) := by
  let x : unitInterval := ⟨(w + z) / 2, by linarith, by linarith⟩
  have hl : w ≤ x.val := by change w ≤ (w + z) / 2; linarith
  have hr : x.val ≤ z := by change (w + z) / 2 ≤ z; linarith
  have h₁ := cutRisk_le_maxCut hc f w x
  have h₂ := hh x hr
  rw [cutRisk_accept _ _ _ hl] at h₁
  rw [cutRisk_miss_left _ _ _ hr] at h₂
  rw [show x.val = (w + z) / 2 from rfl] at h₁ h₂
  linarith only [h₁, h₂, congrArg ((z - w) * ·) (accept_add_miss (P x) f)]

theorem maxCut_half (hc : ∀ i, Continuous fun u => P u i)
    (hw : 0 ≤ w) (hwz : w ≤ z) (hz : z ≤ 1) (hh : ∀ x, cutRisk P f z x ≤ a) :
    z - w ≤ 2 * (maxCut P f w + a) :=
  maxCut_half_of_left hc hw hwz hz fun x _ => hh x

end Rati.SLT.Switch
