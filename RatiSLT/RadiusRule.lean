/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RadiusLower

/-! # A rule at the larger of the switch and the information radius

When the radius is below its cap, the likelihood test makes
the contribution from the endpoint at most one in units of
local regret. The remaining charge is quadratic in the shift.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U w : ℝ} {x : unitInterval}

theorem Geometry.radius_rule (h : Geometry P B k L)
    (hb : 0 < B) (hk : 0 < k)
    (hx : AtRadius P U x) (he : divergence P x = U)
    (hw : 0 < w) (hw' : w ≤ 1 / 2) :
    ∃ f, loss P f B U w ≤ 1 + 4 / k + B * max (x.val - w) 0 ^ 2 := by
  let t := max x.val w
  have ht : t ≤ 1 / 2 := max_le hx.half hw'
  let v : unitInterval := ⟨t, hw.le.trans (le_max_right _ _), ht.trans (by norm_num)⟩
  have hv : w ≤ v.val := le_max_right _ _
  have hxv : x.val ≤ v.val := le_max_left _ _
  have hh : U ≤ divergence P v := by
    rw [← he]
    rcases hxv.lt_or_eq with hm|hm
    · exact (h.strict hb hk hm ht).le
    exact (congrArg (divergence P) (Subtype.ext hm)).le
  obtain ⟨f, hf, hg⟩ := h.test v ⟨hw.trans_le hv, ht⟩
  have hm : miss (P 0) f ≤ exp (-U) := by
    have hy := hf w hw.le
    rw [cutRisk_miss_zero _ _ hw.le] at hy
    exact ((mul_le_mul_iff_right₀ hw).mp hy).trans (exp_le_exp.mpr (neg_le_neg hh))
  have ha : (exp U - 1) * miss (P 0) f ≤ 1 := by
    refine (mul_le_mul (sub_le_self _ one_pos.le) hm (miss_nonneg _ _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hs := gate_integral h.continuous ⟨hw.le, by linarith⟩ hv ht (mul_pos hk hb) hg
  refine ⟨f, (add_le_add ha (mul_le_mul_of_nonneg_left hs hb.le)).trans_eq ?_⟩
  have hy : v.val - w = max (x.val - w) 0 := by
    change max x.val w - w = _
    rw [← max_sub_sub_right, sub_self]
  rw [hy, mul_add B, show B * (4 / (k * B)) = 4 / k by field_simp]
  ring

theorem loss_safe (P : unitInterval → ProbDist A ℝ) (B U : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
    loss P (fun _ => false) B U w = (exp U - 1) + B * (w ^ 2 / 2) := by
  have he (u) : cutRisk P (fun _ => false) w u = max (w - u.val) 0 := by
    simp [cutRisk, cutLoss, ProbDist.expect_const]
  simp only [loss, he, integral_ramp hw]
  simp [miss, ProbDist.expect_const]

theorem Geometry.loss_left (h : Geometry P B k L) (U : ℝ) (hb : 0 ≤ B) (hw : 0 ≤ w) :
    loss P (fun _ => true) B U w ≤ B := by
  have hi : Integrable (cutRisk P (fun _ => true) w) volume :=
    (cutRisk_continuous h.continuous w _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh : (∫ x, cutRisk P (fun _ => true) w x) ≤ 1 := by
    refine le_trans (integral_mono hi (integrable_const (1 : ℝ)) ?_) (by simp)
    intro u
    simp only [cutRisk, cutLoss, ↓reduceIte, ProbDist.expect_const]
    exact max_le ((sub_le_self _ hw).trans u.property.2) zero_le_one
  simpa [loss, miss, ProbDist.expect_const] using mul_le_of_le_one_right hb hh

end Rati.SLT.Switch
