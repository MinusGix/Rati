/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PointwiseSwitch
import RatiSLT.RadiusUpper

/-! # Disagreement very near the endpoint

A cutoff smaller than one statistical resolution calls for
a stronger bound. The weighted loss controls how often the
high action is taken, so disagreement is at most a multiple
of the entire interval where the switch predicts high.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool} {g : A → Bool}
variable {i j : A}
open LikelihoodOrder

theorem disagreement_le (hc : ∀ i, Continuous fun u => P u i)
    (f : A → Bool) (hz : 0 ≤ z) :
    disagreement P f z ≤ frequency P f + z := by
  unfold disagreement
  linarith only [frequency_errors hc f z, leftError_le hc f hz]

theorem profile_le_radius (hb : 0 ≤ B) (hw : 0 ≤ w) (x : unitInterval) :
    profile B w x.val ≤ 2 * (B * max x.val w ^ 2) := by
  have he := le_max_right x.val w
  have hm : max (x.val - w) 0 ≤ max x.val w :=
    max_le ((sub_le_self x.val hw).trans (le_max_left _ _)) (hw.trans he)
  unfold profile
  linarith only [min_le_left (B * w ^ 2) 1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw he 2) hb,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) hm 2) hb]

theorem Geometry.short_disagreement (h : Geometry P B k L) (hf : Optimal P f B U w)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hu : 0 ≤ U) (hx : AtRadius P U x)
    (hw : 0 < w) (hw' : w ≤ 1 / 3) :
    disagreement P f (max x.val w) ≤ (2 + 2 * √(upperFactor k L)) * max x.val w := by
  obtain ⟨g, hg⟩ := h.radius_upper hb hk hl hu hx hw hw'
  have ha := upperFactor_pos k L
  have hs := ((mul_le_mul_of_nonneg_left
    (frequency_risk h.continuous f ⟨hw.le, by linarith⟩) hb.le).trans
    (slab_part P f B w hu)).trans ((hf g).trans (hg.trans
      (mul_le_mul_of_nonneg_left (profile_le_radius hb.le hw.le x) ha.le)))
  have hz : w ≤ max x.val w := le_max_right _ _
  have hm : frequency P f - w ≤ 2 * √(upperFactor k L) * max x.val w := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt ha.le]
    apply (mul_le_mul_iff_right₀ hb).mp
    linarith only [hs]
  linarith only [hm, hz, disagreement_le h.continuous f (hw.le.trans hz)]

def disagreementConstant (k L : ℝ) := max (2 + 2 * √(upperFactor k L)) (actionConstant k L)

theorem disagreementConstant_pos (k L : ℝ) : 0 < disagreementConstant k L :=
  (actionConstant_pos k L).trans_le (le_max_right _ _)

theorem Geometry.disagreement_scale (h : Geometry P B k L) (hf : Optimal P f B U w)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hu : 0 ≤ U) (hx : AtRadius P U x)
    (he : divergence P x = U) (hw : 0 < w) (hw' : w ≤ 1 / 3) :
    disagreement P f (max x.val w) ≤
      disagreementConstant k L * min (max x.val w) (1 / √B) := by
  rw [mul_min_of_nonneg _ _ (disagreementConstant_pos _ _).le]
  refine le_min ((h.short_disagreement hf hb hk hl hu hx hw hw').trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_of_le_right hw.le))) ?_
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (sqrt_pos.mpr hb), mul_comm]
  exact (h.optimal_disagreement hf hb hk hl hu hx he hw (by linarith)).trans (le_max_right _ _)

end Rati.SLT.Switch
