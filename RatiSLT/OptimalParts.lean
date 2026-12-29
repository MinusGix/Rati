/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RadiusUpper
import RatiSLT.OptimalDisagreement

/-! # Endpoint and continuous errors of a calibrated rule

The two bounds use the training information budget only.
They can be recombined under a different evaluation prior.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U w : ℝ} {x : unitInterval} {f : A → Bool}

def partBound (k L U : ℝ) := upperFactor k L * (1 + U / k) + 1

theorem Geometry.profile_budget (h : Geometry P B k L)
    (hb : 0 < B) (hk : 0 < k) (hx : AtRadius P U x) (hw : 0 ≤ w) :
    profile B w x.val ≤ 1 + U / k := by
  refine add_le_add (min_le_right _ _) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hw) x.property.1) 2)
      hb.le).trans ?_)
  rw [le_div_iff₀ hk]
  exact le_trans (le_of_eq (by ring : B * x.val ^ 2 * k = k * B * x.val ^ 2))
    ((h.bounds hx.half).1.trans hx.cost)

theorem Geometry.optimal_parts (h : Geometry P B k L) (hf : Optimal P f B U w)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hu : 0 ≤ U)
    (hw : 0 < w) (hw' : w ≤ 1 / 3) :
    exp U * miss (P 0) f ≤ partBound k L U ∧
      B * (∫ x, cutRisk P f w x) ≤ partBound k L U := by
  have hx := h.radius_spec hu
  obtain ⟨g, hg⟩ := h.radius_upper hb hk hl hu hx hw hw'
  have hh := (hf g).trans (hg.trans (mul_le_mul_of_nonneg_left
    (h.profile_budget hb hk hx hw.le) (upperFactor_pos k L).le))
  unfold partBound
  constructor
  · linarith only [hh, endpoint_part P f hb.le U w, miss_le_one (P 0) f]
  exact (slab_part P f B w hu).trans (hh.trans (le_add_of_nonneg_right zero_le_one))

theorem partBound_log (k L d : ℝ) (hb : 1 ≤ log B) :
    partBound k L (d * log B) ≤ partBound k L d * log B := by
  simp only [partBound, div_eq_mul_inv]
  linarith only [hb, le_mul_of_one_le_right (upperFactor_pos k L).le hb]

end Rati.SLT.Switch
