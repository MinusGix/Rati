/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OptimalParts

/-! # Posterior errors when the radius is at or below the switch

The continuous risk pays only the local testing cost.
The missed endpoint probability is at most a constant
times the exponential of the negative log stake.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U w : ℝ} {x : unitInterval} {f : A → Bool}

theorem Geometry.below_parts (h : Geometry P B k L) (hf : Optimal P f B U w)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hu : 0 ≤ U)
    (hx : AtRadius P U x) (he : x.val ≤ w) (hw : 0 < w) (hw' : w ≤ 1 / 3) :
    miss (P 0) f ≤ (upperFactor k L + 1) * exp (-U) ∧
      B * (∫ y, cutRisk P f w y) ≤ upperFactor k L * min (B * w ^ 2) 1 := by
  obtain ⟨g, hg⟩ := h.radius_upper hb hk hl hu hx hw hw'
  have hh := (hf g).trans hg
  rw [profile, max_eq_right (sub_nonpos.mpr he), zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, add_zero] at hh
  refine ⟨?_, (slab_part _ _ _ _ hu).trans hh⟩
  have ht := hh.trans (mul_le_of_le_one_right (upperFactor_pos k L).le (min_le_right _ _))
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  linarith only [ht, endpoint_part P f hb.le U w, miss_le_one (P 0) f]

end Rati.SLT.Switch
