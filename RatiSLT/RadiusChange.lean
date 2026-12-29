/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorBudget
import RatiSLT.InformationRadius

/-! # Continuity of the capped information radius

The inverse diverges most steeply at zero. A global
square-root estimate continues to hold across the cap.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool} {g : A → Bool}
variable {i j : A}

theorem Geometry.radius_mono (h : Geometry P B k L) (hb : 0 < B) (hk : 0 < k)
    (hx : AtRadius P U x) (hy : AtRadius P a y) (ha : a ≤ U) : y.val ≤ x.val := by
  rcases hx.exact_or_cap with he|he
  · exact h.radius_le hb hk hy (ha.trans_eq he.symm)
  exact hy.half.trans_eq he.symm

theorem Geometry.radius_change (h : Geometry P B k L) (hb : 0 < B) (hk : 0 < k)
    (hx : AtRadius P U x) (hy : AtRadius P a y) (ha : a ≤ U) :
    k * B * (x.val - y.val) ^ 2 ≤ U - a := by
  have ht := h.radius_mono hb hk hx hy ha
  rcases hy.exact_or_cap with he|he
  · have hs := (h.growth y x ht hx.half).1
    have hv := mul_nonneg (mul_nonneg (mul_pos hk hb).le y.property.1) (sub_nonneg.mpr ht)
    linarith only [hv, hs, he, hx.cost]
  have hv := le_antisymm (hx.half.trans_eq he.symm) ht
  rw [hv, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
  exact sub_nonneg.mpr ha

theorem Geometry.prior_radius (h : Geometry P B k L) (hb : 0 < B) (hk : 0 < k)
    (hx : AtRadius P U x) (hy : AtRadius P a y) (hc : 0 < c)
    (ha : U - a ∈ Icc (0 : ℝ) (1 / (c / √B))) :
    |c * x.val - c * y.val| ≤ √((c / √B) / k) :=
  budget_scaled hb hk hc (sub_nonneg.mpr (h.radius_mono hb hk hx hy (sub_nonneg.mp ha.1)))
    ((h.radius_change hb hk hx hy (sub_nonneg.mp ha.1)).trans ha.2)

end Rati.SLT.Switch
