/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ThresholdGeometry

/-! # The information radius for an endpoint stake

Invert the joint KL divergence up to one half. Once the budget
exceeds the divergence there, stop at one half. The cap keeps
both a proof interval and a no-data comparison available.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U : ℝ} {x y : unitInterval}

structure AtRadius (P : unitInterval → ProbDist A ℝ) (U : ℝ) (x : unitInterval) : Prop where
  half : x.val ≤ 1 / 2
  cost : divergence P x ≤ U
  exact_or_cap : divergence P x = U ∨ x.val = 1 / 2

def radius (P : unitInterval → ProbDist A ℝ) (U : ℝ) : unitInterval :=
  Classical.epsilon (AtRadius P U)

theorem Geometry.radius_spec (h : Geometry P B k L) (hu : 0 ≤ U) : AtRadius P U (radius P U) := by
  refine Classical.epsilon_spec ?_
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  rcases le_total (divergence P m) U with hh|hh
  · exact ⟨m, le_rfl, hh, Or.inr rfl⟩
  have hm : (0 : unitInterval) ≤ m := m.property.1
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hm h.continuous_divergence.continuousOn
    (show U ∈ Icc (divergence P 0) (divergence P m) from ⟨h.zero.symm ▸ hu, hh⟩)
  exact ⟨x, hx.2, he.le, Or.inl he⟩

theorem Geometry.radius_le (h : Geometry P B k L) (hb : 0 < B) (hk : 0 < k)
    (hx : AtRadius P U x) (he : U ≤ divergence P y) : x.val ≤ y.val := by
  by_contra! hh
  exact (h.strict hb hk hh hx.half).not_ge (hx.cost.trans he)

theorem Geometry.radius_unique (h : Geometry P B k L) (hb : 0 < B) (hk : 0 < k)
    (hx : AtRadius P U x) (hy : AtRadius P U y) : x = y := by
  have hh (v u : unitInterval) (hv : AtRadius P U v) (hu : AtRadius P U u) :
      v.val ≤ u.val := by
    rcases hu.exact_or_cap with he|he
    · exact h.radius_le hb hk hv he.ge
    exact hv.half.trans_eq he.symm
  exact Subtype.ext (le_antisymm (hh _ _ hx hy) (hh _ _ hy hx))

theorem Geometry.radius_comparison (h : Geometry P B k L) (hb : 0 < B) (hk : 0 < k)
    (hu : 0 ≤ U) (hy : y.val < 1 / 2) :
    (radius P U).val ≤ y.val ↔ U ≤ divergence P y := by
  have hr := h.radius_spec hu
  refine ⟨fun hh => ?_, h.radius_le hb hk hr⟩
  have he := hr.exact_or_cap.resolve_right (hh.trans_lt hy).ne
  rw [← he]
  rcases hh.lt_or_eq with ht|ht
  · exact (h.strict hb hk ht hy.le).le
  exact (congrArg (divergence P) (Subtype.ext ht)).le

end Rati.SLT.Switch
