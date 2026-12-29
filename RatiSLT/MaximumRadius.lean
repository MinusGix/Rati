/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.StakeOrder
import RatiSLT.MaximumDisplacement

/-! # Worst regret when the information radius reaches its cap

At the cap, lower the prior stake just to the divergence
there. The weaker rule misses the endpoint more often and
therefore gives the needed one-sided comparison.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool} {g : A → Bool}
variable {i j : A}
open LikelihoodOrder

theorem maxCut_le_one (P : unitInterval → ProbDist A ℝ) (f : A → Bool)
    (hw : w ∈ Icc (0 : ℝ) 1) : maxCut P f w ≤ 1 := by
  refine ciSup_le fun u => ?_
  rcases le_total u.val w with hu|hu
  · rw [cutRisk_miss_left _ _ _ hu]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hu) (miss_le_one _ _)).trans
      ((sub_le_self _ u.property.1).trans hw.2)
  rw [cutRisk_accept _ _ _ hu]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hu) (accept_le_one _ _)).trans
    ((sub_le_self _ hw.1).trans u.property.2)

theorem Geometry.maximum_lower (h : Geometry P B k L) (ho : Ordered P)
    (hf : Optimal P f B U w) (hb : 0 < B) (hk : 0 < k) (hl : 0 < L)
    (hx : AtRadius P U x) (hw : 0 < w) (hw' : w ≤ 1 / 2) :
    max x.val w - w ≤ 2 * (maxCut P f w + actionConstant k L / √B) := by
  obtain ⟨g, hg, hm⟩ := hf.weaker h.continuous (h.positive 0) hx.cost
  have ha : AtRadius P (divergence P x) x := ⟨hx.half, le_rfl, Or.inl rfl⟩
  have hu := le_trans (by positivity) (h.bounds hx.half).1
  have hz : max x.val w ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_of_le_right hw.le, (max_le hx.half hw').trans (by norm_num)⟩
  refine maxCut_half_of_left h.continuous hw.le (le_max_right _ _) hz.2 ?_
  intro v hv
  have he := hg.pointwise h.continuous hb hu ⟨hw, by linarith⟩ ho hz v
  rw [cutRisk_miss_left _ _ _ hv] at he ⊢
  refine (mul_le_mul_of_nonneg_left (hm v) (sub_nonneg.mpr hv)).trans (he.trans ?_)
  rw [le_div_iff₀ (sqrt_pos.mpr hb), mul_comm]
  exact h.optimal_disagreement hg hb hk hl hu ha rfl hw hw'

theorem Geometry.maximum_upper (h : Geometry P B k L) (ho : Ordered P)
    (hf : Optimal P f B U w) (hb : 0 < B) (hk : 0 < k) (hl : 0 < L)
    (hx : AtRadius P U x) (hw : 0 < w) (hw' : w ≤ 1 / 3) :
    maxCut P f w ≤ 6 * (max x.val w - w) + actionConstant k L / √B := by
  have ha : 0 ≤ actionConstant k L / √B := div_nonneg (actionConstant_pos _ _).le (sqrt_nonneg _)
  have hw₁ : w ≤ 1 := by linarith
  rcases hx.exact_or_cap with he|he
  · have hu := (le_trans (by positivity) (h.bounds hx.half).1).trans hx.cost
    have hz : max x.val w ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_of_le_right hw.le, max_le (hx.half.trans (by norm_num)) hw₁⟩
    have hd := h.optimal_disagreement hf hb hk hl hu hx he hw (by linarith)
    have hh := maxCut_upper (le_max_right x.val w)
      (hf.pointwise h.continuous hb hu ⟨hw, hw₁⟩ ho hz)
    refine hh.trans (add_le_add (le_mul_of_one_le_left
      (sub_nonneg.mpr (le_max_right _ _)) (by norm_num)) ?_)
    rw [le_div_iff₀ (sqrt_pos.mpr hb), mul_comm]
    exact hd
  exact (maxCut_le_one P f ⟨hw.le, hw₁⟩).trans
    (by linarith only [ha, hw', he, le_max_left x.val w])

end Rati.SLT.Switch
