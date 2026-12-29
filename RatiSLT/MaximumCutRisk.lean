/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PointwiseSwitch

/-! # The worst population for a fixed decision

Regret uses the oracle switch w. If the rule instead follows
a later switch z, its worst normalized loss is close to z-w.
The comparison holds even for randomized data records.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool} {g : A → Bool}
variable {i j : A}
open LikelihoodOrder

def maxCut (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (w : ℝ) :=
  ⨆ x, cutRisk P f w x

theorem cutRisk_le_maxCut (hc : ∀ i, Continuous fun u => P u i)
    (f : A → Bool) (w : ℝ) (x : unitInterval) :
    cutRisk P f w x ≤ maxCut P f w :=
  le_ciSup (isCompact_range (cutRisk_continuous hc w f)).bddAbove x

theorem maxCut_attained (hc : ∀ i, Continuous fun u => P u i) (f : A → Bool) (w : ℝ) :
    ∃ x, maxCut P f w = cutRisk P f w x := by
  obtain ⟨x, _, h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (cutRisk_continuous hc w f).continuousOn
  exact ⟨x, le_antisymm (ciSup_le fun y => h (mem_univ y)) (cutRisk_le_maxCut hc f w x)⟩

theorem maxCut_nonneg (hc : ∀ i, Continuous fun u => P u i) (f : A → Bool) (w : ℝ) :
    0 ≤ maxCut P f w :=
  (cutRisk_nonneg _ _ _ 0).trans (cutRisk_le_maxCut hc f w 0)

theorem cutRisk_accept (P : unitInterval → ProbDist A ℝ)
    (f : A → Bool) (x : unitInterval) (hw : w ≤ x.val) :
    cutRisk P f w x = (x.val - w) * accept (P x) f := by
  rw [cutRisk_miss_right _ _ _ hw, ← eq_sub_of_add_eq (accept_add_miss (P x) f)]

theorem cutRisk_later (P : unitInterval → ProbDist A ℝ)
    (f : A → Bool) (x : unitInterval) (hw : w ≤ z) :
    cutRisk P f w x ≤ z - w + cutRisk P f z x := by
  rw [cutRisk_affine, cutRisk_affine]
  change max (w - x.val) 0 + (x.val - w) * accept (P x) f ≤
    z - w + (max (z - x.val) 0 + (x.val - z) * accept (P x) f)
  linarith only [max_le_max (sub_le_sub_right hw x.val) (le_refl (0 : ℝ)),
    mul_le_of_le_one_right (sub_nonneg.mpr hw) (accept_le_one (P x) f)]

theorem maxCut_upper (hw : w ≤ z) (hh : ∀ x, cutRisk P f z x ≤ a) :
    maxCut P f w ≤ z - w + a :=
  ciSup_le fun x => (cutRisk_later _ _ _ hw).trans (by gcongr; exact hh x)

end Rati.SLT.Switch
