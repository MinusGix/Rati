/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MaximumCutRisk

/-! # A lower bound on the worst conditional prediction loss

The two populations are symmetric around the actual oracle
switch, so their mixture fractions sum to at most one. Every
rule must err on one of them if their data laws are close.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool} {g : A → Bool}
variable {i j : A}
open LikelihoodOrder

theorem miss_accept_tv (p q : ProbDist A ℝ) (f : A → Bool) :
    1 - tvDist p q ≤ miss p f + accept q f := by
  have hh : |accept p f - accept q f| ≤ tvDist p q :=
    abs_expect_sub_le_tvDist _ _ _ (fun _ => by split <;> norm_num)
      (fun _ => by split <;> norm_num)
  linarith only [le_trans (le_abs_self _) hh, accept_add_miss p f]

theorem maxCut_pair (hc : ∀ i, Continuous fun u => P u i) (f : A → Bool)
    (ha : 0 ≤ a) (hx : x.val = w - a) (hy : y.val = w + a)
    (hh : tvDist (P x) (P y) ≤ 1 / 2) :
    a / 4 ≤ maxCut P f w := by
  have h₁ := cutRisk_le_maxCut hc f w x
  have h₂ := cutRisk_le_maxCut hc f w y
  rw [cutRisk_miss_left _ _ _ (by linarith), hx, sub_sub_cancel] at h₁
  rw [cutRisk_accept _ _ _ (by linarith), hy, add_sub_cancel_left] at h₂
  have he : 1 / 2 ≤ miss (P x) f + accept (P y) f :=
    le_trans (by linarith only [hh]) (miss_accept_tv _ _ _)
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left he ha]

theorem maxCut_lower (hc : ∀ i, Continuous fun u => P u i) (f : A → Bool)
    (ht : 0 < T) (hk : 0 < k) (hw : w ∈ Icc (0 : ℝ) (1 / 2))
    (hh : ∀ u v : unitInterval, u.val + v.val ≤ 1 →
      tvDist (P u) (P v) ≤ k * T * |u.val - v.val|) :
    min 1 (1 / (4 * k)) / 4 * min w (1 / T) ≤ maxCut P f w := by
  let a := min 1 (1 / (4 * k)) * min w (1 / T)
  have h₀ := hw.1
  have ha : 0 ≤ a := by unfold a; positivity
  have hl : a ≤ w :=
    (mul_le_of_le_one_left (le_min hw.1 (by positivity)) (min_le_left _ _)).trans (min_le_left _ _)
  have hr : a ≤ 1 / (4 * k) * (1 / T) :=
    mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hw.1 (by positivity)) (by positivity)
  have hx : w - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hw.2]⟩
  have hy : w + a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hw.2]⟩
  refine le_trans (le_of_eq (show _ = a / 4 by unfold a; ring))
    (maxCut_pair hc f ha (x := ⟨_, hx⟩) (y := ⟨_, hy⟩) rfl rfl ?_)
  refine (hh _ _ (by change w - a + (w + a) ≤ 1; linarith [hw.2])).trans ?_
  change k * T * |w - a - (w + a)| ≤ _
  rw [abs_of_nonpos (by linarith)]
  field_simp at hr
  linarith

end Rati.SLT.Switch
