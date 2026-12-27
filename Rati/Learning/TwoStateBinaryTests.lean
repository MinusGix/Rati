/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateBinary

/-!
# Only one additional prior is needed to price all binary decisions

The largest attainable two-action advantage at fixed weights is
detected at a reference breakpoint or the normalized weights.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (K : Channel Bool Y ℝ)
    (L : Channel Bool Z ℝ) {l t r s ε : ℝ} {w : Bool → ℝ}

theorem factor_left (p : ∀ i, 0 < w i)
    (c : s / w false = (1 - s) / w true) (g : t ≤ s) :
    factor w t = (1 - t) / w true :=
  max_eq_right ((div_le_div_of_nonneg_right g (p false).le).trans
    (c.trans_le (div_le_div_of_nonneg_right (sub_le_sub_left g _) (p true).le)))

theorem factor_right (p : ∀ i, 0 < w i)
    (c : s / w false = (1 - s) / w true) (g : s ≤ t) :
    factor w t = t / w false :=
  max_eq_left ((div_le_div_of_nonneg_right (sub_le_sub_left g _) (p true).le).trans
    (c.symm.trans_le (div_le_div_of_nonneg_right g (p false).le)))

private theorem segment (p : ∀ i, 0 < w i) (c : s / w false = (1 - s) / w true)
    (x : l ≤ t) (y : t ≤ r) (a : gap K L l ≤ factor w l * ε)
    (b : gap K L r ≤ factor w r * ε)
    (g : ∀ i, cut K i ≤ l ∨ r ≤ cut K i) (side : r ≤ s ∨ s ≤ l) :
    gap K L t ≤ factor w t * ε := by
  rcases x.eq_or_lt with rfl|u
  · exact a
  have d : (r - l) * (factor w t * ε) =
      (r - t) * (factor w l * ε) + (t - l) * (factor w r * ε) := by
    rcases side with e|e
    · rw [factor_left p c (y.trans e),factor_left p c (x.trans (y.trans e)),factor_left p c e]
      ring
    rw [factor_right p c (e.trans x),factor_right p c e,factor_right p c (e.trans (x.trans y))]
    ring
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (u.trans_le y))
  unfold gap at a b ⊢
  linarith only [curve_le L x y,curve_eq K x y g,d,
    mul_le_mul_of_nonneg_left a (sub_nonneg.mpr y),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr x)]

theorem binary_iff_tests (p : ∀ i, 0 < w i) (v : s ∈ Icc 0 1)
    (c : s / w false = (1 - s) / w true) :
    Binary K L w ε ↔ 0 ≤ ε ∧ gap K L s ≤ factor w s * ε ∧
      ∀ y, gap K L (cut K y) ≤ factor w (cut K y) * ε := by
  rw [binary_curve_iff K L p]
  refine ⟨fun ⟨e,h⟩ => ⟨e,h s v,fun y => h _ (cut_mem K y)⟩,?_⟩
  rintro ⟨e,b,h⟩
  refine ⟨e,fun t i => ?_⟩
  obtain ⟨l,r,u,z,x,y,g⟩ := bracket K i
  have m : gap K L l ≤ factor w l * ε := by
    rcases u with rfl|⟨j,rfl⟩
    · rw [gap,curve_zero,curve_zero,sub_self]
      exact mul_nonneg (factor_pos p ⟨le_rfl,zero_le_one⟩).le e
    exact h j
  have n : gap K L r ≤ factor w r * ε := by
    rcases z with rfl|⟨j,rfl⟩
    · rw [gap,curve_one,curve_one,sub_self]
      exact mul_nonneg (factor_pos p ⟨zero_le_one,le_rfl⟩).le e
    exact h j
  by_cases a : r ≤ s ∨ s ≤ l
  · exact segment K L p c x y m n g a
  push Not at a
  rcases le_total t s with k|k
  · exact segment K L p c x k m b
      (fun j => (g j).imp_right (a.1.le.trans ·)) (Or.inl le_rfl)
  exact segment K L p c k y b n
    (fun j => (g j).imp_left (fun u => u.trans a.2.le)) (Or.inr le_rfl)

end Rati.Learning.Channel.TwoState
