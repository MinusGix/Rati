/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateProjection

/-!
# Maximizing the guessing advantage over an interval

Between consecutive reference knots the gap is convex. For a
restricted interval only the two additional edges are needed.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (K : Channel Bool Y ℝ)
    (L : Channel Bool Z ℝ) {l h t ε : ℝ}

private theorem between (x : l ≤ t) (y : t ≤ h) (a : gap K L l ≤ ε) (b : gap K L h ≤ ε)
    (g : ∀ i, cut K i ≤ l ∨ h ≤ cut K i) : gap K L t ≤ ε := by
  rcases x.eq_or_lt with rfl|u
  · exact a
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (u.trans_le y))
  unfold gap at a b ⊢
  linarith only [curve_le L x y,curve_eq K x y g,
    mul_le_mul_of_nonneg_left a (sub_nonneg.mpr y),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr x)]

theorem interval (a : 0 ≤ l) (b : h ≤ 1)
    (p : gap K L l ≤ ε) (q : gap K L h ≤ ε)
    (s : ∀ i, cut K i ∈ Icc l h → gap K L (cut K i) ≤ ε)
    (v : t ∈ Icc l h) : gap K L t ≤ ε := by
  obtain ⟨r,u,x,y,g,f,e⟩ := bracket K ⟨a.trans v.1,v.2.trans b⟩
  apply between K L (max_le g v.1) (le_min f v.2)
  · rcases le_total r l with m|m
    · rwa [max_eq_right m]
    rw [max_eq_left m]
    rcases x with rfl|⟨i,rfl⟩
    · rwa [a.antisymm m]
    exact s i ⟨m,g.trans v.2⟩
  · rcases le_total h u with m|m
    · rwa [min_eq_right m]
    rw [min_eq_left m]
    rcases y with rfl|⟨i,rfl⟩
    · rwa [b.antisymm m] at q
    exact s i ⟨v.1.trans f,m⟩
  intro i
  exact (e i).imp (fun k => k.trans (le_max_left _ _)) (le_trans (min_le_left _ _))

/-- Include the interval ends for a binary decision. -/
def checkPoint (l h : ℝ) : Y ⊕ Bool → ℝ :=
  Sum.elim (cut K) (fun i => if i then h else l)

theorem checkPoint_mem (a : 0 ≤ l) (b : l ≤ h) (c : h ≤ 1) (i) :
    checkPoint K l h i ∈ Icc 0 1 := by
  rcases i with y|(_|_)
  · exact cut_mem K _
  · exact ⟨a,b.trans c⟩
  exact ⟨a.trans b,c⟩

end Rati.Learning.Channel.TwoState
