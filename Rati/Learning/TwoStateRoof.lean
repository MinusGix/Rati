/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStatePrior

/-!
# A finite formula for the best chord at a given prior

Store one value per ordered pair of knots, with zero for pairs
that do not straddle the prior. Equal knots need no division.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {I : Type*} (x f : I → ℝ) (p : ℝ)

/-- Non-straddling pairs contribute only the default zero. -/
def chordValue (i j : I) :=
  if x i ≤ p ∧ p ≤ x j then
    if x i < x j then ((x j - p) * f i + (p - x i) * f j) / (x j - x i)
    else f i
  else 0

def roof [Fintype I] [Nonempty I] :=
  max 0 (finMax fun z : I × I => chordValue x f p z.1 z.2)

theorem roof_iff [Fintype I] [Nonempty I] {ε : ℝ} :
    roof x f p ≤ ε ↔ 0 ≤ ε ∧ Above x f p ε := by
  rw [roof,max_le_iff,finMax_le_iff]
  refine and_congr_right fun e => ⟨fun h i j l a b u v m t => ?_,?_⟩
  · have r : x i ≤ p := by
      linarith only [t,congrArg (· * x i) m,mul_le_mul_of_nonneg_left l v]
    have s : p ≤ x j := by
      linarith only [t,congrArg (· * x j) m,mul_le_mul_of_nonneg_left l u]
    have k := h (i,j)
    change chordValue x f p i j ≤ ε at k
    rw [chordValue,ite_eq_left ⟨r,s⟩] at k
    rcases l.eq_or_lt with g|g
    · rw [ite_eq_right g.not_lt] at k
      have b' := h (j,j)
      have q : x j = p := le_antisymm (g ▸ r) s
      have o : f j ≤ ε := by simpa [chordValue,q] using b'
      linarith only [congrArg (· * ε) m,mul_le_mul_of_nonneg_left k u,
        mul_le_mul_of_nonneg_left o v]
    rw [ite_eq_left g,div_le_iff₀ (sub_pos.mpr g)] at k
    apply le_of_mul_le_mul_left _ (sub_pos.mpr g)
    linarith only [k,congrArg (· * (x j * f i - x i * f j)) m,congrArg (· * (f j - f i)) t]
  rintro h ⟨i,j⟩
  change chordValue x f p i j ≤ ε
  rw [chordValue]
  split
  next b =>
    split
    next r =>
      exact (div_le_iff₀ (sub_pos.mpr r)).mpr
        ((Above.chord _ _ h b.1 b.2 r).trans_eq (mul_comm _ _))
    next r => exact Above.point _ _ h (le_antisymm b.1 (b.2.trans (le_of_not_gt r)))
  exact e

/-- The highest point of a concave envelope over an interval can
be found by clipping any highest knot to the interval. -/
def clip (l h t : ℝ) := max l (min t h)

theorem clip_mem {l h : ℝ} (b : l ≤ h) (t : ℝ) :
    clip l h t ∈ Icc l h :=
  ⟨le_max_left _ _,max_le b (min_le_right _ _)⟩

theorem projected [Finite I] {l h ε : ℝ} (b : l ≤ h)
    {i} (g : ∀ j, f j ≤ f i) :
    (∀ t ∈ Icc l h, Above x f t ε) ↔ Above x f (clip l h (x i)) ε := by
  refine ⟨fun a => a _ (clip_mem b _),fun a t u => ?_⟩
  rcases le_or_gt (f i) ε with e|e
  · exact above_of_line x f (d := 0) fun j => by simpa using (g j).trans e
  obtain ⟨m,d⟩ := line_of_above x f a
  have r : 0 < m * (x i - clip l h (x i)) := by linarith only [e,d i]
  apply above_of_line x f (d := m)
  intro j
  rcases mul_pos_iff.mp r with ⟨k,q⟩|⟨k,q⟩
  · have y : h ≤ clip l h (x i) := by
      have w : h < x i := (min_lt_iff.mp ((le_max_right l (min (x i) h)).trans_lt
        (sub_pos.mp q))).resolve_left (lt_irrefl _)
      exact (min_eq_right w.le).symm.trans_le (le_max_right _ _)
    exact (d j).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (u.2.trans y) _) k.le) _)
  have y : clip l h (x i) ≤ l := by
    have w : x i < l := (lt_max_iff.mp (sub_neg.mp q)).resolve_right
      (min_le_left _ _).not_gt
    exact max_le le_rfl ((min_le_left _ _).trans w.le)
  exact (d j).trans (add_le_add_right (mul_le_mul_of_nonpos_left
    (sub_le_sub_left (y.trans u.1) _) k.le) _)

end Rati.Learning.Channel.TwoState
