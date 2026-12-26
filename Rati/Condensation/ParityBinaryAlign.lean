/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryNear

/-!
# Narrowing to aligned marks of nearly the critical bias
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

theorem Span.range {n : Noise} (h : Span n) :
    2 * n.p ∈ Icc (0.32 : ℝ) 0.33 ∧ 2 * (1 - n.p) ∈ Icc (1.679 : ℝ) 1.68 := by
  norm_num [Span,Bound.low,Bound.high] at h
  constructor <;> constructor <;> linarith

theorem entropy_range {p l u : ℚ} (hp : p ∈ Ioo (0 : ℚ) 1)
    (hl : l ≤ (Fast.binaryLog p).lo) (hu : (Fast.binaryLog p).hi ≤ u) :
    binEntropy p ∈ Icc (l : ℝ) u :=
  ⟨(Rat.cast_le.mpr hl).trans (Fast.bit_spec hp).1,
    (Fast.bit_spec hp).2.trans (Rat.cast_le.mpr hu)⟩

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    {T : Channel n I J S} {x : ℝ} {i : I} {j : J}
variable (p : T.Pair x i j) (w : T.Under n.target) (h : Span n)
include p w h

/-- The intersection on opposite bits still costs one of the readers. -/
theorem Pair.aligned : T.x.bit i = T.y.bit j := by
  by_contra e
  have b := entropy_range (p := 0.016) (l := 0.082033) (u := 0.082034)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c := p.left.opposite p.right e
  have m : 0.016 ≤ x * (2 * n.p) :=
    (by norm_num : (0.016:ℝ) ≤ 0.05 * 0.32).trans
      (mul_le_mul p.size.1 h.range.1.1 (by norm_num) p.pos.le)
  refine p.reject w h Cases.opposite (by norm_num; constructor <;> linarith [p.size.1,p.size.2])
    (p.left.different p.right e) (p.right.different p.left (Ne.symm e)) b.1
    (δ := 0.225) (by norm_num) ?_
  apply p.budget c (k := 1.2) (by norm_num) (by norm_num at m ⊢; exact m) (by norm_num)
  · norm_num at b ⊢
    linarith only [b.2]
  · norm_num
  · norm_num
  linarith only [h.range.1.2]

theorem Pair.above : 0.06 < x := by
  by_contra! u
  have b := entropy_range (p := 0.083) (l := 0.286035) (u := 0.286036)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e := p.aligned w h
  have c := p.left.corner p.right e
  have m : 0.083 ≤ x * (2 * (1 - n.p)) :=
    (by norm_num : (0.083:ℝ) ≤ 0.05 * 1.679).trans
      (mul_le_mul p.size.1 h.range.2.1 (by norm_num) p.pos.le)
  refine p.reject w h Cases.before (by norm_num; constructor <;> linarith [p.size.1])
    (p.left.same p.right e) (p.right.same p.left e.symm) b.1 (δ := 0.19) (by norm_num) ?_
  apply p.budget c (k := 0.8) (by norm_num) (by norm_num at m ⊢; exact m) (by norm_num)
  · norm_num at b ⊢
    linarith only [b.2]
  · norm_num
  · norm_num
  linarith only [h.range.2.2]

theorem Pair.below : x < 0.07 := by
  by_contra! u
  have b := entropy_range (p := 0.1175) (l := 0.361914) (u := 0.361915)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e := p.aligned w h
  have c := p.left.corner p.right e
  have m : 0.1175 ≤ x * (2 * (1 - n.p)) :=
    (by norm_num : (0.1175:ℝ) ≤ 0.07 * 1.679).trans
      (mul_le_mul u h.range.2.1 (by norm_num) p.pos.le)
  refine p.reject w h Cases.after (by norm_num; constructor <;> linarith [p.size.2])
    (p.left.same p.right e) (p.right.same p.left e.symm) b.1 (δ := 0.253) (by norm_num) ?_
  apply p.budget c (k := 0.8) (by norm_num) (by norm_num at m ⊢; exact m) (by norm_num)
  · norm_num at b ⊢
    linarith only [b.2]
  · norm_num
  · norm_num
  linarith only [h.range.2.2]

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
