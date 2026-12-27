/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueBracket

/-!
# Reusable rational bounds for the full-reply branch
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Condensation.Bracket

/-- A certified noise interval gives a full-reply mark and price
interval by checking four rational inequalities at the ends. -/
theorem full_bounds {n : Noise} {p q a b s t : ℚ}
    (k : n.p ∈ Ioo (p : ℝ) q) (u : 0 < p) (v : q < 1 / 2)
    (l : a ∈ Ioo (0 : ℚ) 1) (r : b ∈ Ioo (0 : ℚ) 1)
    (x : (Trial.otherB p a).hi < (scale (1 - a / 2) (Bracket.binary p)).lo)
    (y : (scale (1 - b / 2) (Bracket.binary q)).hi < (Trial.otherB q b).lo)
    (z : s < (scale (1 - b / 2) (Bracket.binary p)).lo)
    (w : (scale (1 - a / 2) (Bracket.binary q)).hi < t) :
    fullRate n ∈ Ioo (a : ℝ) b ∧ fullPrice n ∈ Ioo (s : ℝ) t := by
  let lo : Noise := ⟨p,Rat.cast_pos.mpr u,k.1.trans n.small⟩
  have v' : (q : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr v
  push_cast at v'
  let hi : Noise := ⟨q,n.pos.trans k.2,v'⟩
  have i : lo.p = p := rfl
  have j : hi.p = q := rfl
  have h := (Trial.cost_estimates i l l).2.1
  have g := (Trial.cost_estimates j r r).2.1
  have c := (full_sign lo (Trial.unit l)).1.mp (h.lt (full_estimate i l) x)
  have d := (full_sign hi (Trial.unit r)).2.mp ((full_estimate j r).lt g y)
  have m : lo.p < n.p := k.1
  have e : n.p < hi.p := k.2
  have low := c.trans (full_rate_strict m)
  have high := (full_rate_strict e).trans d
  refine ⟨⟨low,high⟩,?_⟩
  have f : (s : ℝ) < Priority.left lo.p b 1 :=
    lt_of_lt_of_le (Rat.cast_lt.mpr z) (full_estimate i r).1
  have o : Priority.left hi.p a 1 < (t : ℝ) :=
    lt_of_le_of_lt (full_estimate j l).2 (Rat.cast_lt.mpr w)
  rw [full_eq]
  exact ⟨(f.trans_le (left_noise m.le (Trial.unit r) (by norm_num))).trans (full_strict n high),
    (full_strict n low).trans ((left_noise e.le (Trial.unit l) (by norm_num)).trans_lt o)⟩

end Rati.Condensation.NoisyParity.Masks.Dialogue
