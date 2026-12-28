/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityNewton

/-!
# A fixed neighborhood of the priority crossing

All probabilities entering the logarithms stay at least one percent
from zero. The same bounds cover a trial point and the exact root.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Real Set

structure Box (x : Point ℝ) : Prop where
  p : x.p ∈ Icc (0.15 : ℝ) 0.16
  q : x.q ∈ Icc (0.12 : ℝ) 0.13
  r : x.r ∈ Icc (0.14 : ℝ) 0.15

namespace Box

variable {a b c d u v : ℝ} {x : Point ℝ}

theorem widen (h : u ∈ Icc a b) (l : c ≤ a := by norm_num)
    (r : b ≤ d := by norm_num) : u ∈ Icc c d := Icc_subset_Icc l r h

theorem mul (h : u ∈ Icc a b) (i : v ∈ Icc c d)
    (l : 0 ≤ a := by norm_num) (r : 0 ≤ c := by norm_num) :
    u * v ∈ Icc (a*c) (b*d) :=
  ⟨mul_le_mul h.1 i.1 r (l.trans h.1),mul_le_mul h.2 i.2 (r.trans i.1) (l.trans (h.1.trans h.2))⟩

theorem add (h : u ∈ Icc a b) (i : v ∈ Icc c d) : u + v ∈ Icc (a+c) (b+d) :=
  ⟨add_le_add h.1 i.1,add_le_add h.2 i.2⟩

theorem sub (h : u ∈ Icc a b) (i : v ∈ Icc c d) : u - v ∈ Icc (a-d) (b-c) :=
  ⟨sub_le_sub h.1 i.2,sub_le_sub h.2 i.1⟩

theorem flip (h : u ∈ Icc a b) : 1 - u ∈ Icc (1-b) (1-a) :=
  sub (left_mem_Icc.mpr le_rfl) h

theorem q_mark (h : Box x) : x.q ∈ Icc (0.12 : ℝ) 0.15 := widen h.q

theorem r_mark (h : Box x) : x.r ∈ Icc (0.12 : ℝ) 0.15 := widen h.r

theorem rare (h : Box x) (t : u ∈ Icc (0.12 : ℝ) 0.15) :
    x.p * u ∈ Icc (0.018 : ℝ) 0.024 := widen (mul h.p t)

theorem common (h : Box x) (t : u ∈ Icc (0.12 : ℝ) 0.15) :
    (1-x.p)*u ∈ Icc (0.10 : ℝ) 0.13 := widen (mul (flip h.p) t)

theorem first (h : Box x) : x.q/2 ∈ Icc (0.06 : ℝ) 0.07 :=
  ⟨by linarith only [h.q.1],by linarith only [h.q.2]⟩

theorem mass (h : Box x) : x.mass ∈ Icc (0.06 : ℝ) 0.07 := by
  have k := mul (flip (h.common h.q_mark)) h.r
  rw [Point.mass]
  exact ⟨by linarith only [k.1],by linarith only [k.2]⟩

theorem quiet (h : Box x) : x.quiet ∈ Icc (0.85 : ℝ) 0.9 :=
  widen (sub (flip h.first) h.mass)

end Box

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
