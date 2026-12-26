/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryMesh

/-!
# Uniform certificates for the stationary rates

Bisect noise and width alternately. A successful interval test ends
that branch immediately. Nine levels suffice on the full rectangle.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Tangent.Mesh
open Rati.Condensation.Bracket Weak.FlagBound.Interval

def lower (a : Bounds) : Bounds := ⟨a.lo,(a.lo + a.hi)/2⟩
def upper (a : Bounds) : Bounds := ⟨(a.lo + a.hi)/2,a.hi⟩

def covers (p X : Bounds) (noise : Bool) : ℕ → Bool
  | 0 => check p X
  | k + 1 => check p X ||
    if noise then covers (lower p) X false k && covers (upper p) X false k
    else covers p (lower X) true k && covers p (upper X) true k

private theorem split {a : Bounds} {y : ℝ} (h : Bound a y) :
    Bound (lower a) y ∨ Bound (upper a) y := by
  rcases le_total y (((a.lo+a.hi)/2:ℚ):ℝ) with l|r
  · exact Or.inl ⟨h.1,l⟩
  exact Or.inr ⟨r,h.2⟩

private theorem all {n : Noise} {x : ℝ} (w : Window n x) {p X : Bounds} {noise : Bool}
    {k : ℕ} (h : Bound p n.p) (t : Bound X x) (c : covers p X noise k = true) :
    Terms n x := by
  induction k generalizing p X noise with
  | zero => exact sound w h t c
  | succ k ih =>
    rw [covers,Bool.or_eq_true] at c
    rcases c with a|a
    · exact sound w h t a
    split at a <;> rw [Bool.and_eq_true] at a
    · rcases split h with b|b
      · exact ih b t a.1
      exact ih b t a.2
    rcases split t with b|b
    · exact ih h b a.1
    exact ih h b a.2

private theorem certificate : covers ⟨0.16,0.3⟩ ⟨0.011,0.08⟩ true 9 = true := by
  decide +kernel

theorem rates {n : Noise} {x : ℝ} (w : Window n x) : Terms n x := by
  refine all w ?_ ?_ certificate
  · have h := w.noise
    norm_num [Bound,Holds,mem_Icc] at h ⊢
    exact h
  have h := w.size
  norm_num [Bound,Holds,mem_Icc] at h ⊢
  exact h

end Tangent.Mesh

end Rati.Condensation.NoisyParity.Masks.Binary
