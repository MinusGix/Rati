/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchMove
import Rati.Condensation.PrecisionSeries

/-!
# An invariant for both marks and the working precision

A round uses only two estimated residuals at the current center.
Adding one binary place per round keeps every later estimate within
the permitted fraction of the radius.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

structure Square where
  x : ℚ
  y : ℚ
  e : ℚ
  deriving Repr

def start : Square := ⟨1/12,1/12,1/12⟩

def Square.move (z : Square) (f g : ℚ) : Square :=
  ⟨slide z.x z.e f, slide z.y z.e g, shrink z.e⟩

/-- The current intervals enclose their targets and leave a margin
for up to eight units of error in the two cost differences. -/
structure Covers (n : Noise) (b : ℕ) (z : Square) : Prop where
  x : Span z.x z.e (first n)
  y : Span z.y z.e (other n)
  fine : 8 * unitError b ≤ z.e / 30

theorem start_covers (n : Noise) : Covers n 12 start := by
  exact ⟨Span.start (first_mem n),Span.start (other_mem n),by norm_num [unitError,start]⟩

variable {n : Noise} {b : ℕ} {z : Square} {f g : ℚ}

theorem Covers.move (h : Covers n b z)
    (hf : |(f : ℝ) - earlier n z.x z.y| ≤ 8 * unitError b)
    (hg : |(g : ℝ) - later n z.x z.y| ≤ 8 * unitError b) :
    Covers n (b + 1) (z.move f g) := by
  obtain ⟨r,l,c⟩ := equal n
  have a : earlier n (first n) (other n) = 0 := by rw [earlier,r,c,sub_self]
  have d : later n (first n) (other n) = 0 := by rw [later,l,c,sub_self]
  constructor
  · apply h.x.advance (first_mem n) (F := fun t => earlier n t z.y)
      (fun ht hu => earlier_step n ht hu h.y.mem) _ (hf.trans h.fine)
    have k := earlier_cross n (first_mem n) h.y.mem (other_mem n)
    rw [a,sub_zero] at k
    exact k.trans (mul_le_mul_of_nonneg_left h.y.close (by norm_num))
  · apply h.y.advance (other_mem n) (F := later n z.x)
      (fun ht hu => later_step n h.x.mem ht hu) _ (hg.trans h.fine)
    have k := later_cross n h.x.mem (first_mem n) (other_mem n)
    rw [d,sub_zero] at k
    exact k.trans (mul_le_mul_of_nonneg_left h.x.close (by norm_num))
  change 8 * unitError (b+1) ≤ (shrink z.e : ℝ) / 30
  have half : unitError (b+1) = unitError b / 2 := by
    rw [unitError,unitError,pow_succ,div_mul_eq_div_div]
  rw [shrink,half]
  push_cast
  linarith only [h.fine,unitError_pos b]

end Rati.Condensation.NoisyParity.Masks.Priority.Search
