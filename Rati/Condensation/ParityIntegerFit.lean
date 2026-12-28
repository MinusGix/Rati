/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityHistogram

/-!
# Search row signs using integer arithmetic on a shared histogram

The numerator in each column is the centered signed count multiplied
by the sample size. One division recovers a row score, including on
tables with empty columns.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

namespace Histogram

variable {X : Type} {N : ℕ}

def sign (f : X → Bool) (x : X) : ℤ := if f x then -1 else 1

def centered (N : ℕ) (m : ℤ) (f : X → Bool) (c : Column X) :=
  moment c (fun x => N * sign f x - m)

def strength (N : ℕ) (t : Multiset (Column X)) (f : X → Bool) : ℤ :=
  let m := full t (sign f)
  (t.map fun c => |centered N m f c|).sum

def estimate [Fintype X] [DecidableEq X] (N : ℕ) (t : Multiset (Column X)) : ℚ :=
  (1 - Finset.univ.sup' Finset.univ_nonempty
    (fun f => (strength N t f : ℚ) / (N : ℚ)^2)) / 2

theorem sign_cast (f : X → Bool) (x : X) : (sign f x : ℚ) = Weights.polarity (f x) := by
  simp [sign,Weights.polarity]

variable [Fintype X] [DecidableEq X] (z : Fin N → X × X) (f : X → Bool)

theorem mean_eq : (ones N).mean (inputs z) f =
    (full (table z) (sign f) : ℚ) / N := by
  rw [full_eq,Int.cast_sum,Finset.sum_div,Weights.mean]
  exact Finset.sum_congr rfl fun i _ => by
    simp [Weights.normalized,ones,inputs,sign_cast,div_eq_mul_inv,mul_comm]

theorem centered_eq [NeZero N] (y : X) :
    (centered N (full (table z) (sign f)) f (column z y) : ℚ) / (N : ℚ)^2 =
    (ones N).column (inputs z) f y := by
  rw [centered,moment_eq,Int.cast_sum,Finset.sum_div,Weights.column,mean_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (z i).2 = y
  · simp [Weights.normalized,ones,inputs,h,sign_cast]
    have hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp
  simp [inputs,h]

theorem strength_eq [NeZero N] :
    (strength N (table z) f : ℚ) / (N : ℚ)^2 = (ones N).strength (inputs z) f := by
  unfold strength
  dsimp only
  generalize hm : full (table z) (sign f) = m
  rw [table,Multiset.map_map]
  change ((∑ y, |centered N m f (column z y)| : ℤ) : ℚ) / _ = _
  rw [Int.cast_sum, Finset.sum_div,Weights.strength]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← centered_eq,hm,abs_div,abs_of_nonneg (sq_nonneg (N : ℚ)),Int.cast_abs]

end Histogram

variable {X : Type} [Fintype X] [DecidableEq X] {N : ℕ}

/-- Precompute the integer table once before searching the row assignments. -/
def countFit (z : Fin N → X × X) : ℚ := Histogram.estimate N (Histogram.table z)

theorem countFit_eq [NeZero N] (z : Fin N → X × X) : countFit z = fitNoise z := by
  simp only [countFit,Histogram.estimate,Histogram.strength_eq,fitNoise,
    Weights.fittedNoise,Weights.peak]

end Rati.Condensation.NoisyParity.Refined.Fit
