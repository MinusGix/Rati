/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySampling

/-!
# Integer counts for the rational report fit

Build one column per second report value, including unobserved names.
The multiset representation lets the search reuse the table without
choosing any order on the report alphabet.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

namespace Histogram

variable {X : Type} [Fintype X] [DecidableEq X] {N : ℕ}

/-- Row names paired with their counts in one column. -/
abbrev Column (X : Type) := Multiset (X × ℤ)

def column (z : Fin N → X × X) (y : X) : Column X :=
  Finset.univ.val.map fun x =>
    (x,∑ i, if z i = (x,y) then (1 : ℤ) else 0)

def table (z : Fin N → X × X) := Finset.univ.val.map (column z)

/-- An unnormalized integer moment in one column. -/
def moment (c : Column X) (g : X → ℤ) :=
  (c.map fun v => v.2 * g v.1).sum

theorem moment_eq (z : Fin N → X × X) (y : X) (g : X → ℤ) :
    moment (column z y) g = ∑ i, if (z i).2 = y then g (z i).1 else 0 := by
  rw [moment,column,Multiset.map_map]
  change (∑ x, (∑ i, if z i = (x,y) then (1 : ℤ) else 0) * g x) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (z i).1]
  · rcases h : z i with ⟨a,b⟩
    simp [ite_mul]
  · intro x _ h
    have he : z i ≠ (x,y) := fun e => h (congrArg Prod.fst e).symm
    simp [he]
  simp

def full (t : Multiset (Column X)) (g : X → ℤ) :=
  (t.map fun c => moment c g).sum

theorem full_eq (z : Fin N → X × X) (g : X → ℤ) :
    full (table z) g = ∑ i, g (z i).1 := by
  rw [full,table,Multiset.map_map]
  change (∑ y, moment (column z y) g) = _
  simp_rw [moment_eq]
  rw [Finset.sum_comm]
  simp

end Histogram

end Rati.Condensation.NoisyParity.Refined.Fit
