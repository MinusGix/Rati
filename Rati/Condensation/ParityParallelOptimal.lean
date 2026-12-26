/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelLaws
import Rati.Condensation.ParityParallelBit

/-!
# Classification of optimal pairs of local messages

With the price of an entire bit available, only one party has to
reveal a bit. Below this price both parties must mark at exactly
the same rate on the same bit.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {I J A B : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J)
  (f : I → A) (g : J → B)

/-- All optimal product partitions. The full bit can appear together
with another affordable message. Both families occur at equality. -/
def Optimal : Prop :=
  (n.p ≤ threshold.p ∧ (Bit x f ∨ Bit y g) ∧
    charge n x y f ≤ binEntropy n.p ∧ charge n y x g ≤ binEntropy n.p) ∨
  (threshold.p ≤ n.p ∧ Tests x y f g (balanced n) (balanced n))

variable [Finite A] [Finite B]

theorem recognize
    (c : tableCosts n x y (send f g) ≤ (value n, value n, value n)) :
    Optimal n x y f g := by
  have l : charge n x y f ≤ value n := (second_cost n x y f g).symm.trans_le c.2.1
  have r : charge n y x g ≤ value n := (first_cost n x y f g).symm.trans_le c.1
  have i := l.trans (bit_cap n)
  have j := r.trans (bit_cap n)
  have showBit (bit : Bit x f ∨ Bit y g) : Optimal n x y f g := by
    refine Or.inl ⟨le_of_not_gt fun e => ?_,bit,i,j⟩
    have lt := (saving_iff n).mpr e
    rcases bit with a|b
    · exact (l.trans_lt lt).ne (a.price n x y)
    exact (r.trans_lt lt).ne (b.price n y x)
  obtain ⟨a,ha⟩ := popular n x y i
  obtain ⟨b,hb⟩ := popular n y x j
  have u : width x (miss f a) ≤ 1 := by rw [miss_mass]; linarith only [ha]
  have v : width y (miss g b) ≤ 1 := by rw [miss_mass]; linarith only [hb]
  rcases u.eq_or_lt with e|s
  · exact showBit (Or.inl (full_width n x y e i))
  rcases v.eq_or_lt with e|t
  · exact showBit (Or.inr (full_width n y x e j))
  obtain ⟨w,k,price⟩ := balanced_widths n s t ((reduce_at n x y f g u v).trans c)
  have hi : threshold.p ≤ n.p := le_of_not_gt fun h =>
    ((comparison n).2.2.mpr h).not_ge (price.symm.trans_le (bit_cap n))
  have m : balanced n ∈ Ico (0 : ℝ) 1 := ⟨(balanced_mem n).1.le,balanced_lt_one n⟩
  exact .inr ⟨hi,tests_of_widths n x y m m w k (by rwa [balanced_costs,← price])⟩

theorem table_iff :
    tableCosts n x y (send f g) ≤ (value n, value n, value n) ↔ Optimal n x y f g := by
  refine ⟨recognize n x y f g,?_⟩
  rintro (⟨low,h,l,r⟩|⟨high,h⟩)
  · rw [before low]
    exact ⟨(first_cost n x y f g).trans_le r,(second_cost n x y f g).trans_le l,
      (bit_joint n x y h).trans_le (entropy_pos n).le⟩
  rw [h.costs n x y,balanced_costs,after high]

end Rati.Condensation.NoisyParity.Masks.Parallel
