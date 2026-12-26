/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelPlain
import Rati.Condensation.ParityParallelCode
import Rati.Condensation.ParityWordRare
import Rati.Condensation.ParityEventSize

/-!
# Any strict saving needs a sufficiently small private atom
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader Words.Silence

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V} {u : ℝ}

/-- A nonconstant local message that costs less than a full bit
costs at least as much as marking a smallest mask atom. -/
theorem atom_price {A : Type} {f : Bool × U → A} (hu : 0 ≤ u) (least : ∀ i, u ≤ μ.p i)
    (active : ¬ ∀ i j, f i = f j)
    (cheap : charge n (Axis.ofMask μ) (Axis.ofMask ν) f < binEntropy n.p) :
    side n.p u ≤ charge n (Axis.ofMask μ) (Axis.ofMask ν) f := by
  let x := Axis.ofMask μ
  let y := Axis.ofMask ν
  obtain ⟨a,h⟩ := popular n x y cheap.le
  have k := small_label n x y a h cheap
  let q := width x (miss f a)
  have price : side n.p q ≤ charge n x y f := miss_charge n x y f a k.le
  have ne : ∃ i, f i ≠ a := by
    by_contra! e
    exact active fun i j => (e i).trans (e j).symm
  have low : u ≤ q := by
    obtain ⟨⟨b,i⟩,hi⟩ := ne
    have p : 0 < onBit μ (miss f a) b :=
      (μ.mass_pos_iff _ _).mpr ⟨i,by simp [miss,hit,hi]⟩
    have ev : Weak.HasEvent μ (onBit μ (miss f a) b) := ⟨_,rfl⟩
    obtain ⟨j,hj⟩ := HasEvent.atom ev p
    have le := (least j).trans hj
    rw [← rate_ofMask] at le
    cases b
    · exact le.trans (le_add_of_nonneg_right (rate_mem x (miss f a) true).1)
    exact le.trans (le_add_of_nonneg_left (rate_mem x (miss f a) false).1)
  refine le_trans ?_ price
  rcases low.eq_or_lt with eq|lt
  · rw [eq]
  rw [← left_zero,← left_zero]
  exact (left_rise n zero_le_one hu k.le lt
    (.inr (by rw [left_zero,left_zero,side_one]; exact price.trans_lt cheap))).le

/-- A strict saving over both unmasked choices requires at least
one atom whose one-sided mark meets the same strict budget. -/
theorem rare_necessary (h : Beats n μ ν (plain n)) :
    side n.p (leastAtom μ ν) < plain n := by
  obtain ⟨c,hc⟩ := beats_iff.mp h
  rw [price,maxExcess,table,max_lt_iff,max_lt_iff,first_cost,second_cost] at hc
  have p := (least_range μ ν).1.le
  by_cases a : ∀ i j, c.1 i = c.1 j
  swap
  · exact (atom_price p (least_left μ ν) a
      (hc.1.2.trans_le (min_le_left _ _))).trans_lt hc.1.2
  by_cases b : ∀ i j, c.2 i = c.2 j
  swap
  · exact (atom_price p (least_right μ ν) b
      (hc.1.1.trans_le (min_le_left _ _))).trans_lt hc.1.1
  have k := hc.2.trans_le (min_le_right _ _)
  rw [(silent_tests (Axis.ofMask μ) (Axis.ofMask ν) a b).costs n _ _] at k
  simp [markCosts,joint,side,Priority.left,entropy,second] at k

/-- Winning in this section always means beating the best separate
code with no masks, allowing either full disclosure or silence. -/
def Wins (n : Noise) (μ : Law U) (ν : Law V) := Beats n μ ν (plain n)

end Rati.Condensation.NoisyParity.Masks.Parallel
