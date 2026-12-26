/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelRange

/-!
# Strict crossing for every pair of partial messages
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader Words.Silence

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V}

theorem strict_growth {A : Type} {f : Bool × U → A}
    (part : ¬ Bit (Axis.ofMask μ) f)
    (cheap : charge n (Axis.ofMask μ) (Axis.ofMask ν) f ≤ binEntropy n.p) (up : n.p < m.p) :
    let x := Axis.ofMask μ
    let y := Axis.ofMask ν
    charge m x y f - binEntropy m.p < charge n x y f - binEntropy n.p := by
  intro x y
  obtain ⟨le,pay⟩ := charge_change μ ν f up
  refine le.lt_of_not_ge fun rev => ?_
  have knows := pay rev
  have h : Bit x x.bit := fun _ _ => Iff.rfl
  have z := refinement n x y knows
  have same := z.2.mp (z.1.antisymm (cheap.trans_eq (h.price n x y).symm))
  exact part fun i j => ⟨fun e => knows e,fun e => same e⟩

/-- Neither local partition is exactly the partition of a whole bit. -/
def Partial (μ : Law U) (ν : Law V) (c : Code U V) :=
  ¬ (Bit (Axis.ofMask μ) c.1 ∨ Bit (Axis.ofMask ν) c.2)

variable {c : Code U V}

theorem partial_of_lt (lt : price n μ ν c < binEntropy n.p) : Partial μ ν c := by
  rw [price,table,maxExcess,max_lt_iff,max_lt_iff,first_cost,second_cost] at lt
  rintro (a|b)
  · exact lt.1.2.ne (a.price n _ _)
  exact lt.1.1.ne (b.price n _ _)

/-- Once a pair of partial messages ties the bit it beats it strictly
at every higher noise. No limiting argument about the message alphabet
is required. -/
theorem Partial.strict (h : Partial μ ν c) (le : price n μ ν c ≤ binEntropy n.p)
    (up : n.p < m.p) : price m μ ν c < binEntropy m.p := by
  have a := maxExcess_le.mp le
  rw [table] at a
  have k := transcript_mono (Axis.ofMask μ) (Axis.ofMask ν) c.1 c.2 up
  simp only [tableCosts,given_left,given_right,Prod.mk_le_mk] at a
  obtain ⟨b,d,j⟩ := a
  have l := strict_growth (fun e => h (.inl e)) d up
  have r := strict_growth (fun e => h (.inr e)) b up
  dsimp only at l r
  simp only [price,table,maxExcess,max_lt_iff,tableCosts,given_left,given_right]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [b,d,j,l,r,k]

/-- A pair of partial messages within the full-bit budget. This is
a closed test on a fixed finite list of partitions. -/
def Competes (n : Noise) (μ : Law U) (ν : Law V) :=
  ∃ c : Code U V, Partial μ ν c ∧ price n μ ν c ≤ binEntropy n.p

theorem Competes.improves (h : Competes n μ ν) (up : n.p < m.p) :
    Beats m μ ν (binEntropy m.p) := by
  obtain ⟨c,a,b⟩ := h
  exact beats_iff.mpr ⟨c,a.strict b up⟩

theorem Wins.competes (h : Wins n μ ν) : Competes n μ ν := by
  obtain ⟨c,e⟩ := beats_iff.mp h
  have lt := e.trans_le (show plain n ≤ binEntropy n.p from min_le_left _ _)
  exact ⟨c,partial_of_lt lt,lt.le⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
