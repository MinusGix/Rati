/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagLines
import Rati.Condensation.ParityLocalRule

/-!
# Recovering the priority partition

The column partitions recover the first flag everywhere. The row
partitions then recover the reply when the first reader passes.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

open Priority

variable {n : Noise} {I J S D : Type} [Fintype I] [Fintype J]
    {x : Axis I} {y : Axis J} {s : I × J → S}

/-- Up to renaming labels, the shared partition comes from two flags
on the same bit value, at the two pinned rates. -/
def InOrder (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S) : Prop :=
  ∃ u v, Local.Aligned (firstMark n (pinScore n)) (secondMark n (pinScore n))
      (Local.rate x u false) (Local.rate x u true) (Local.rate y v false) (Local.rate y v true) ∧
    ∀ a b, s a = s b ↔ Local.flags u v a = Local.flags u v b

/-- Either reader can have priority. -/
def PinnedTable (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S) : Prop :=
  InOrder n x y s ∨ InOrder n y x (s ∘ Prod.swap)

theorem cost_congr {t : I × J → D} (same : ∀ a b, s a = s b ↔ t a = t b) :
    Axis.cost n x y s = Axis.cost n x y t := by
  let μ := Axis.table n x y
  have c {B : Type} (f : I × J → B) : μ.given s f = μ.given t f :=
    congrArg (· - μ.H f) (μ.H_congr (by simp [same]))
  change max (max (μ.given s Prod.fst) (μ.given s Prod.snd))
    (_ + μ.given s Prod.fst + μ.given s Prod.snd - μ.H s) = _
  rw [c,c,μ.H_congr same]
  rfl

theorem InOrder.optimal (ord : InOrder n x y s) (h : High n) :
    Axis.cost n x y s ≤ pinScore n := by
  obtain ⟨u,v,rates,same⟩ := ord
  rw [cost_congr same,Local.axis_eq]
  exact (Local.optimal_iff h.pin (Local.rate_mem _ _ _) (Local.rate_mem _ _ _)
    (Local.rate_mem _ _ _) (Local.rate_mem _ _ _)).mpr (Or.inl rates)

theorem PinnedTable.optimal (form : PinnedTable n x y s) (h : High n) :
    Axis.cost n x y s ≤ pinScore n := by
  rcases form with l|r
  · exact l.optimal h
  · exact (Axis.cost_swap n y x s).symm.trans_le (r.optimal h)

omit [Fintype I] [Fintype J] in
/-- The row and column partitions determine the global partition. -/
private theorem assemble (u : I → Bool) (v : J → Bool)
    (rows : ∀ i j l, s (i, j) = s (i, l) ↔ (u i || v j) = (u i || v l))
    (cols : ∀ j i k, s (i, j) = s (k, j) ↔ u i = u k) :
    ∀ a b, s a = s b ↔ Local.flags u v a = Local.flags u v b := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  by_cases eq : u i = u k
  · rw [(cols j i k).mpr eq,rows]
    simp [Local.flags,Local.reply,eq]
    cases u k <;> simp
  have diff : s (i, j) ≠ s (k, l) := by
    intro bad
    apply eq
    by_cases a : u i = true
    · exact (cols l i k).mp (((rows i j l).mpr (by simp [a])).symm.trans bad)
    · have b : u k = true := by cases b : u k <;> simp_all
      exact (cols j i k).mp (bad.trans ((rows k l j).mpr (by simp [b])))
  simp [Local.flags,eq,diff]

namespace Labeling
variable (T : Labeling n I J S) [Finite S]

theorem in_order (h : High n) (hx : Close n T.E.size) (hy : Close n T.E.swap.size)
    (sat : T.Saturated) (cheap : Axis.cost n T.x T.y T.s ≤ pinScore n) : InOrder n T.x T.y T.s := by
  have cols := T.swap.second_rows h hx (T.E.error_swap.trans sat.exact_union)
    (sat.paid.trans (mul_comm _ _)) (T.swap_given.trans sat.second)
  have same := assemble (s := T.s) T.E.marked T.E.swap.marked (T.first_rows h hy sat) cols
  refine ⟨T.E.marked,T.E.swap.marked,?_,same⟩
  rw [cost_congr same,Local.axis_eq] at cheap
  rcases (Local.optimal_iff h.pin (Local.rate_mem _ _ _) (Local.rate_mem _ _ _)
    (Local.rate_mem _ _ _) (Local.rate_mem _ _ _)).mp cheap with rates|flip
  · exact rates
  · have a : Local.rate T.y T.E.swap.marked false + Local.rate T.y T.E.swap.marked true < 1 :=
      T.E.swap.rates.trans_lt (hy.mark h).2
    have b := (h.pin.biases).2.2
    rcases flip with ⟨_,_,z,r⟩|⟨_,_,z,r⟩ <;> linarith only [a,b,z,r]

end Labeling

end Rati.Condensation.NoisyParity.Masks.Weak
