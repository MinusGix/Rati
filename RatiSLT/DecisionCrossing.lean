/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionSegment

/-! # A prior where the competing rules tie

At the left endpoint some optimal pure rule has a smaller
relative loss there than at the right endpoint, allowing
equality. The reverse holds at the other endpoint.
Closedness and connectedness give a prior with both types
of optimizers. Only the set of pure rules must be finite.
-/

noncomputable section
namespace Rati.SLT.DecisionInterval
open Rati.Learning MeasureTheory Set Filter LawFamily
open scoped Topology
variable {I D : Type*} {p q x t : unitInterval} {a b c r : ℝ}

variable (A : Problem I D)

def Problem.region (s : Set I) : Set unitInterval :=
  {x | ∃ i ∈ s, A.risk (A.pure i) x = A.best x}

theorem Problem.continuous (d : D) : Continuous (A.risk d) := by
  rw [funext (A.affine d)]
  unfold blend
  fun_prop

theorem Problem.region_closed [Finite I] (s : Set I) : IsClosed (A.region s) := by
  have he : A.region s = ⋃ i ∈ s, ⋂ j, {x | A.risk (A.pure i) x ≤ A.risk (A.pure j) x} := by
    ext x
    simp only [region, mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, fun j => h.trans_le (A.lower _ _)⟩
    rintro ⟨i, hi, h⟩
    obtain ⟨j, hj⟩ := A.attained x
    exact ⟨i, hi, le_antisymm ((h j).trans_eq hj) (A.lower _ _)⟩
  rw [he]
  exact s.toFinite.isClosed_biUnion fun i _ => isClosed_iInter fun j =>
    isClosed_le (A.continuous _) (A.continuous _)

def Problem.ratio (d : D) (x : unitInterval) := A.risk d x / A.best x

theorem Problem.one_le (hx : 0 < A.best x) (d : D) : 1 ≤ A.ratio d x :=
  (one_le_div hx).mpr (A.lower d x)

theorem Problem.crossing [Finite I] (hpq : p ≤ q) (hp : 0 < A.best p) (hq : 0 < A.best q) :
    ∃ x ∈ Icc p q, ∃ i j,
      A.risk (A.pure i) x = A.best x ∧ A.risk (A.pure j) x = A.best x ∧
      A.ratio (A.pure i) p ≤ A.ratio (A.pure i) q ∧
      A.ratio (A.pure j) q ≤ A.ratio (A.pure j) p := by
  let s := {i | A.ratio (A.pure i) p ≤ A.ratio (A.pure i) q}
  let t := {i | A.ratio (A.pure i) q ≤ A.ratio (A.pure i) p}
  have hc : Icc p q ⊆ A.region s ∪ A.region t := by
    intro x _
    obtain ⟨i, hi⟩ := A.attained x
    rcases le_total (A.ratio (A.pure i) p) (A.ratio (A.pure i) q) with h|h
    · exact Or.inl ⟨i, h, hi⟩
    exact Or.inr ⟨i, h, hi⟩
  have hl : (Icc p q ∩ A.region s).Nonempty := by
    obtain ⟨i, hi⟩ := A.attained p
    refine ⟨p, left_mem_Icc.mpr hpq, i, ?_, hi⟩
    exact (show A.ratio (A.pure i) p = 1 by rw [ratio, hi, div_self hp.ne']).trans_le
      (A.one_le hq _)
  have hr : (Icc p q ∩ A.region t).Nonempty := by
    obtain ⟨i, hi⟩ := A.attained q
    refine ⟨q, right_mem_Icc.mpr hpq, i, ?_, hi⟩
    exact (show A.ratio (A.pure i) q = 1 by rw [ratio, hi, div_self hq.ne']).trans_le
      (A.one_le hp _)
  obtain ⟨x, hx, ⟨i, hi, ha⟩, j, hj, hb⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc
    _ _ (A.region_closed _) (A.region_closed _) hc hl hr
  exact ⟨x, hx, i, j, ha, hb, hi, hj⟩

end Rati.SLT.DecisionInterval
