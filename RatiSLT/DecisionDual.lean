/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BalancedDecision

/-! # Computing the minimax ratio from the Bayes risk curve

The value is the largest ratio between the Bayes risk and
the chord through the two endpoint optima. This requires
only a one-dimensional maximization.
-/

noncomputable section
namespace Rati.SLT.DecisionInterval
open Rati.Learning MeasureTheory Set Filter LawFamily
open scoped Topology
variable {I D : Type*} {p q x t : unitInterval} {a b c r : ℝ}

def interpolatePrior (p q t : unitInterval) : unitInterval :=
  ⟨blend t p.val q.val, (blend_const t 0).symm.trans_le
    (blend_mono t p.property.1 q.property.1),
    (blend_mono t p.property.2 q.property.2).trans_eq (blend_const t 1)⟩

theorem interpolate_mem (hpq : p ≤ q) (t : unitInterval) : interpolatePrior p q t ∈ Icc p q :=
  ⟨(blend_const t p.val).symm.trans_le (blend_mono t le_rfl hpq),
    (blend_mono t hpq le_rfl).trans_eq (blend_const t q.val)⟩

variable (A : Problem I D)

def Problem.chordRatio (p q t : unitInterval) :=
  A.best (interpolatePrior p q t) / blend t (A.best p) (A.best q)

theorem Problem.chord_le (hp : 0 < A.best p) (hq : 0 < A.best q) (d : D) (t : unitInterval) :
    A.chordRatio p q t ≤ A.worst d p q :=
  (div_le_iff₀ ((blend_const t 0).symm.trans_lt (blend_strict t hp hq))).mpr
    (A.dual_bound hp hq rfl d)

theorem Problem.dual [Finite I] (hpq : p ≤ q) (hp : 0 < A.best p) (hq : 0 < A.best q) :
    IsGreatest (range (A.chordRatio p q)) (A.value p q) := by
  obtain ⟨x, hx, i, j, s, _, _, ho, ha, hb, _, hl⟩ := A.minimax hpq hp hq
  constructor
  · obtain ⟨t, ht⟩ := blend_segment hx
    refine ⟨t, ?_⟩
    have he : interpolatePrior p q t = x := Subtype.ext ht
    have hh : 0 < blend t (A.best p) (A.best q) :=
      (blend_const t 0).symm.trans_lt (blend_strict t hp hq)
    rw [chordRatio, he, ← ho, A.interpolate ht, div_eq_iff hh.ne', ← blend_mul]
    exact congrArg₂ (blend t) ((div_eq_iff hp.ne').mp ha) ((div_eq_iff hq.ne').mp hb)
  rintro _ ⟨t, rfl⟩
  obtain ⟨d, hd⟩ := hl.1
  exact (A.chord_le hp hq d t).trans_eq hd

theorem Problem.covers_iff [Finite I] (hpq : p ≤ q) (hp : 0 < A.best p)
    (hq : 0 < A.best q) (r : ℝ) :
    (∃ d, ∀ x ∈ Icc p q, A.ratio d x ≤ r) ↔ ∀ t, A.chordRatio p q t ≤ r := by
  constructor
  · rintro ⟨d, h⟩ t
    exact (A.chord_le hp hq d t).trans
      (max_le (h p (left_mem_Icc.mpr hpq)) (h q (right_mem_Icc.mpr hpq)))
  intro h
  obtain ⟨d, hd⟩ := (A.least hpq hp hq).1
  obtain ⟨t, ht⟩ := (A.dual hpq hp hq).1
  refine ⟨d, fun x hx => (A.le_worst hp hq d hx).trans ?_⟩
  exact hd.trans_le (ht.symm.trans_le (h t))

end Rati.SLT.DecisionInterval
