/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionCrossing

/-! # Certifying a worst relative risk at the endpoints

It suffices to check the two endpoint priors, even for
randomized rules. A rule balancing those two ratios and
optimal anywhere on the segment is minimax.
-/

noncomputable section
namespace Rati.SLT.DecisionInterval
open Rati.Learning MeasureTheory Set Filter LawFamily
open scoped Topology
variable {I D : Type*} {p q x t : unitInterval} {a b c r : ℝ}

variable (A : Problem I D) {d : D}

def Problem.worst (d : D) (p q : unitInterval) := max (A.ratio d p) (A.ratio d q)

theorem Problem.endpoints (d : D) (hx : x ∈ Icc p q) (hr : 0 ≤ r)
    (hp : A.risk d p ≤ r * A.best p) (hq : A.risk d q ≤ r * A.best q) :
    A.risk d x ≤ r * A.best x := by
  obtain ⟨t, ht⟩ := blend_segment hx
  rw [A.interpolate ht d]
  refine (blend_mono t hp hq).trans ?_
  rw [blend_mul]
  exact mul_le_mul_of_nonneg_left (A.concave ht) hr

theorem Problem.le_worst (hp : 0 < A.best p) (hq : 0 < A.best q) (d : D) (hx : x ∈ Icc p q) :
    A.ratio d x ≤ A.worst d p q := by
  have hn : 0 ≤ A.worst d p q := zero_le_one.trans ((A.one_le hp d).trans (le_max_left _ _))
  exact (div_le_iff₀ (A.positive hp hq hx)).mpr (A.endpoints d hx hn
    ((div_le_iff₀ hp).mp (le_max_left _ _)) ((div_le_iff₀ hq).mp (le_max_right _ _)))

theorem Problem.greatest_ratio (hpq : p ≤ q) (hp : 0 < A.best p) (hq : 0 < A.best q)
    (d : D) : IsGreatest (A.ratio d '' Icc p q) (A.worst d p q) := by
  constructor
  · rcases le_total (A.ratio d p) (A.ratio d q) with h|h
    · exact ⟨q, right_mem_Icc.mpr hpq, (max_eq_right h).symm⟩
    exact ⟨p, left_mem_Icc.mpr hpq, (max_eq_left h).symm⟩
  rintro _ ⟨x, hx, rfl⟩
  exact A.le_worst hp hq d hx

def Problem.value (p q : unitInterval) := sInf (range fun d => A.worst d p q)

theorem Problem.dual_bound (hp : 0 < A.best p) (hq : 0 < A.best q)
    (ht : blend t p.val q.val = x.val) (d : D) :
    A.best x ≤ A.worst d p q * blend t (A.best p) (A.best q) := by
  refine (A.lower d x).trans ?_
  rw [A.interpolate ht, ← blend_mul]
  exact blend_mono _ ((div_le_iff₀ hp).mp (le_max_left _ _))
    ((div_le_iff₀ hq).mp (le_max_right _ _))

theorem Problem.certify (hp : 0 < A.best p) (hq : 0 < A.best q)
    (hx : x ∈ Icc p q) (ho : A.risk d x = A.best x)
    (he : A.ratio d p = A.ratio d q) :
    IsLeast (range fun g => A.worst g p q) (A.ratio d p) := by
  refine ⟨⟨d, by simp [worst, he]⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨t, ht⟩ := blend_segment hx
  have hb := A.dual_bound hp hq ht g
  have hs : 0 < blend t (A.best p) (A.best q) :=
    (blend_const t 0).symm.trans_lt (blend_strict t hp hq)
  apply (mul_le_mul_iff_left₀ hs).mp
  refine le_trans (le_of_eq ?_) hb
  rw [← ho, A.interpolate ht, ← blend_mul]
  congr 1
  · exact div_mul_cancel₀ _ hp.ne'
  rw [he]
  exact div_mul_cancel₀ _ hq.ne'

end Rati.SLT.DecisionInterval
