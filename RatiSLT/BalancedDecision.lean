/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointDecision

/-! # Minimax relative loss by a lottery between two pure rules

Both pure rules are Bayes at the same intermediate prior.
Mix them to equalize the relative losses at the endpoints.
This attains the smallest possible worst ratio, even against
a larger class of randomized rules.
-/

noncomputable section
namespace Rati.SLT.DecisionInterval
open Rati.Learning MeasureTheory Set Filter LawFamily
open scoped Topology
variable {I D : Type*} {p q x t : unitInterval} {a b c r : ℝ}

variable (A : Problem I D)

theorem Problem.draw_ratio (t : unitInterval) (i j : I) (x : unitInterval) :
    A.ratio (A.draw t i j) x = blend t (A.ratio (A.pure i) x) (A.ratio (A.pure j) x) := by
  rw [ratio, A.lottery]
  unfold ratio blend
  ring

theorem Problem.balance (i j : I) (hp : A.ratio (A.pure i) p ≤ A.ratio (A.pure i) q)
    (hq : A.ratio (A.pure j) q ≤ A.ratio (A.pure j) p) :
    ∃ t, A.ratio (A.draw t i j) p = A.ratio (A.draw t i j) q := by
  have hc (x : unitInterval) : Continuous (fun t => A.ratio (A.draw t i j) x) := by
    simp only [A.draw_ratio, blend]
    fun_prop
  obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ (0 : unitInterval))
    (mem_univ 1) (hc p).continuousOn (hc q).continuousOn
    (by simpa only [A.draw_ratio, blend, show (0 : unitInterval).val = 0 from rfl,
      sub_zero, one_mul, zero_mul, add_zero] using hp)
    (by simpa only [A.draw_ratio, blend, show (1 : unitInterval).val = 1 from rfl,
      sub_self, one_mul, zero_mul, zero_add] using hq)
  exact ⟨t, ht⟩

theorem Problem.minimax [Finite I] (hpq : p ≤ q) (hp : 0 < A.best p) (hq : 0 < A.best q) :
    ∃ x ∈ Icc p q, ∃ (i j : I) (t : unitInterval),
      A.risk (A.pure i) x = A.best x ∧ A.risk (A.pure j) x = A.best x ∧
      A.risk (A.draw t i j) x = A.best x ∧
      A.ratio (A.draw t i j) p = A.value p q ∧ A.ratio (A.draw t i j) q = A.value p q ∧
      IsGreatest (A.ratio (A.draw t i j) '' Icc p q) (A.value p q) ∧
      IsLeast (range fun d => A.worst d p q) (A.value p q) := by
  obtain ⟨x, hx, i, j, hi, hj, ha, hb⟩ := A.crossing hpq hp hq
  obtain ⟨t, ht⟩ := A.balance i j ha hb
  have he : A.risk (A.draw t i j) x = A.best x := by rw [A.lottery, hi, hj, blend_const]
  have hl := A.certify hp hq hx he ht
  have hv : A.value p q = A.ratio (A.draw t i j) p := hl.csInf_eq
  refine ⟨x, hx, i, j, t, hi, hj, he, hv.symm, ht.symm.trans hv.symm, ?_, hv.symm ▸ hl⟩
  have hh := A.greatest_ratio hpq hp hq (A.draw t i j)
  rwa [worst, ← ht, max_self, ← hv] at hh

theorem Problem.least [Finite I] (hpq : p ≤ q) (hp : 0 < A.best p) (hq : 0 < A.best q) :
    IsLeast (range fun d => A.worst d p q) (A.value p q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := A.minimax hpq hp hq
  exact h

end Rati.SLT.DecisionInterval
