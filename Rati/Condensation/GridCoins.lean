/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.GridProjection

/-!
# Evaluating word masses on a moment grid

Expanding one bit at a time keeps the denominator unchanged.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial

variable {Q : ℤ[X]} {p : ℝ} {L g m : ℕ}

theorem Anchor.mass_grid (a : Anchor Q L g) (h : Bias Q p) (x : Input (L + Q.natDegree))
    (y : Input m) (l : m < L + Q.natDegree) :
    Mesh g (∑ i, a.retract x i * mass (point Q i) y) := by
  have w (s : Finset (Fin m)) (k : ℕ) (t : k + s.card ≤ m) :
      Mesh g (∑ i, a.retract x i * (point Q i ^ k * ∏ j ∈ s, coin (point Q i) (y j))) := by
    induction s using Finset.induction_on generalizing k with
    | empty =>
      rw [card_empty] at t
      simp only [prod_empty,mul_one]
      exact a.retract_grid h _ _ (t.trans_lt l)
    | @insert j s b ih =>
      rw [card_insert_of_notMem b] at t
      have d := ih (k+1) (by omega)
      simp only [prod_insert b,coin]
      cases e : y j
      · simp only [Bool.false_eq_true,↓reduceIte,sub_mul,one_mul,mul_sub,
          ← mul_assoc (point Q _ ^ k),← pow_succ,sum_sub_distrib]
        exact (ih k (by omega)).sub d
      · simpa only [coin,↓reduceIte,← mul_assoc (point Q _ ^ k),← pow_succ] using d
  simpa only [pow_zero,one_mul,mass] using w univ 0 (by simp)

theorem Anchor.mass_avg (a : Anchor Q L g) (h : Bias Q p) (i : Node Q) (y : Input m) :
    avg (point Q i) (fun x => ∑ j, a.retract x j * mass (point Q j) y) = mass (point Q i) y := by
  simp only [avg_sum,avg_mul,a.retract_avg h,hit,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,
    ↓reduceIte]

theorem Anchor.mass_total (a : Anchor Q L g) (x : Input (L + Q.natDegree)) (m : ℕ) :
    ∑ y : Input m, ∑ i, a.retract x i * mass (point Q i) y = 1 := by
  rw [sum_comm]
  simp only [← mul_sum,Consensus.mass_total,mul_one,a.retract_total]

end Rati.Condensation.Law.Marginal.Consensus
