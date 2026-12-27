/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Deficiency
import Rati.Learning.Tagged

/-!
# Decomposing a decision by its observed label
-/

noncomputable section
namespace Rati.Learning.Channel

open Rati.Math

variable {X Y I J A : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype A] [Nonempty A]

/-- Optimize independently at each possible observation. No
division by the probability of an observation is required. -/
theorem optimum_sum (K : Channel X I ℝ) (u : X → A → ℝ) :
    K.optimum u = ∑ i, finMax fun a => ∑ x, K x i * u x a := by
  classical
  let f (i : I) (a : A) := ∑ x, K x i * u x a
  have e (d : I → A) : K.payoff u d = ∑ i, f i (d i) := Finset.sum_comm
  apply le_antisymm
  · refine finMax_le_iff.mpr fun d => ?_
    rw [e]
    exact Finset.sum_le_sum fun i _ => le_finMax (f i) (d i)
  choose d h using fun i => finMax_exists (f i)
  refine le_trans ?_ (le_finMax (K.payoff u) d)
  rw [e]
  exact Finset.sum_le_sum fun i _ => (h i).le

/-- Place a payoff entirely on a single value of the first parameter. -/
def row [DecidableEq X] (x : X) (u : Y → A → ℝ) (w : X × Y) (a : A) : ℝ :=
  if w.1 = x then u w.2 a else 0

theorem spread_row [DecidableEq X] (x : X) (u : Y → A → ℝ) :
    spread (row x u) = spread u := by
  rw [spread,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · unfold row
    simp [spread]
  intro z _ h
  unfold row
  simp [h,finMax_const,finMin_const]

theorem optimum_tagged [DecidableEq X] (K : Channel X I ℝ) (B : I → Channel Y J ℝ)
    (x : X) (u : Y → A → ℝ) :
    (K.tagged B).optimum (row x u) = ∑ i, K x i * (B i).optimum u := by
  rw [optimum_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [optimum_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← finMax_mul_nonneg ((K x).nonneg i)]
  apply congrArg finMax
  funext a
  simp [Fintype.sum_prod_type,row,mul_ite,Finset.sum_ite_irrel,Finset.mul_sum,mul_assoc]

end Rati.Learning.Channel
