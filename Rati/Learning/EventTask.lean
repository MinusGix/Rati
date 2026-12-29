/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Deficiency
import Rati.Math.FiniteSeparation

/-!
# A random state and event form one decision problem

For an event in the output alphabet, reward the action when
it lies in the event. Hide the event along with the state.
The expected reward for each action in a given state lies in
the unit interval, including our convention on states of mass zero.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

variable {X Y : Type*} [Fintype X] [Fintype Y]

def eventValue (K : Channel X Y ℝ) (j : X × Finset Y) := ∑ y ∈ j.2, K j.1 y

/-- The prior and payoff work simultaneously for every channel. -/
theorem event_task (w : ProbDist (X × Finset Y) ℝ) :
    ∃ (π : ProbDist X ℝ) (u : X → Y → ℝ), UnitPayoff u ∧
      ∀ K : Channel X Y ℝ, K.score (weighted π u) = w.expect K.eventValue := by
  classical
  let π : ProbDist X ℝ := ⟨fun x => ∑ s, w (x,s),
    fun x => Finset.sum_nonneg fun s _ => w.nonneg (x,s),
    (Fintype.sum_prod_type w.prob).symm.trans w.sum_eq_one⟩
  let r (x : X) (y : Y) := ∑ s : Finset Y, if y ∈ s then w (x,s) else 0
  have h (x y) : r x y ∈ Icc 0 (π x) := by
    refine ⟨Finset.sum_nonneg fun s _ => ?_,Finset.sum_le_sum fun s _ => ?_⟩ <;>
      split <;> simp [w.nonneg]
  let u (x : X) (y : Y) := r x y / π x
  have e (x y) : weighted π u x y = r x y := by
    rcases (π.nonneg x).eq_or_lt with z|p
    · rw [weighted,← z,zero_mul]
      exact (h x y).1.antisymm ((h x y).2.trans_eq z.symm)
    exact mul_div_cancel₀ _ p.ne'
  refine ⟨π,u,fun x y => ⟨div_nonneg (h x y).1 (π.nonneg _),
    div_le_one_of_le₀ (h x y).2 (π.nonneg _)⟩,fun K => ?_⟩
  simp only [score,ProbDist.expect,e,eventValue,Fintype.sum_prod_type,r,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,mul_comm (w _)]

omit [Fintype X] in
/-- Worst row error is already attained by an event in a single state. -/
theorem event_gap (K L : Channel X Y ℝ) (x : X) :
    ∃ s, K.eventValue (x,s) - L.eventValue (x,s) = tvDist (K x) (L x) := by
  classical
  rw [tvDist_eq_sum_pos]
  exact ⟨_,(Finset.sum_sub_distrib (f:=fun i => K x i) (g:=fun i => L x i)).symm⟩

end Rati.Learning.Channel
