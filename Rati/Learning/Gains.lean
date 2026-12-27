/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Payoff

/-!
# Decision gains with a specified prior
-/

noncomputable section
namespace Rati.Learning.Channel

open Rati.Math Set

variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
  [Nonempty A] (K : Channel X Y ℝ) (L : Channel X Z ℝ)

/-- The gains of L over K when each state's payoffs are bounded by w.
These weights need not sum to one, so they can describe one row
of an experiment. The action set can be any nonempty finite set. -/
def gains (w : X → ℝ) : Set ℝ :=
  {r | ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (v : X → D → ℝ),
    (∀ x a, v x a ∈ Icc 0 (w x)) ∧ r = L.optimum v - K.optimum v}

theorem mem_gains {w : X → ℝ} {v : X → A → ℝ} (h : ∀ x a, v x a ∈ Icc 0 (w x)) :
    L.optimum v - K.optimum v ∈ K.gains L w := ⟨A,_,_,v,h,rfl⟩

theorem gains_zero {w : X → ℝ} (h : ∀ x, 0 ≤ w x) : 0 ∈ K.gains L w := by
  classical
  refine ⟨Unit,inferInstance,inferInstance,fun _ _ => 0,fun x _ => ⟨le_rfl,h x⟩,?_⟩
  unfold optimum payoff
  simp [score,ProbDist.expect,finMax_const]

/-- For a probability vector, these are exactly the differences
in optimal Bayes value for rewards in the unit interval. -/
theorem gains_iff (π : ProbDist X ℝ) {r : ℝ} :
    r ∈ K.gains L π.prob ↔
      ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (u : X → D → ℝ),
        UnitPayoff u ∧ r = L.bayesValue π u - K.bayesValue π u := by
  constructor
  · rintro ⟨D,fd,hd,v,h,rfl⟩
    let u (x : X) (a : D) := v x a / π x
    refine ⟨D,fd,hd,u,fun x a => ⟨div_nonneg (h x a).1 (π.nonneg x),
      div_le_one_of_le₀ (h x a).2 (π.nonneg x)⟩,?_⟩
    have t : weighted π u = v := by
      funext x a
      change π x * (v x a / π x) = v x a
      rcases (π.nonneg x).eq_or_lt with b|b
      · rw [← b,zero_mul]
        exact (h x a).1.antisymm ((h x a).2.trans_eq b.symm)
      exact mul_div_cancel₀ _ b.ne'
    rw [bayesValue,bayesValue,t]
  rintro ⟨D,_,_,u,h,rfl⟩
  exact mem_gains K L (v := weighted π u) fun x a =>
    ⟨mul_nonneg (π.nonneg x) (h x a).1,mul_le_of_le_one_right (π.nonneg x) (h x a).2⟩

theorem payoff_le_optimum (u : X → A → ℝ) (d : Y → A) : K.payoff u d ≤ K.optimum u := by
  classical
  exact le_finMax _ d

theorem BlackwellDominates.optimum_le {K : Channel X Y ℝ} {L : Channel X Z ℝ}
    (h : K.BlackwellDominates L) (u : X → A → ℝ) : L.optimum u ≤ K.optimum u := by
  simpa using (simulates_zero.mpr h).optimum_le u

theorem gains_congr {W V : Type} [Fintype W] [Fintype V] {K : Channel X Y ℝ} {L : Channel X Z ℝ}
    {K' : Channel X W ℝ} {L' : Channel X V ℝ} (w : X → ℝ)
    (h : K.BlackwellDominates K') (a : K'.BlackwellDominates K)
    (b : L.BlackwellDominates L') (e : L'.BlackwellDominates L) :
    K.gains L w = K'.gains L' w := by
  unfold gains
  ext r
  simp only [mem_ofPred_eq]
  refine exists_congr fun D => exists_congr fun _ => exists_congr fun _ => exists_congr fun u => ?_
  rw [le_antisymm (a.optimum_le u) (h.optimum_le u),le_antisymm (e.optimum_le u) (b.optimum_le u)]

end Rati.Learning.Channel
