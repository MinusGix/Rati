/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ActionShift
import RatiSLT.StakeOrder

/-! # Comparing the actual optimal policy with a calibrated one

Use the original rule when the two cutoffs agree. At
different cutoffs the order of the frequencies is forced
by optimality, even in the presence of ties.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

structure ProfileAt (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (G w U m : ℝ) : Prop where
  valid : w ∈ Icc (0 : ℝ) 1
  stake : 0 ≤ U
  center : m = scoreCenter G w U
  optimal : Optimal P f (G ^ 2) U w

def centerRule (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (G w U m : ℝ) :=
  if G * w = m then f else (optimal_exists P (G ^ 2) U (m / G)).choose

theorem ProfileAt.gap (h : ProfileAt P f G w U m) : G * w ≤ m :=
  (scoreCenter_spec h.stake h.center).1

theorem ProfileAt.level (h : ProfileAt P f G w U m) : U ≤ m ^ 2 / 2 :=
  (scoreCenter_spec h.stake h.center).2.1

theorem ProfileAt.center_optimal (h : ProfileAt P f G w U m) (hg : 0 < G) :
    Optimal P (centerRule P f G w U m) (G ^ 2) U (m / G) := by
  unfold centerRule
  split
  next he => rw [← he, mul_div_cancel_left₀ _ hg.ne']; exact h.optimal
  exact (optimal_exists P (G ^ 2) U (m / G)).choose_spec

theorem ProfileAt.center_order (h : ProfileAt P f G w U m) (hc : ∀ y, Continuous fun u => P u y)
    (hg : 0 < G) (hm : m ∈ Icc 0 G) :
    actionShift P f G m ≤ actionShift P (centerRule P f G w U m) G m := by
  rcases h.gap.eq_or_lt with he|he
  · rw [centerRule, ite_eq_left he]
  exact optimal_frequency_order hc hg hm h.valid he h.optimal (h.center_optimal hg)

theorem ProfileAt.comparison (h : ProfileAt P f G w U m)
    (hc : ∀ y, Continuous fun u => P u y) (hg : 0 < G) (hm : m ∈ Icc 0 G) :
    let g := centerRule P f G w U m
    let R := loss P f (G ^ 2) U w
    let S := loss P g (G ^ 2) U (m / G)
    let b := m - G * w
    S + b ^ 2 / 2 + b * actionShift P f G m ≤ R ∧
      R ≤ S + b ^ 2 / 2 + b * actionShift P g G m := by
  intro g R S b
  constructor
  · unfold R
    rw [loss_from_center hc f hg hm h.valid]
    exact add_le_add_left (add_le_add_left (h.center_optimal hg f) _) _
  refine (h.optimal g).trans_eq ?_
  exact loss_from_center hc g hg hm h.valid U

end Rati.SLT.Switch
