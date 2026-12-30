/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Math.RationalMinimax
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Stiemke's alternative with arbitrarily many rational equations

A strictly positive weight vector on a finite set annihilates every given row,
or some signed combination of at most as many rows as coordinates is
nonnegative everywhere and positive somewhere. The row type need not be
finite or countable. A separate example attains the support bound.
-/

@[expose] public section

namespace Rati.Math.Stiemke

open Finset

variable {H I : Type} (S : Finset H) (d : I → H → ℚ)

/-- Positive weights on the specified coordinates. No normalization is needed. -/
def Balances (μ : H → ℚ) : Prop :=
  (∀ w ∈ S, 0 < μ w) ∧ ∀ i, ∑ w ∈ S, μ w * d i w = 0

/-- A signed combination in the nonnegative orthant, other than zero. -/
def Obstruction (s : Finset I) (c : I → ℚ) : Prop :=
  (∀ w ∈ S, 0 ≤ ∑ i ∈ s, c i * d i w) ∧
  ∃ w ∈ S, 0 < ∑ i ∈ s, c i * d i w

/-- Eliminate one coordinate at a time. The selected rows depend only on
the equations, not on the vector being tested. -/
theorem finite_test :
    ∃ s : Finset I, s.card ≤ S.card ∧ ∀ μ : H → ℚ,
      (∀ i ∈ s, ∑ w ∈ S, μ w * d i w = 0) → ∀ i, ∑ w ∈ S, μ w * d i w = 0 := by
  classical
  induction S using Finset.induction_on generalizing d with
  | empty => exact ⟨∅, le_rfl, by simp⟩
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha]
    by_cases pivot : ∃ j, d j a ≠ 0
    · obtain ⟨j,hj⟩ := pivot
      let k := fun i => d i a / d j a
      let e := fun i w => d i w - k i * d j w
      obtain ⟨s, hs, test⟩ := ih e
      refine ⟨insert j s, (card_insert_le _ _).trans (Nat.succ_le_succ hs), fun μ hμ => ?_⟩
      have zero := hμ j (mem_insert_self j s)
      have eq (i) : ∑ w ∈ S, μ w * e i w = ∑ w ∈ insert a S, μ w * d i w := by
        calc
          _ = ∑ w ∈ insert a S, μ w * e i w := by
            simp [sum_insert ha, e, k, div_mul_cancel₀ _ hj]
          _ = (∑ w ∈ insert a S, μ w * d i w) - k i * ∑ w ∈ insert a S, μ w * d j w := by
            rw [mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl fun w _ => by dsimp [e]; ring
          _ = _ := by rw [zero, mul_zero, sub_zero]
      exact fun i => (eq i).symm.trans
        (test μ (fun l hl => (eq l).trans (hμ l (mem_insert_of_mem hl))) i)
    · push Not at pivot
      obtain ⟨s, hs, test⟩ := ih d
      refine ⟨s, hs.trans (Nat.le_succ _), fun μ hμ => ?_⟩
      simpa only [sum_insert ha, pivot, mul_zero, zero_add] using
        test μ (by simpa only [sum_insert ha, pivot, mul_zero, zero_add] using hμ)

/-- The signed and positive alternatives cannot both hold. -/
theorem incompatible_on {μ : H → ℚ} (positive : ∀ w ∈ S, 0 < μ w)
    {s : Finset I} (h : ∀ i ∈ s, ∑ w ∈ S, μ w * d i w = 0) {c : I → ℚ}
    (bad : Obstruction S d s c) : False := by
  obtain ⟨v,hv,hpos⟩ := bad.2
  have pos : 0 < ∑ w ∈ S, μ w * ∑ i ∈ s, c i * d i w :=
    sum_pos' (fun w hw => mul_nonneg (positive w hw).le (bad.1 w hw))
      ⟨v,hv,mul_pos (positive v hv) hpos⟩
  have zero : (∑ w ∈ S, μ w * ∑ i ∈ s, c i * d i w) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun i hi => by
      simp_rw [mul_left_comm (μ _) (c i), ← mul_sum, h i hi, mul_zero]
  exact pos.ne' zero

/-- Stiemke's alternative over the rationals. In particular, failure of
strict positivity can be witnessed without enumerating the whole row type. -/
theorem not_exists_iff :
    (¬ ∃ μ, Balances S d μ) ↔ ∃ s : Finset I, s.card ≤ S.card ∧ ∃ c, Obstruction S d s c := by
  classical
  refine ⟨fun no => ?_, ?_⟩
  swap
  · rintro ⟨s,_,c,bad⟩ ⟨μ,ok⟩
    exact incompatible_on S d ok.1 (fun i _ => ok.2 i) bad
  obtain ⟨s,hs,test⟩ := finite_test S d
  -- Nonnegative unknowns x parametrize the weights μ = 1 + x.
  -- Each equality is enforced in both directions.
  let M : S → (↥s × Bool) → ℚ := fun w p => if p.2 then d p.1 w else -d p.1 w
  let r := fun p => -(∑ w, M w p)
  have infeasible : ¬ ∃ x : S → ℚ, (∀ w, 0 ≤ x w) ∧ ∀ p, r p ≤ ∑ w, x w * M w p := by
    rintro ⟨x,hx,fit⟩
    let μ := fun w : H => if hw : w ∈ S then 1 + x ⟨w,hw⟩ else 0
    have μw (w : S) : μ w = 1 + x w := dite_eq_left w.property
    have sums (p) : 0 ≤ ∑ w : S, μ w * M w p := by
      simp only [μw, add_mul, one_mul, sum_add_distrib]
      exact neg_le_iff_add_nonneg'.mp (fit p)
    apply no
    refine ⟨μ, fun w hw => ?_, test μ (fun i hi => ?_)⟩
    · simp only [μ, dite_eq_left hw]
      exact add_pos_of_pos_of_nonneg zero_lt_one (hx _)
    · rw [sum_subtype S (F := inferInstanceAs (Fintype ↥S)) (fun _ => Iff.rfl)]
      have a := sums (⟨i,hi⟩,true)
      have b := sums (⟨i,hi⟩,false)
      simp only [M, Bool.false_eq_true, ↓reduceIte, mul_neg, sum_neg_distrib, neg_nonneg] at a b
      exact le_antisymm b a
  rw [rational_farkas] at infeasible
  push Not at infeasible
  obtain ⟨y, _, col, pos⟩ := infeasible
  let c := fun i : I => if hi : i ∈ s then y (⟨i,hi⟩,false) - y (⟨i,hi⟩,true) else 0
  have eq (w : S) : ∑ i ∈ s, c i * d i w = -(∑ p, y p * M w p) := by
    rw [sum_subtype s (F := inferInstanceAs (Fintype ↥s)) (fun _ => Iff.rfl),
      Fintype.sum_prod_type, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [c, dite_eq_left i.property, Fintype.sum_bool, M,
      Bool.false_eq_true, ↓reduceIte]
    ring
  refine ⟨s,hs,c,fun w hw => (eq ⟨w,hw⟩).trans_ge (neg_nonneg.mpr (col _)), ?_⟩
  simp only [r, mul_neg, mul_sum, sum_neg_distrib] at pos
  rw [sum_comm, ← sum_neg_distrib] at pos
  by_contra! noPos
  apply pos.not_ge
  exact sum_nonpos fun w _ => (eq w).symm.trans_le (noPos w w.property)

/-- Separate positive witnesses for every subsystem of size at most `#S`
suffice for a single witness for all equations at once. -/
theorem checks_iff :
    (∃ μ, Balances S d μ) ↔
      ∀ s : Finset I, s.card ≤ S.card →
        ∃ μ : H → ℚ, (∀ w ∈ S, 0 < μ w) ∧ ∀ i ∈ s, ∑ w ∈ S, μ w * d i w = 0 := by
  constructor
  · rintro ⟨μ,ok⟩ s _
    exact ⟨μ,ok.1,fun i _ => ok.2 i⟩
  intro checks
  obtain ⟨s, hs, test⟩ := finite_test S d
  obtain ⟨μ,pos,h⟩ := checks s hs
  exact ⟨μ,pos,test μ h⟩

/-- The number of tests in `checks_iff` is sharp at every positive dimension.
Give row `i` payoff `n` on coordinate `i` and `-1` on all others.
Omitting a row lets us put double weight on that coordinate. -/
theorem sharp (H : Type) [Fintype H] [Nonempty H] :
    ∃ d : H → H → ℚ, (¬ ∃ μ, Balances univ d μ) ∧
      ∀ s : Finset H, s.card < Fintype.card H →
        ∃ μ : H → ℚ, (∀ w, 0 < μ w) ∧ ∀ i ∈ s, ∑ w, μ w * d i w = 0 := by
  classical
  let d := fun i w : H => (if i = w then (Fintype.card H : ℚ) + 1 else 0) - 1
  refine ⟨d, (not_exists_iff _ _).mpr ?_, fun s hs => ?_⟩
  · have e (w : H) : (∑ i, 1 * d i w) = 1 := by simp [d, sum_sub_distrib]
    exact ⟨univ,le_rfl,fun _ => 1, fun w _ => (e w).trans_ge zero_le_one,
      Classical.arbitrary H, mem_univ _, by rw [e]; exact zero_lt_one⟩
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card (show s.card < #(univ : Finset H) by
    simpa using hs)
  let μ := fun w => 1 + (if j = w then 1 else 0 : ℚ)
  have total : (∑ w, μ w) = Fintype.card H + (1 : ℚ) := by simp [μ, sum_add_distrib]
  refine ⟨μ, fun w => ?_, fun i hi => ?_⟩
  · dsimp [μ]
    split <;> norm_num
  · have ji : j ≠ i := ne_of_mem_of_not_mem hi hj |>.symm
    have ei : μ i = 1 := by simp [μ, ji]
    simp only [d, mul_sub, sum_sub_distrib, mul_one, mul_ite, mul_zero,
      Fintype.sum_ite_eq, ei, total, one_mul, sub_self]

end Rati.Math.Stiemke
