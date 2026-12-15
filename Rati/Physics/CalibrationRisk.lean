/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.CalibrationParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Statistical self-calibration

A known law on the entire pattern of physical changes is shared by both
hypotheses. No independence between features and no prior odds of drift
are required. Minimize the worse of the two conditional errors.
-/

@[expose] public section

namespace Rati.Physics.Calibration

variable {I : Type}

def difference (x y : Pattern I) : Pattern I := fun i => x i ^^ y i

/-- For fixed raw bits and current key the discrepancy retains the whole
new observation. -/
theorem difference_twice (x y : Pattern I) : difference x (difference x y) = y := by
  funext i
  simp [difference]

/-- The discrepancy is the physical change mask under stability and
its complement under drift. -/
theorem difference_eq (raw mask : Pattern I) (old now : Bool) :
    difference (interpret now raw) (difference (interpret old raw) mask) =
      interpret (old ^^ now) mask := by
  funext i
  unfold difference interpret
  cases old <;> cases now <;> cases raw i <;> cases mask i <;> rfl

variable [Fintype I] [DecidableEq I]

/-- A joint law over physical changes conditional on the given archive. -/
structure Law (I : Type) [Fintype I] [DecidableEq I] where
  mass : Pattern I → ℚ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

open Finset

variable (W : Law I)

/-- p x is the probability of reporting drift on discrepancy x. -/
def risk (p : Pattern I → ℚ) (d : Bool) :=
  ∑ x, W.mass x * (if d then 1 - p (interpret true x) else p x)

def overlap := ∑ x, min (W.mass x) (W.mass (interpret true x))

/-- Compare the two likelihoods, tossing a fair coin on ties. -/
def choose (x : Pattern I) : ℚ :=
  if W.mass x < W.mass (interpret true x) then 1
  else if W.mass (interpret true x) < W.mass x then 0 else 1 / 2

theorem choose_valid (x : Pattern I) : 0 ≤ W.choose x ∧ W.choose x ≤ 1 := by
  unfold choose
  split
  · norm_num
  · split <;> norm_num

private theorem sum_risk (p : Pattern I → ℚ) :
    W.risk p false + W.risk p true =
      ∑ x, (W.mass x * p x + W.mass (interpret true x) * (1 - p x)) := by
  let swap := Function.Involutive.toPerm (interpret (I := I) true) (interpret_twice true)
  have eq := Equiv.sum_comp swap (fun x => W.mass x * (1 - p (interpret true x)))
  simp only [risk, Bool.false_eq_true, ↓reduceIte, sum_add_distrib]
  simpa [swap, Function.Involutive.toPerm] using
    congrArg (fun z => (∑ x, W.mass x * p x) + z) eq.symm

/-- Every randomized reader pays at least the overlap in the sum of
its two conditional errors. -/
theorem lower (p : Pattern I → ℚ) (valid : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    W.overlap ≤ W.risk p false + W.risk p true := by
  rw [sum_risk]
  apply sum_le_sum
  intro x _
  let a := W.mass x
  let b := W.mass (interpret true x)
  linarith only [mul_le_mul_of_nonneg_right (min_le_left a b) (valid x).1,
    mul_le_mul_of_nonneg_right (min_le_right a b) (sub_nonneg.mpr (valid x).2)]

theorem choose_risk (d : Bool) : W.risk W.choose d = W.overlap / 2 := by
  have eq (x : Pattern I) : 1 - W.choose (interpret true x) = W.choose x := by
    simp only [choose, interpret_twice]
    split_ifs <;> linarith
  have same : W.risk W.choose true = W.risk W.choose false := by simp [risk, eq]
  have tight : W.risk W.choose false + W.risk W.choose true = W.overlap := by
    rw [sum_risk]
    apply sum_congr rfl
    intro x _
    unfold choose
    rcases lt_trichotomy (W.mass x) (W.mass (interpret true x)) with h | h | h
    · simp [h, min_eq_left h.le]
    · simp [h]; ring
    · simp [h, h.not_gt, min_eq_right h.le]
  cases d <;> linarith

theorem minimax_iff (z : ℚ) :
    (∃ p : Pattern I → ℚ, (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧ ∀ d, W.risk p d ≤ z) ↔
      W.overlap / 2 ≤ z := by
  constructor
  · rintro ⟨p, valid, ok⟩
    linarith only [W.lower p valid, ok false, ok true]
  · exact fun h => ⟨W.choose, W.choose_valid, fun d => (W.choose_risk d).le.trans h⟩

theorem overlap_zero : W.overlap = 0 ↔
    ∀ x, W.mass x = 0 ∨ W.mass (interpret true x) = 0 := by
  unfold overlap
  rw [sum_eq_zero_iff_of_nonneg (fun x _ => le_min (W.nonneg x) (W.nonneg _))]
  simp only [mem_univ, forall_const]
  apply forall_congr'
  intro x
  have a := W.nonneg x
  have b := W.nonneg (interpret true x)
  rw [min_def]
  split <;> constructor
  · exact Or.inl
  · rintro (h | h) <;> linarith
  · exact Or.inr
  · rintro (h | h) <;> linarith

theorem overlap_one : W.overlap = 1 ↔
    ∀ x, W.mass x = W.mass (interpret true x) := by
  unfold overlap
  rw [← W.total, sum_eq_sum_iff_of_le (fun x _ => min_le_left _ _)]
  simp only [mem_univ, forall_const, min_eq_left_iff]
  constructor
  · intro h x
    exact le_antisymm (h x) (by simpa using h (interpret true x))
  · exact fun h x => (h x).le

/-- Exchange the roles of change and persistence at every site. -/
def mirror : Law I where
  mass x := W.mass (interpret true x)
  nonneg _ := W.nonneg _
  total := (Equiv.sum_comp (Function.Involutive.toPerm _ (interpret_twice true)) W.mass).trans
    W.total

/-- Stability under W and drift under the mirror law induce the same
discrepancy distribution. A common rule must pay for opposite answers. -/
theorem mirror_risk (p : Pattern I → ℚ) :
    W.risk p false + W.mirror.risk p true = 1 := by
  have swap := Equiv.sum_comp (Function.Involutive.toPerm _ (interpret_twice true))
    (fun x => W.mass x * (1 - p x))
  change (∑ x, W.mass (interpret true x) * (1 - p (interpret true x))) = _ at swap
  simp only [risk, mirror, Bool.false_eq_true, ↓reduceIte, swap, ← sum_add_distrib]
  refine Eq.trans ?_ W.total
  apply sum_congr rfl
  intro x _
  ring

/-- In an ambiguity set containing both laws, the minimax risk is a half
even if each law separately permits perfect discrimination. -/
theorem mirror_iff (z : ℚ) :
    (∃ p : Pattern I → ℚ, (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧
      ∀ d, W.risk p d ≤ z ∧ W.mirror.risk p d ≤ z) ↔ 1 / 2 ≤ z := by
  constructor
  · rintro ⟨p, _, h⟩
    linarith only [W.mirror_risk p, (h false).1, (h true).2]
  · intro hz
    have fair (L : Law I) (d : Bool) : L.risk (fun _ => 1 / 2) d ≤ z := by
      cases d <;> norm_num [risk, ← sum_mul, L.total] <;> exact hz
    exact ⟨_, fun _ => by norm_num, fun d => ⟨fair W d, fair W.mirror d⟩⟩

end Law

end Rati.Physics.Calibration
