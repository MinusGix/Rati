/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Bridge.AcquisitionValue
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Which training targets move a purchase forecast?

Hold the design, penalty and loss multiplier fixed. For each training row,
fit the target that is one on this row and zero elsewhere. The resulting
predictions on a new offer are its linear weights on the original targets.
An unpenalized unit intercept makes these weights sum to one. Negative
weights can still reverse the effect of increasing a proof prize.

The guarantees below concern exact refits with new targets. They do not
account for reselecting the design or penalty, or for errors in new features.
-/

@[expose] public section

namespace Rati.Bridge.AcquisitionInfluence

open Finset AcquisitionValue

variable {I J : Type} [Fintype I] [Fintype J]

def score (h y : I → ℚ) := ∑ i, h i * y i

def oneHot {A : Type} [DecidableEq A] (i k : A) : ℚ := if i = k then 1 else 0

@[simp] theorem score_oneHot [DecidableEq I] (h : I → ℚ) (i : I) :
    score h (oneHot i) = h i := by simp [score, oneHot, mul_ite]

/-- Hold the coefficients of the one-hot fits as the rows of r. -/
def combine (r : I → J → ℚ) (y : I → ℚ) (j : J) := ∑ i, r i j * y i

def influence (r : I → J → ℚ) (z : J → ℚ) (i : I) := score z (r i)

theorem score_combine (r : I → J → ℚ) (y : I → ℚ) (z : J → ℚ) :
    score z (combine r y) = score (influence r z) y := by
  simp only [score, combine, influence, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

section Fits

variable (x : I → J → ℚ) (m : ℚ) (penalty : J → ℚ)

def Identified : Prop :=
  ∀ y w v, Normal x y m penalty w → Normal x y m penalty v → w = v

/-- The uniqueness conditions used by the integer certificate checker. -/
theorem identified (hm : 0 < m) (hp : ∀ j, 0 ≤ penalty j) (a : J)
    (others : ∀ j, j ≠ a → 0 < penalty j) (observed : ∃ i, x i a ≠ 0) :
    Identified x m penalty := by
  intro y w v hw hv
  exact unique x y m penalty v w hv hm hp a others observed
    (le_antisymm (optimal x y m penalty w v hw hm.le hp) (optimal x y m penalty v w hv hm.le hp))

variable [DecidableEq I] (r : I → J → ℚ)
    (fits : ∀ i, Normal x (oneHot i) m penalty (r i))
    (id : Identified x m penalty)

include fits in
/-- Superposition gives a certified refit for every rational target
vector. Even singular systems admit this construction. -/
theorem normal_combine (y : I → ℚ) : Normal x y m penalty (combine r y) := by
  have residual (i : I) : predict x (combine r y) i - y i =
      ∑ k, (predict x (r k) i - oneHot k i) * y k := by
    change score (x i) (combine r y) - y i = _
    rw [score_combine]
    simp [score, influence, predict, sub_mul, sum_sub_distrib, oneHot, ite_mul]
  intro j
  simp only [residual, combine, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_eq_zero fun k _ => ?_
  simpa only [add_mul, sum_mul, mul_sum, mul_assoc, zero_mul] using
    congrArg (· * y k) (fits k j)

include fits id in
/-- Read the forecast at an arbitrary new row as a signed sum over
training outcomes. The fit w can be certified independently of r. -/
theorem reconstruct (z : J → ℚ) {y : I → ℚ} {w : J → ℚ} (hw : Normal x y m penalty w) :
    score z w = score (influence r z) y := by
  rw [id y w _ hw (normal_combine x m penalty r fits y), score_combine]

include fits id in
theorem sum_one (z : J → ℚ) (a : J) (train : ∀ i, x i a = 1)
    (test : z a = 1) (free : penalty a = 0) : ∑ i, influence r z i = 1 := by
  classical
  have exactFit : Normal x (fun _ => 1) m penalty (oneHot a) := by
    intro j
    have row (i) : predict x (oneHot a) i = 1 := (score_oneHot (x i) a).trans (train i)
    by_cases h : a = j
    · subst j
      simp [row, free]
    · simp [row, oneHot, h]
  have h := reconstruct x m penalty r fits id z exactFit
  rw [score_oneHot, test] at h
  simpa only [score, mul_one] using h.symm

end Fits

section Sensitivity

variable (h y : I → ℚ)

/-- Repricing all observations by t times their additional proof counts.
The slope can be negative even if no training block lost a proof. -/
theorem reprice (t : ℚ) (d : I → ℚ) :
    score h (fun i => y i + t * d i) = score h y + t * score h d := by
  simp only [score, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem order_iff :
    (∀ u v : I → ℚ, (∀ i, u i ≤ v i) → score h u ≤ score h v) ↔ ∀ i, 0 ≤ h i := by
  constructor
  · classical
    intro mono i
    have bound := mono (fun _ => 0) (oneHot i) (by intro j; unfold oneHot; split <;> simp)
    rw [score_oneHot] at bound
    simpa [score] using bound
  · intro pos u v le
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (pos i)

def amplification := ∑ i, |h i|

def negativeMass := ∑ i, max 0 (-h i)

theorem amplification_eq (total : ∑ i, h i = 1) :
    amplification h = 1 + 2 * negativeMass h := by
  rw [← total, negativeMass, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total 0 (h i) with hi | hi
  · rw [abs_of_nonneg hi, max_eq_left (neg_nonpos.mpr hi)]
    ring
  · rw [abs_of_nonpos hi, max_eq_right (neg_nonneg.mpr hi)]
    ring

theorem change_le (v : I → ℚ) {ε : ℚ} (close : ∀ i, |v i - y i| ≤ ε) :
    |score h v - score h y| ≤ ε * amplification h := by
  rw [score, score, ← sum_sub_distrib, amplification, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (close i) (abs_nonneg _)

/-- Every point in the error band is attainable, including both
endpoints. Shift each label according to the sign of its weight. -/
theorem attainable (q : ℚ) {ε : ℚ} (he : 0 ≤ ε) :
    (∃ v : I → ℚ, (∀ i, |v i - y i| ≤ ε) ∧ score h v = q) ↔
      |q - score h y| ≤ ε * amplification h := by
  constructor
  · rintro ⟨v, close, rfl⟩
    exact change_le h y v close
  intro band
  have nonneg : 0 ≤ amplification h := sum_nonneg fun _ _ => abs_nonneg _
  rcases nonneg.eq_or_lt with zero | pos
  · rw [← zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at band
    exact ⟨y, by simpa using (fun _ : I => he), band.symm⟩
  let δ := (q - score h y) / amplification h
  have small : |δ| ≤ ε := by
    rw [abs_le, le_div_iff₀ pos, div_le_iff₀ pos, neg_mul]
    exact abs_le.mp band
  let v := fun i => y i + if 0 ≤ h i then δ else -δ
  refine ⟨v, ?_, ?_⟩
  · intro i
    unfold v
    rw [add_sub_cancel_left]
    split <;> simpa using small
  · calc
      score h v = score h y + δ * amplification h := by
        rw [score, score, amplification, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        unfold v
        split
        · rw [abs_of_nonneg ‹_›]
          ring
        · rw [abs_of_neg (lt_of_not_ge ‹_›)]
          ring
      _ = q := by
        rw [div_mul_cancel₀ _ pos.ne']
        ring

/-- Negative mass is the sharp overshoot in either direction for labels
confined to [0,1]. The same weights govern every target vector. -/
theorem unit_range (total : ∑ i, h i = 1) (q : ℚ) :
    (∃ v : I → ℚ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ score h v = q) ↔
      -negativeMass h ≤ q ∧ q ≤ 1 + negativeMass h := by
  have center : score h (fun _ => 1/2) = 1/2 := by
    rw [score, ← sum_mul, total, one_mul]
  have centered (v : I → ℚ) : (∀ i, 0 ≤ v i ∧ v i ≤ 1) ↔ ∀ i, |v i - 1/2| ≤ 1/2 := by
    refine forall_congr' fun i => ?_
    rw [abs_le]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  simp_rw [centered]
  rw [attainable h (fun _ => 1/2) q (by norm_num : (0 : ℚ) ≤ 1/2), center,
    amplification_eq h total, abs_le]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem preserves_iff (total : ∑ i, h i = 1) :
    (∀ v : I → ℚ, (∀ i, 0 ≤ v i ∧ v i ≤ 1) → 0 ≤ score h v ∧ score h v ≤ 1) ↔
      ∀ i, 0 ≤ h i := by
  constructor
  · classical
    intro ok i
    have h := (ok (oneHot i) (by intro j; unfold oneHot; split <;> simp)).1
    rwa [score_oneHot] at h
  · intro pos v hv
    exact ⟨sum_nonneg fun i _ => mul_nonneg (pos i) (hv i).1,
      (sum_le_sum fun i _ => mul_le_of_le_one_right (pos i) (hv i).2).trans_eq total⟩

end Sensitivity

section Refits

variable [DecidableEq I] (x : I → J → ℚ) (m : ℚ) (penalty : J → ℚ) (r : I → J → ℚ)
    (fits : ∀ i, Normal x (oneHot i) m penalty (r i)) (id : Identified x m penalty)
    (z : J → ℚ) {y : I → ℚ} {w : J → ℚ} (hw : Normal x y m penalty w)

include fits id hw

/-- Refit after changing the prize while keeping every other input fixed. -/
theorem refit_slope (d : I → ℚ) (t : ℚ) {v : J → ℚ}
    (hv : Normal x (fun i => y i + t * d i) m penalty v) :
    score z v = score z w + t * score (influence r z) d := by
  rw [reconstruct x m penalty r fits id z hv, reconstruct x m penalty r fits id z hw,
    reprice]

/-- Exact feasibility of a proposed new forecast q under a uniform
target perturbation budget. In particular q = 0 tests reaching the tie. -/
theorem refit_iff (q : ℚ) {ε : ℚ} (he : 0 ≤ ε) :
    (∃ v u, (∀ i, |v i - y i| ≤ ε) ∧ Normal x v m penalty u ∧ score z u = q) ↔
      |q - score z w| ≤ ε * amplification (influence r z) := by
  rw [reconstruct x m penalty r fits id z hw, ← attainable _ _ _ he]
  constructor
  · rintro ⟨v, u, close, hu, eq⟩
    exact ⟨v, close, (reconstruct x m penalty r fits id z hu).symm.trans eq⟩
  · rintro ⟨v, close, eq⟩
    exact ⟨v, combine r v, close, normal_combine x m penalty r fits v,
      (score_combine r v z).trans eq⟩

end Refits

end Rati.Bridge.AcquisitionInfluence
