/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEstimator
import Rati.Condensation.ParityCheck

/-!
# An exact rational covariance fit by scanning just the row assignments

A fixed choice of row bits leaves a separate linear decision in each
column. This works on arbitrary tables and allows unoccupied cells.
-/

noncomputable section
namespace Rati.Condensation.Weights
open Rati.Learning NoisyParity NoisyParity.Refined NoisyParity.Refined.Fit

variable {E X : Type} [Fintype E] (t : Weights E) (x : Bool → E → X)

def normalized (w : E) := t.weight w / ∑ v, t.weight v

def polarity (a : Bool) : ℚ := if a then -1 else 1

def mean (f : X → Bool) := ∑ w, t.normalized w * polarity (f (x false w))

variable [DecidableEq X]

/-- The signed imbalance of a column after centering the row test. -/
def column (f : X → Bool) (j : X) :=
  ∑ w, if x true w = j then t.normalized w * (polarity (f (x false w)) - t.mean x f) else 0

/-- Choose the sign in each column to make its contribution nonnegative. -/
def complete (f : X → Bool) : Rule X :=
  fun i => if i then fun j => decide (t.column x f j < 0) else f

variable [Fintype X]

def strength (f : X → Bool) := ∑ j, |t.column x f j|

/-- No search over column bit assignments or noise values. -/
def peak := Finset.univ.sup' Finset.univ_nonempty (t.strength x)

def winners := Finset.univ.filter fun f => t.strength x f = t.peak x

def fittedNoise := (1 - t.peak x) / 2

variable [Nonempty E]

theorem normalized_eq (w) : (t.normalized w : ℝ) = t.law.p w := by
  simp [normalized,law]

theorem polarity_eq (a) : (polarity a : ℝ) = NoisyParity.sign a := by
  cases a <;> simp [polarity,NoisyParity.sign]

theorem expand (a : Rule X) : score (observed t.law x) a =
    ((∑ j, t.column x (a false) j * polarity (a true j) : ℚ) : ℝ) := by
  have e : (∑ j, t.column x (a false) j * polarity (a true j)) =
      ∑ w, t.normalized w * (polarity (a false (x false w)) - t.mean x (a false)) *
        polarity (a true (x true w)) := by
    simp only [column,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  rw [e,Rat.cast_sum]
  simp only [score,observed,ProbDist.expect_map]
  simp only [ProbDist.expect,Rat.cast_mul,Rat.cast_sub,normalized_eq,polarity_eq,TwoReader.reports]
  have avg : (t.mean x (a false) : ℝ) =
      ∑ w, t.law.p w * NoisyParity.sign (a false (x false w)) := by
    simp [mean,normalized_eq,polarity_eq]
  rw [← avg,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem score_le (a : Rule X) :
    score (observed t.law x) a ≤ (t.strength x (a false) : ℝ) := by
  rw [expand,strength,Rat.cast_le]
  apply Finset.sum_le_sum
  intro j _
  cases h : a true j
  · simpa only [polarity,Bool.false_eq_true,ite_false,mul_one] using
      le_abs_self (t.column x (a false) j)
  simpa only [polarity,ite_true,mul_neg_one] using neg_le_abs (t.column x (a false) j)

theorem score_complete (f : X → Bool) :
    score (observed t.law x) (t.complete x f) = (t.strength x f : ℝ) := by
  rw [expand,strength,Rat.cast_inj]
  apply Finset.sum_congr rfl
  intro j _
  change t.column x f j * polarity (decide (t.column x f j < 0)) = _
  rcases lt_or_ge (t.column x f j) 0 with l|l
  · simp [polarity,l,abs_of_neg l]
  simp [polarity,l.not_gt,abs_of_nonneg l]

omit [Nonempty E] in
theorem winner_exists : (t.winners x).Nonempty := by
  obtain ⟨f,_,h⟩ := Finset.univ.exists_max_image (t.strength x) Finset.univ_nonempty
  exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    le_antisymm (Finset.le_sup' _ (Finset.mem_univ _)) (Finset.sup'_le _ _ h)⟩⟩

theorem winner {f : X → Bool} (h : f ∈ t.winners x) :
    Best (observed t.law x) (t.complete x f) ∧
      level (observed t.law x) (t.complete x f) = (t.fittedNoise x : ℝ) := by
  have e := (t.score_complete x f).trans (congrArg (fun q : ℚ => (q : ℝ))
    (Finset.mem_filter.mp h).2)
  constructor
  · intro a
    rw [e]
    exact (t.score_le x a).trans (Rat.cast_le.mpr (Finset.le_sup' _ (Finset.mem_univ _)))
  rw [level,e,fittedNoise]
  push_cast
  rfl

end Rati.Condensation.Weights
