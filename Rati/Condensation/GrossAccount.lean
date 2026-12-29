/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.AccountTriple
import Rati.Condensation.BlockUpper

/-!
# The original entropy and the cost before subtracting it

For each coalition the original report is a single reader's
observation or the pair. The gross cost pays for the common label
and the private conditional entropies, before credit for this report.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X S : Type} [Fintype E]

def accountBase (μ : Law E) (x : Bool → E → X) : Option Bool → ℝ
  | some j => μ.H (x j)
  | none => μ.H (reports x)

def keyCost (μ : Law E) (x : Bool → E → X) (s : E → S) : Option Bool → ℝ
  | some j => μ.given s (x j)
  | none => μ.given s (reports x)

def grossCost (μ : Law E) (x : Bool → E → X) (s : E → S) (i : Option Bool) :=
  account (sharedCosts μ x s) i + accountBase μ x i

theorem grossCost_eq (μ : Law E) (x : Bool → E → X) (s : E → S) (i : Option Bool) :
    grossCost μ x s i =
      (match i with
      | some j => μ.given (x j) s + μ.H s
      | none => μ.given (x false) s + μ.given (x true) s + μ.H s) := by
  rw [grossCost,account_shared]
  cases i <;> simp only [accountBase,sub_add_cancel]

theorem accountBase_words (μ : Law E) (x : Bool → E → X) (n : ℕ) (i : Option Bool) :
    accountBase (μ.iid n) (words n x) i = n * accountBase μ x i := by
  cases i with
  | some j => exact μ.iid_H n (x j)
  | none => exact reports_words μ x n

theorem keyCost_le (μ : Law E) (x : Bool → E → X) (s : E → S) (i : Option Bool) :
    keyCost μ x s i ≤ μ.H s := by
  cases i <;> exact μ.given_le_H _ _

end Rati.Condensation.TwoReader.Experiment
