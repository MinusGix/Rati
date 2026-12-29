/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.TwoReaderTension
import Rati.Condensation.ConditionalCharge
import Rati.Condensation.MixtureEntropy

/-!
# Indexing the existing three excesses by a single coalition

A singleton is indexed by its reader and the pair by none.
This lets the same comparison apply to every linear weighting.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X S T : Type} [Fintype E]

/-- Read the existing triple in the order used by costs. -/
def account (t : ℝ × ℝ × ℝ) : Option Bool → ℝ
  | some false => t.1
  | some true => t.2.1
  | none => t.2.2

theorem account_mono : Monotone account := by
  rintro u v h (_|(_|_))
  · exact h.2.2
  · exact h.1
  exact h.2.1

theorem account_le {t : ℝ × ℝ × ℝ} {c : ℝ} :
    account t ≤ (fun _ => c) ↔ maxExcess t ≤ c := by
  rw [maxExcess_le]
  refine ⟨fun h => ⟨h (some false),h (some true),h none⟩,fun h i => ?_⟩
  have k := account_mono h i
  rcases i with _|(_|_) <;> exact k

theorem account_shared (μ : Law E) (x : Bool → E → X) (s : E → S) (i : Option Bool) :
    account (sharedCosts μ x s) i =
      (match i with
      | some j => μ.given (x j) s + μ.H s - μ.H (x j)
      | none => μ.given (x false) s + μ.given (x true) s + μ.H s - μ.H (reports x)) := by
  rcases i with _|(_|_) <;> simp only [account,sharedCosts,info,joint_reports] <;>
    linarith only [μ.given_swap s (x false),μ.given_swap s (x true)]

theorem account_congr (μ : Law E) (x : Bool → E → X) {s : E → S} {t : E → T}
    (same : ∀ a b, s a = s b ↔ t a = t b) (i : Option Bool) :
    account (sharedCosts μ x s) i = account (sharedCosts μ x t) i := by
  rw [account_shared,account_shared]
  have k (j) := μ.given_congr (x j) same
  cases i <;> simp only [μ.H_congr same,k]

end Rati.Condensation.TwoReader.Experiment
