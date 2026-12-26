/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Likelihood

/-!
# When do local merges preserve mutual information?
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E X Y : Type} [Fintype E] (μ : Law E) {x : Bool → E → X} {y : Bool → E → Y}

/-- Equality of information is equivalent to constancy of the
likelihood ratios along all proposed row and column merges. -/
theorem info_eq_iff_rows (reads : ∀ i, Function.FactorsThrough (x i) (y i)) :
    info μ y = info μ x ↔
      ∀ i, Function.FactorsThrough (μ.likelihood (y i) (y (!i))) (x i) := by
  rw [info_eq_iff_forecast μ reads]
  exact ⟨fun h i w v t => (μ.likelihood_row_iff _ _ w v).mpr (h i t),
    fun h i w v t => (μ.likelihood_row_iff _ _ w v).mp (h i t)⟩

/-- Merging the rows and columns simultaneously retains every likelihood
ratio exactly when it retains mutual information. -/
theorem info_eq_iff_likelihood (reads : ∀ i, Function.FactorsThrough (x i) (y i)) :
    info μ y = info μ x ↔
      μ.likelihood (y false) (y true) = μ.likelihood (x false) (x true) := by
  rw [info_eq_iff_rows μ reads]
  constructor
  · intro h
    have left : μ.likelihood (y false) (y true) = μ.likelihood (x false) (y true) :=
      μ.likelihood_merge (reads false) (h false)
    have small : Function.FactorsThrough (μ.likelihood (y true) (x false)) (x true) := by
      intro a b eq
      funext v
      rw [likelihood_swap,likelihood_swap _ (y true) (x false) b,← left,
        likelihood_swap,likelihood_swap _ (y false) (y true) v b]
      exact congrFun (h true eq) v
    funext w v
    rw [left,likelihood_swap,μ.likelihood_merge (reads true) small,likelihood_swap]
  intro eq i w v e
  funext z
  cases i
  · change μ.likelihood (y false) (y true) w z = μ.likelihood (y false) (y true) v z
    rw [eq]
    simp only [likelihood,e]
  change μ.likelihood (y true) (y false) w z = μ.likelihood (y true) (y false) v z
  rw [likelihood_swap,likelihood_swap _ (y true) (y false) v,eq]
  simp only [likelihood,e]

end Rati.Condensation.TwoReader
