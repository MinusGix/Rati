/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT
import SLT.VolumeScaling.LFoldProduct

/-!
# A coin with a singular family of optimal parameters

The data always show heads. The model assigns heads probability
`exp (-(∏ i, w i)²)`, so any zero coordinate gives a perfect fit. This
example uses the volume definition alone. The model can assign zero
probability to tails and need not satisfy SLT's strict positivity assumptions.
-/

namespace Rati.SLT.ProductCoin

open Rati.Learning SingularLearningTheory MeasureTheory

variable {d : ℕ}

noncomputable def coin (w : Fin (d + 1) → ℝ) : ProbDist Bool ℝ :=
  ProbDist.mix (Real.exp (-((∏ i, w i) ^ 2))) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
    (ProbDist.dirac false) (ProbDist.dirac true)

theorem covers (w : Fin (d + 1) → ℝ) : AbsCont (ProbDist.dirac true) (coin w) := by
  intro b hb
  cases b
  · simp at hb
  · simp [coin, Real.exp_ne_zero]

theorem loss (w : Fin (d + 1) → ℝ) :
    excessLoss (ProbDist.dirac (R := ℝ) true).toPMF.toMeasure
      (fun v => (coin v).prob) 0 w = (∏ i, w i) ^ 2 := by
  rw [excessLoss_eq_klDiv_sub _ coin (covers 0) (covers w)]
  simp [klDiv, coin, Real.log_inv]

/-- A fixed positive batch size preserves both the coefficient 1/2 and the
multiplicity (the number of factors). For two parameters the loss is x²y². -/
theorem batch_exponents {T : ℕ} (hT : 0 < T) :
    HasLLCExponentsOn volume (Set.univ.pi fun _ : Fin (d + 1) => Set.Icc (-1 : ℝ) 1)
      (excessLoss ((ProbDist.dirac (R := ℝ) true).iid T).toPMF.toMeasure
        (fun v => ((coin v).iid T).prob) 0) (1 / 2) (d + 1) := by
  rw [hasLLCExponentsOn_iid_iff _ coin (covers 0) (fun v _ => covers v) hT,
    funext (loss (d := d))]
  exact (hasLLCOn_prod_sq d).hasLLCExponentsOn (by positivity)

end Rati.SLT.ProductCoin
