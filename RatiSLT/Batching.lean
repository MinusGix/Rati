/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Finite
import Rati.Learning.Minimax
import SLT.VolumeScaling.Comparison

/-!
# Independent batches preserve learning exponents

Both the data law and the model are repeated. The parameter and its prior
stay fixed. The identity holds even for a misspecified model.
-/

namespace Rati.SLT

open Rati.Learning SingularLearningTheory MeasureTheory

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable {d : ℕ} (q : ProbDist X ℝ) (p : (Fin d → ℝ) → ProbDist X ℝ)
variable {w₀ w : Fin d → ℝ}

/-- Treating a batch of `T` observations as one datum multiplies excess loss by `T`. -/
theorem excessLoss_iid (h₀ : AbsCont q (p w₀)) (h : AbsCont q (p w)) (T : ℕ) :
    excessLoss (q.iid T).toPMF.toMeasure (fun v => ((p v).iid T).prob) w₀ w =
      (T : ℝ) * excessLoss q.toPMF.toMeasure (fun v => (p v).prob) w₀ w := by
  rw [excessLoss_eq_klDiv_sub _ (fun v => (p v).iid T) (h₀.iid T) (h.iid T),
    excessLoss_eq_klDiv_sub q p h₀ h, klDiv_iid h, klDiv_iid h₀, mul_sub]

/-- Any fixed positive batch size gives exactly the same sublevel-volume exponents
on `W`, for the same parameter measure. This transfers existence in both directions. -/
theorem hasLLCExponentsOn_iid_iff {μ : Measure (Fin d → ℝ)} {W : Set (Fin d → ℝ)}
    {lam m : ℝ} (h₀ : AbsCont q (p w₀)) (h : ∀ v ∈ W, AbsCont q (p v))
    {T : ℕ} (hT : 0 < T) :
    HasLLCExponentsOn μ W
      (excessLoss (q.iid T).toPMF.toMeasure (fun v => ((p v).iid T).prob) w₀) lam m ↔
    HasLLCExponentsOn μ W
      (excessLoss q.toPMF.toMeasure (fun v => (p v).prob) w₀) lam m := by
  have hpos : 0 < (T : ℝ) := by exact_mod_cast hT
  have scale := fun v hv => excessLoss_iid q p h₀ (h v hv) T
  constructor
  · intro batch
    exact batch.of_mutually_dominated hpos (inv_pos.mpr hpos)
      (fun v hv => (scale v hv).le)
      (fun v hv => by rw [scale v hv, inv_mul_cancel_left₀ hpos.ne'])
  · intro single
    exact single.of_bounded_unit' hpos hpos
      (fun v hv => (scale v hv).ge) (fun v hv => (scale v hv).le)

end Rati.SLT
