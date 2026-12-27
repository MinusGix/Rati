/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LocalIndependence

/-!
# Bounding a sum by estimates on subsets of one size

Cyclic translates count every letter equally often.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Rati.Learning

variable {n : ℕ}

/-- If every m positions cost at most B, the average per letter
is at most B/m. The statement includes the empty set. -/
theorem translate_bound [NeZero n] (f : Fin n → ℝ) (A : Finset (Fin n)) {B : ℝ}
    (h : ∀ t : Finset (Fin n), t.card = A.card → ∑ j ∈ t, f j ≤ B) :
    A.card * (∑ i, f i) ≤ n * B := by
  have k (i : Fin n) : ∑ j ∈ A, f (i+j) ≤ B := by
    have m := h (A.map (Equiv.addLeft i).toEmbedding) (Finset.card_map _)
    rw [Finset.sum_map] at m
    exact m
  have e (j : Fin n) : ∑ i, f (i+j) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight j) f
  have q := Finset.sum_le_sum (s := Finset.univ) fun i _ => k i
  rw [Finset.sum_comm] at q
  simpa only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using q

end Rati.Condensation.Law.Local
