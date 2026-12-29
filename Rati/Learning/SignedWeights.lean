/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Channel

/-! # Realizing a signed perturbation by two probability laws

Add the same strictly positive baseline to both sides before
normalizing. The resulting scale is common to all coordinates.
-/

namespace Rati.Learning.ProbDist

variable {A R : Type*} [Fintype A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Express a zero-sum vector as a positive multiple of a
difference of two full-support laws. -/
theorem realize_zero_sum {w : A → R} (hw : ∑ i, w i = 0) [Nonempty A] :
    ∃ p q : ProbDist A R, (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧
      ∃ t > (0 : R), ∀ i, p i - q i = t * w i := by
  let v (i) := |w i| + 1
  let u (i) := w i + v i
  have hv (i) : 0 < v i := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hu (i) : 0 < u i := by
    unfold u v
    rw [← add_assoc]
    apply add_pos_of_nonneg_of_pos _ one_pos
    simpa using add_le_add_right (neg_le_abs (w i)) (w i)
  have hp : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  have he : ∑ i, u i = ∑ i, v i := by simp [u, Finset.sum_add_distrib, hw]
  refine ⟨ofNonnegWeights u (fun i => (hu i).le) (he.symm ▸ hp),
    ofNonnegWeights v (fun i => (hv i).le) hp, ?_, ?_, (∑ i, v i)⁻¹, inv_pos.mpr hp, ?_⟩
  · intro i
    rw [ofNonnegWeights_apply, he]
    exact div_pos (hu _) hp
  · intro i
    rw [ofNonnegWeights_apply]
    exact div_pos (hv _) hp
  intro i
  rw [ofNonnegWeights_apply, ofNonnegWeights_apply, he, ← sub_div, inv_mul_eq_div]
  simp [u]

end Rati.Learning.ProbDist
