/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MixturePolynomial
import Rati.Learning.ClippedCoin
import Rati.Math.ChebyshevOutside

/-!
# The cost of reversing a mixture observation

Suppose the postprocessed bit still gives nonnegative rows at
a negative mixing weight. A simulated bit would require a negative
probability there. Polynomial extrapolation turns this into a
positive error bound on the actual population interval.
-/

noncomputable section
namespace Rati.Learning.Channel.BinaryMixture
open Rati.Math Set Polynomial

variable {Θ Y : Type*} [Fintype Y] {m : ℕ} {T : Channel Θ Bool ℝ}
    {K : Channel Bool Y ℝ} {s c d ε : ℝ}

/-- A uniform error over the actual experiment forces a bound on
how negative the extrapolated mixing weight can be. -/
theorem reversal (hm : 0 < m) (hs : 1 ≤ s)
    (hr : ∀ x ∈ Ioo (-1 : ℝ) 1, c + d * x ∈ range (fun θ => T θ true))
    (hk : ∀ y, 0 ≤ row K (c + d * ((s + s⁻¹) / 2)) y)
    (h : ((K.comp T).iid m).Simulates T ε) :
    -(c + d * ((s + s⁻¹) / 2)) ≤ ε * s ^ m := by
  obtain ⟨G, he⟩ := h
  let P : ℝ[X] := (∑ y, word K y * C (G y true)) - X
  have hd : P.natDegree ≤ m := by
    refine (natDegree_sub_le_of_le
      (natDegree_sum_le_of_forall_le _ _ fun y _ =>
        (natDegree_mul_C_le _ _).trans (word_degree K y))
      (natDegree_X_le.trans hm)).trans (max_self _).le
  have ha (θ : Θ) : |P.eval (T θ true)| ≤ ε := by
    rw [show P.eval (T θ true) = G.comp ((K.comp T).iid m) θ true - T θ true by
      simp only [P, eval_sub, eval_X, eval_finsetSum, eval_mul, eval_C, word_at, comp_apply],
      abs_sub_comm, ← ClippedCoin.tv_bool]
    exact he θ
  have hu (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : |P.eval (c + d * x)| ≤ ε := by
    obtain ⟨θ, ht⟩ := hr x hx
    rw [← ht]
    exact ha θ
  refine le_trans ?_ (Extrapolation.affine hd hs hu)
  simp only [P, eval_sub, eval_X, eval_finsetSum, eval_mul, eval_C, eval_word]
  rw [le_sub_iff_add_le, neg_add_cancel]
  exact Finset.sum_nonneg fun y _ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => hk _) ((G y).nonneg _)

end Rati.Learning.Channel.BinaryMixture
