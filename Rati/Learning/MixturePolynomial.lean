/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FiniteSample
import Rati.Math.LineProducts

/-!
# Exact simulation at finitely many mixture proportions

The hidden bit is redrawn for each observation. Its unknown
probability is common to the whole sample. A single simulator that
works at more points than the larger sample size satisfies a
polynomial identity, even at signed weights.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Polynomial Rati.Math.LineProducts

variable {Θ Y Z : Type*} [Fintype Y] [Fintype Z] {m n : ℕ}

/-- Independent use of the same postprocessing suffices. -/
theorem BlackwellDominates.iid {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ}
    (h : K.BlackwellDominates L) (n : ℕ) : (K.iid n).BlackwellDominates (L.iid n) := by
  obtain ⟨G, rfl⟩ := h
  refine ⟨⟨fun w => ProbDist.pi fun i => G (w i)⟩, ?_⟩
  ext x z
  exact ProbDist.expect_pi_prod (fun _ : Fin n => K x) (fun i y => G y (z i))

theorem BlackwellDominates.precomp {W : Type*} [Fintype W]
    {K : Channel W Y ℝ} {L : Channel W Z ℝ}
    (h : K.BlackwellDominates L) (T : Channel Θ W ℝ) :
    (K.comp T).BlackwellDominates (L.comp T) := by
  obtain ⟨G, rfl⟩ := h
  exact ⟨G, (G.comp_assoc K T).symm⟩

namespace BinaryMixture

/-- More than n distinct values of the probability of a true bit. -/
def Enough (T : Channel Θ Bool ℝ) (n : ℕ) : Prop :=
  ∃ s : Finset ℝ, n < s.card ∧ (s : Set ℝ) ⊆ range (fun θ => T θ true)

theorem enough_of_infinite {T : Channel Θ Bool ℝ}
    (h : (range fun θ => T θ true).Infinite) (n : ℕ) : Enough T n := by
  obtain ⟨s, hs, he⟩ := h.exists_subset_card_eq (n + 1)
  exact ⟨s, he.symm ▸ Nat.lt_succ_self n, hs⟩

variable (K : Channel Bool Y ℝ)

def row (t : ℝ) (y : Y) := (1-t) * K false y + t * K true y

theorem row_at (T : Channel Θ Bool ℝ) (θ : Θ) (y : Y) :
    row K (T θ true) y = K.comp T θ y := by
  have e := (T θ).sum_eq_one
  rw [Fintype.sum_bool] at e
  rw [row, comp_apply, Fintype.sum_bool, show 1 - T θ true = T θ false by linarith, add_comm]

def word (w : Fin n → Y) : ℝ[X] :=
  lines (fun i => K false (w i)) (fun i => K true (w i))

theorem eval_word (t : ℝ) (w : Fin n → Y) :
    (word K w).eval t = ∏ i, row K t (w i) := eval_lines _ _ _

theorem word_degree (w : Fin n → Y) : (word K w).natDegree ≤ n := lines_degree _ _

theorem word_at (T : Channel Θ Bool ℝ) (θ : Θ) (w : Fin n → Y) :
    (word K w).eval (T θ true) = (K.comp T).iid n θ w := by
  simp only [eval_word, row_at, iid_apply]

variable {K} {L : Channel Bool Z ℝ} {T : Channel Θ Bool ℝ}

/-- Equality on the chosen population grid forces equality of every
coefficient in the output distribution. -/
theorem simulated_word (ht : Enough T (max m n)) (G : Channel (Fin m → Y) (Fin n → Z) ℝ)
    (he : G.comp ((K.comp T).iid m) = (L.comp T).iid n) (z : Fin n → Z) :
    ∑ y, word K y * C (G y z) = word L z := by
  obtain ⟨s, hs, hp⟩ := ht
  refine eq_on_grid ?_ (word_degree L z) hs ?_
  · exact natDegree_sum_le_of_forall_le _ _ fun y _ =>
      (natDegree_mul_C_le _ _).trans (word_degree K y)
  intro t ht
  obtain ⟨θ, rfl⟩ := hp ht
  simp only [eval_finsetSum, eval_mul, eval_C, word_at]
  rw [← he, comp_apply]

/-- If the target changes with the hidden bit, an exact simulator
cannot use fewer draws, even with a different channel on each side. -/
theorem sample_size (ht : Enough T (max m n)) (hl : L false ≠ L true)
    (h : ((K.comp T).iid m).BlackwellDominates ((L.comp T).iid n)) : n ≤ m := by
  obtain ⟨G, he⟩ := h
  obtain ⟨z, hz⟩ : ∃ z, L true z ≠ L false z := by
    by_contra! h
    exact hl (by ext z; exact (h z).symm)
  let w : Fin n → Z := fun _ => z
  have hc : (word L w).coeff n = (L true z - L false z) ^ n := by
    simp [word, w, lines_coeff]
  by_contra! lt
  have hd : (word L w).natDegree ≤ m := by
    rw [← simulated_word ht G he w]
    exact natDegree_sum_le_of_forall_le _ _ fun y _ =>
      (natDegree_mul_C_le _ _).trans (word_degree K y)
  exact pow_ne_zero n (sub_ne_zero.mpr hz) (hc.symm.trans
    (coeff_eq_zero_of_natDegree_lt (hd.trans_lt lt)))

/-- Real parameters outside [0,1] represent signed rows.
No simulation at those values is assumed. -/
theorem signed_rows (ht : Enough T (max m n)) (G : Channel (Fin m → Y) (Fin n → Z) ℝ)
    (he : G.comp ((K.comp T).iid m) = (L.comp T).iid n) (t : ℝ) (z : Fin n → Z) :
    ∑ y, (∏ i, row K t (y i)) * G y z = ∏ i, row L t (z i) := by
  have h := congrArg (Polynomial.eval t) (simulated_word ht G he z)
  simpa only [eval_finsetSum, eval_mul, eval_C, eval_word] using h

end BinaryMixture

end Rati.Learning.Channel
