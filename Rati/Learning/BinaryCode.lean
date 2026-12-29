/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CodingAffinity
import Rati.Learning.BinaryFeedback

/-!
# Sending a finite label over arbitrary independent binary-input links

An explicit bound on maximal error in terms of the product of average
affinities. A coarser exponential bound uses only total strength.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Real Coding

variable {Y I : Type*} [Fintype Y] {N : ℕ} (K : Fin N → Channel Bool Y ℝ)

def sendWord (v : Fin N → Bool) : ProbDist (Fin N → Y) ℝ :=
  ProbDist.pi fun i => K i (v i)

theorem transmit_feedback (v : Fin N → Bool) : Feedback K (sendWord K v) := by
  simpa only [ProbDist.dirac_bind, sendWord] using
    independent_feedback K (fun i => ProbDist.dirac (v i))

private theorem gap_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y) ^ 2 / (2 * (x + y)) ≤ (√x - √y) ^ 2 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · rw [← h, mul_zero, div_zero]
    exact sq_nonneg _
  rw [div_le_iff₀ (by positivity)]
  have h₁ : x - y = (√x - √y) * (√x + √y) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have h₂ : (√x + √y)^2 ≤ 2 * (x + y) := by
    nlinarith only [sq_nonneg (√x - √y), Real.sq_sqrt hx, Real.sq_sqrt hy]
  rw [h₁, mul_pow]
  exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

theorem strength_affinity (L : Channel Bool Y ℝ) :
    strength L ≤ 2 - 2 * bhattacharyya (L true) (L false) := by
  rw [strength_formula, ← sum_sq_sqrt_sub_eq]
  exact Finset.sum_le_sum fun y _ => gap_bound ((L true).nonneg y) ((L false).nonneg y)

/-- Average affinity to a fixed input word under independent fair bits. -/
def meanAffinity :=
  ∏ i, (1 + bhattacharyya (K i true) (K i false)) / 2

theorem average_word (v : Fin N → Bool) :
    (ProbDist.pi fun _ : Fin N => (ProbDist.uniform : ProbDist Bool ℝ)).expect
      (fun u => bhattacharyya (sendWord K u) (sendWord K v)) = meanAffinity K := by
  simp only [sendWord, product_affinity]
  rw [ProbDist.expect_pi_prod _ (fun i b => bhattacharyya (K i b) (K i (v i)))]
  apply Finset.prod_congr rfl
  intro i _
  unfold ProbDist.expect
  rw [Fintype.sum_bool]
  cases v i <;> simp only [ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat,
    affinity_self, affinity_symm (K i false) (K i true)] <;> ring

theorem meanAffinity_bound : meanAffinity K ≤ exp (-total K / 4) := by
  rw [total, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  unfold meanAffinity
  refine Finset.prod_le_prod₀ ?_ fun i _ => ?_
  · intro i _
    have := bhattacharyya_nonneg (K i true) (K i false)
    positivity
  exact le_trans (by linarith only [strength_affinity (K i)]) (Real.add_one_le_exp _)

variable [Fintype I] [Nonempty I]

theorem transmit_label :
    ∃ (c : I → Fin N → Bool) (d : (Fin N → Y) → I), ∀ i,
      (sendWord K (c i)).chance (fun w => d w ≠ i) ≤
        (Fintype.card I - 1 : ℝ) * meanAffinity K :=
  Coding.code (sendWord K) _ fun v => (average_word K v).le

theorem transmit_bound :
    ∃ (c : I → Fin N → Bool) (d : (Fin N → Y) → I), ∀ i,
      (sendWord K (c i)).chance (fun w => d w ≠ i) ≤
        (Fintype.card I - 1 : ℝ) * exp (-total K / 4) := by
  obtain ⟨c, d, h⟩ := transmit_label (I := I) K
  have hp : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  exact ⟨c, d, fun i => (h i).trans
    (mul_le_mul_of_nonneg_left (meanAffinity_bound K) (sub_nonneg.mpr hp))⟩

end Rati.Learning.BinaryLink
