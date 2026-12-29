/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TriangularEvidence
import Rati.Learning.Simulation

/-!
# Approximate simulation must preserve binary discrimination

The optimal quadratic decision has payments in an interval of
length four on each state. A uniform error ε therefore loses at
most 8ε across the two states.
-/

noncomputable section
namespace Rati.Learning
open Set Rati.Math.Triangular

variable {A B Θ : Type*} [Fintype A] [Fintype B]

namespace ProbDist

theorem mean_error_le (P : ProbDist A ℝ) (z : A → ℝ) (a : ℝ) :
    (P.expect z - a) ^ 2 ≤ P.expect (fun i => (z i - a) ^ 2) := by
  have hv : 0 ≤ P.expect (fun i => (z i - P.expect z) ^ 2) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (P.nonneg _) (sq_nonneg _)
  rw [P.centered_second] at hv ⊢
  linarith

theorem test_sum (P Q : ProbDist A ℝ) :
    P.expect (fun i => (pairScore P Q i - 1) ^ 2) +
    Q.expect (fun i => (pairScore P Q i - (-1)) ^ 2) = 2 - P.triangular Q := by
  rw [P.centered_second, Q.centered_second, (test_mean P Q).1, (test_mean P Q).2]
  linarith only [test_second P Q]

theorem test_range (P Q : ProbDist A ℝ) (i : A) :
    (pairScore P Q i - 1) ^ 2 ≤ 4 ∧ (pairScore P Q i - (-1)) ^ 2 ≤ 4 := by
  have h : pairScore P Q i ∈ Icc (-1 : ℝ) 1 := vote_mem (P.nonneg i) (Q.nonneg i)
  constructor <;> nlinarith only [h.1, h.2]

theorem quadratic_transfer (P Q : ProbDist A ℝ) (G : A → ProbDist B ℝ) (z : B → ℝ) :
    2 - P.triangular Q ≤
      (P.bind G).expect (fun j => (z j - 1) ^ 2) +
      (Q.bind G).expect (fun j => (z j - (-1)) ^ 2) := by
  rw [expect_bind, expect_bind]
  have h := P.triangular_variance Q 1 (-1) (fun i => (G i).expect z)
  refine le_trans (by linarith only [h] : 2 - P.triangular Q ≤
    P.expect (fun i => ((G i).expect z - 1) ^ 2) +
      Q.expect (fun i => ((G i).expect z - (-1)) ^ 2)) ?_
  exact add_le_add (P.expect_mono fun i => (G i).mean_error_le _ _)
    (Q.expect_mono fun i => (G i).mean_error_le _ _)

end ProbDist

open ProbDist

theorem Channel.Simulates.triangular {K : Channel Θ A ℝ} {L : Channel Θ B ℝ} {ε : ℝ}
    (h : K.Simulates L ε) (x y : Θ) :
    (L x).triangular (L y) ≤ (K x).triangular (K y) + 8 * ε := by
  obtain ⟨G, he⟩ := h
  let z := pairScore (L x) (L y)
  have hb (w) (a : ℝ) (h : ∀ j, (z j - a) ^ 2 ≤ 4) :
      (G.comp K w).expect (fun j => (z j - a) ^ 2) ≤
        (L w).expect (fun j => (z j - a) ^ 2) + 4 * ε := by
    have hh := abs_expect_sub_le_tvDist_of_bounds (L w) (G.comp K w)
      (fun j => (z j - a) ^ 2) (fun _ => sq_nonneg _) h
    linarith only [(abs_le.mp hh).1, he w]
  have ht : 2 - (K x).triangular (K y) ≤
      (G.comp K x).expect (fun j => (z j - 1) ^ 2) +
        (G.comp K y).expect (fun j => (z j - (-1)) ^ 2) :=
    quadratic_transfer _ _ G.kernel z
  have hh := ht.trans (add_le_add (hb x 1 (fun j => (test_range _ _ j).1))
    (hb y (-1) (fun j => (test_range _ _ j).2)))
  unfold z at hh
  linarith only [hh, test_sum (L x) (L y)]

theorem Channel.Simulates.counts {K : Channel Θ A ℝ} {L : Channel Θ B ℝ}
    {ε : ℝ} {m n : ℕ} (h : (K.iid m).Simulates (L.iid n) ε) (x y : Θ) :
    (n * (L x).triangular (L y)) / (1 + n * (L x).triangular (L y) / 2) ≤
      m * (K x).triangular (K y) + 8 * ε :=
  (triangular_iid_lower _ _ _).trans ((h.triangular x y).trans
    (add_le_add_left (triangular_iid _ _ _) _))

end Rati.Learning
