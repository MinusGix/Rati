/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TriangularScore
import Rati.Learning.TriangularAffinity
import Rati.Learning.ProductError

/-!
# How much of an additive discrimination budget survives the product?

The optimal quadratic test on a single observation has two
opposite means. Keeping its variance separate from its second
moment makes these tests compositional under independent sampling.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Rati.Math.Triangular Set Real

variable {A : Type*} [Fintype A] {P Q : ProbDist A ℝ} {D : ℝ}

/-- A score testifying to an amount D of information in a pair.
The variance budget and both means add across independent data. -/
structure Evidence (P Q : ProbDist A ℝ) (D : ℝ) (z : A → ℝ) : Prop where
  left : P.expect z = D / 2
  right : Q.expect z = -(D / 2)
  variance : P.expect (fun i => (z i - P.expect z) ^ 2) +
    Q.expect (fun i => (z i - Q.expect z) ^ 2) ≤ D

def pairScore (P Q : ProbDist A ℝ) (i : A) := vote (P i) (Q i)

theorem test_mean (P Q : ProbDist A ℝ) :
    P.expect (pairScore P Q) = P.triangular Q / 2 ∧
    Q.expect (pairScore P Q) = -(P.triangular Q / 2) := by
  have he (i) : (P i - Q i) * pairScore P Q i = term (P i) (Q i) := by
    rw [pairScore, vote, term, ← mul_div_assoc, sq]
  have hs (i) : (P i + Q i) * pairScore P Q i = P i - Q i :=
    vote_balance (P.nonneg i) (Q.nonneg i)
  have h₁ : P.expect (pairScore P Q) - Q.expect (pairScore P Q) = P.triangular Q := by
    simp only [expect, ← Finset.sum_sub_distrib, ← sub_mul, he, triangular]
  have h₂ : P.expect (pairScore P Q) + Q.expect (pairScore P Q) = 0 := by
    simp only [expect, ← Finset.sum_add_distrib, ← add_mul, hs, Finset.sum_sub_distrib,
      sum_eq_one, sub_self]
  constructor <;> linarith

theorem test_second (P Q : ProbDist A ℝ) :
    P.expect (fun i => pairScore P Q i ^ 2) + Q.expect (fun i => pairScore P Q i ^ 2) =
      P.triangular Q := by
  rw [expect, expect, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← add_mul]
    exact (vote_square (P.nonneg i) (Q.nonneg i)).symm

theorem test_evidence (P Q : ProbDist A ℝ) :
    Evidence P Q (P.triangular Q) (pairScore P Q) := by
  obtain ⟨l, r⟩ := test_mean P Q
  refine ⟨l, r, ?_⟩
  rw [centered_second, centered_second, l, r, sub_self, sub_self]
  linarith only [test_second P Q, sq_nonneg (P.triangular Q)]

/-- Optimize the scaling of the additive score. -/
theorem Evidence.lower {z : A → ℝ} (h : Evidence P Q D z) (hd : 0 ≤ D) :
    D / (1 + D / 2) ≤ P.triangular Q := by
  have hv := h.variance
  rw [centered_second, centered_second, h.left, h.right, sub_self, sub_self] at hv
  have h₁ := P.triangular_score Q z (1 / (1 + D / 2))
  rw [h.left, h.right] at h₁
  have hp : 0 < 1 + D / 2 := by positivity
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_right _ hp
  field_simp at h₁
  linarith only [hv, h₁]

variable {I : Type*} [Fintype I] [DecidableEq I] {Y : I → Type*} [∀ i, Fintype (Y i)]

theorem Evidence.pi {p q : ∀ i, ProbDist (Y i) ℝ} {d : I → ℝ} {z : ∀ i, Y i → ℝ}
    (h : ∀ i, Evidence (p i) (q i) (d i) (z i)) :
    Evidence (ProbDist.pi p) (ProbDist.pi q) (∑ i, d i) (fun w => ∑ i, z i (w i)) := by
  constructor
  · simp only [expect_pi_sum, fun i => (h i).left, Finset.sum_div]
  · simp only [expect_pi_sum, fun i => (h i).right, Finset.sum_div, Finset.sum_neg_distrib]
  rw [variance_pi_sum, variance_pi_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (h i).variance

theorem Evidence.iid {z : A → ℝ} (h : Evidence P Q D z) (n : ℕ) :
    Evidence (P.iid n) (Q.iid n) (n * D) (fun w => ∑ i, z (w i)) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ProbDist.iid] using Evidence.pi (Y := fun _ : Fin n => A) (fun _ => h)

theorem triangular_iid_lower (P Q : ProbDist A ℝ) (n : ℕ) :
    (n * P.triangular Q) / (1 + n * P.triangular Q / 2) ≤
      (P.iid n).triangular (Q.iid n) :=
  ((test_evidence P Q).iid n).lower (mul_nonneg (Nat.cast_nonneg _) (triangular_nonneg _ _))

theorem triangular_pi_lower (p q : ∀ i, ProbDist (Y i) ℝ) :
    let d := ∑ i, (p i).triangular (q i)
    d / (1 + d / 2) ≤ (pi p).triangular (pi q) :=
  (Evidence.pi (fun i => test_evidence (p i) (q i))).lower
    (Finset.sum_nonneg fun _ _ => triangular_nonneg _ _)

end Rati.Learning.ProbDist
