/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.TriangularProduct
import Rati.Learning.IndependentProduct
import Rati.Learning.TwoPointLoss

/-! # Subadditivity of triangular discrimination for independent data

The bound applies without any common-support hypothesis. It gives
direct lower bounds on overlap and on average squared error under
a two-point prior.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Rati.Math.Triangular

variable {A B I : Type*} [Fintype A] [Fintype B]

def triangular (p q : ProbDist A ℝ) := ∑ a, term (p a) (q a)

theorem triangular_prod (p q : ProbDist A ℝ) (u v : ProbDist B ℝ) :
    triangular (p.prod u) (q.prod v) ≤ triangular p q + triangular u v := by
  rw [triangular, Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum fun b _ =>
    term_product (p.nonneg a) (q.nonneg a) (u.nonneg b) (v.nonneg b))) ?_
  simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, sum_eq_one, sub_self, zero_mul, add_zero]
  unfold triangular
  linarith

theorem triangular_variance (p q : ProbDist A ℝ) (a b : ℝ) (z : A → ℝ) :
    (2 - triangular p q) * (a-b)^2 / 4 ≤
      p.expect (fun w => (z w - a)^2) + q.expect (fun w => (z w - b)^2) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun w _ =>
    two_value (p.nonneg w) (q.nonneg w) a b (z w)
  rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_eq_one, sum_eq_one, one_add_one_eq_two, Finset.sum_add_distrib] at h
  exact h

/-- A sharp half-overlap test for a pair of distributions. -/
theorem half_overlap_of_triangular {P Q : ProbDist A ℝ} (hd : triangular P Q ≤ 1 / 2) :
    1 / 2 ≤ 1 - tvDist P Q := by
  have hu (i) : |P i - Q i| ≤ term (P i) (Q i) + (P i + Q i) / 4 := by
    have h₁ := cost_lower (P.nonneg i) (Q.nonneg i) (1 / 2)
    have h₂ := cost_lower (P.nonneg i) (Q.nonneg i) (-(1 / 2))
    unfold cost at h₁ h₂
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    P.sum_eq_one, Q.sum_eq_one] at ht
  unfold triangular at hd
  change 1 / 2 ≤ 1 - 1 / 2 * ∑ i, |P i - Q i|
  linarith only [ht, hd]

theorem triangular_overlap (p q : ProbDist A ℝ) :
    (2 - triangular p q) / 4 ≤ 1 - tvDist p q := by
  rw [← sum_min_eq_one_sub_tvDist, triangular]
  have h (w : A) : (p w + q w - term (p w) (q w)) / 4 ≤ min (p w) (q w) := by
    apply le_min
    · simpa using two_value (p.nonneg w) (q.nonneg w) 1 0 0
    simpa using two_value (p.nonneg w) (q.nonneg w) 1 0 1
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_eq_one,
    sum_eq_one, one_add_one_eq_two] at hu
  exact hu

theorem triangular_reindex (p q : ProbDist A ℝ) (u v : ProbDist B ℝ) (e : B ≃ A)
    (hp : ∀ w, p (e w) = u w) (hq : ∀ w, q (e w) = v w) :
    triangular p q = triangular u v := by
  rw [triangular, ← e.sum_comp]
  simp only [hp, hq, triangular]

private theorem triangular_fin {n : ℕ} {Y : Fin n → Type*} [∀ i, Fintype (Y i)]
    (p q : ∀ i, ProbDist (Y i) ℝ) :
    triangular (pi p) (pi q) ≤ ∑ i, triangular (p i) (q i) := by
  induction n with
  | zero => simp [triangular, term_self]
  | succ n ih =>
    let e := Fin.consEquiv Y
    let p' := fun i : Fin n => p i.succ
    let q' := fun i : Fin n => q i.succ
    have he (r : ∀ i, ProbDist (Y i) ℝ) (w) :
        pi r (e w) = (r 0).prod (pi fun i : Fin n => r i.succ) w := by
      rw [pi_apply, Fin.prod_univ_succ]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, prod_apply, pi_apply]
    rw [triangular_reindex _ _ _ _ e (he p) (he q), Fin.sum_univ_succ]
    exact (triangular_prod _ _ _ _).trans (add_le_add le_rfl (ih p' q'))

variable [Fintype I] [DecidableEq I] {Y : I → Type*} [∀ i, Fintype (Y i)]

theorem triangular_pi (p q : ∀ i, ProbDist (Y i) ℝ) :
    triangular (pi p) (pi q) ≤ ∑ i, triangular (p i) (q i) := by
  let e := (Fintype.equivFin I).symm
  let E := Equiv.piCongrLeft Y e
  have he (r : ∀ i, ProbDist (Y i) ℝ) (w) :
      pi r (E w) = pi (fun i => r (e i)) w := by
    rw [pi_apply, ← e.prod_comp]
    simp only [E, Equiv.piCongrLeft_apply_apply, pi_apply]
  rw [triangular_reindex _ _ _ _ E (he p) (he q), ← e.sum_comp]
  exact triangular_fin (fun i => p (e i)) (fun i => q (e i))

omit [Fintype I] [DecidableEq I] in
theorem triangular_iid (p q : ProbDist A ℝ) (n : ℕ) :
    triangular (p.iid n) (q.iid n) ≤ n * triangular p q := by
  simpa only [iid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    triangular_fin (Y := fun _ : Fin n => A) (fun _ => p) (fun _ => q)

end Rati.Learning.ProbDist
