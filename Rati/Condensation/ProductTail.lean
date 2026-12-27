/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductLaw

/-!
# A uniform exponential tail for sums of independent bounded scores

The laws need not be identical. A large tilt makes the target
threshold exceed the pointwise bound.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E : Type} [Fintype E] {B t : ℝ}

private theorem quadratic {x : ℝ} (h : x ≤ 1 / 2) : exp x ≤ x + 2 * x ^ 2 + 1 := by
  have a : (1 - x) * exp x ≤ 1 := by
    rw [← le_div_iff₀ (exp_pos _),one_div,← exp_neg]
    linarith only [add_one_le_exp (-x)]
  apply le_of_mul_le_mul_left _ (show 0 < 1 - x by linarith)
  linarith only [a,mul_le_mul_of_nonneg_left h (sq_nonneg x)]

theorem mgf_bound (p : ProbDist E ℝ) (f : E → ℝ) (m : p.expect f = 0)
    (b : ∀ x, |f x| ≤ B) (c : 0 ≤ t) :
    p.expect (fun x => exp (t * f x)) ≤ exp (2 * t ^ 2 * B ^ 2) := by
  rcases le_total (t * B) (1 / 2) with e|e
  · have h (x) : exp (t * f x) ≤ t * f x + 2 * t ^ 2 * B ^ 2 + 1 := by
      have u := quadratic ((mul_le_mul_of_nonneg_left (abs_le.mp (b x)).2 c).trans e)
      have v : f x ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.mp (b x)).1 (abs_le.mp (b x)).2
      linarith only [u,mul_le_mul_of_nonneg_left v (sq_nonneg t)]
    have a := p.expect_mono h
    rw [ProbDist.expect_add,ProbDist.expect_add,ProbDist.expect_const_mul,m,mul_zero,
      zero_add,ProbDist.expect_const,ProbDist.expect_const] at a
    exact a.trans (add_one_le_exp _)
  refine (p.expect_mono (g := fun _ => exp (2 * t ^ 2 * B ^ 2)) fun x =>
    exp_le_exp.mpr ?_).trans_eq (p.expect_const _)
  exact (mul_le_mul_of_nonneg_left (abs_le.mp (b x)).2 c).trans
    (by linarith only [mul_le_mul_of_nonneg_right e (by linarith : 0 ≤ t * B)])

def deviation (B t : ℝ) := (1 + 2 * B ^ 2) * t

theorem tail {n : ℕ} (p : Fin n → Law E) (f : Fin n → E → ℝ)
    (m : ∀ i, (p i).p.expect (f i) = 0) (b : ∀ i x, |f i x| ≤ B)
    (c : 0 ≤ t) (bad : (Fin n → E) → ℝ)
    (h : ∀ x, bad x ≤ 1) (u : ∀ x, 0 < bad x → n * deviation B t ≤ ∑ i, f i (x i)) :
    (tensor p).p.expect bad ≤ exp (-(n * t ^ 2)) := by
  let g := fun i x => exp (t * f i x)
  let k := exp (-(n * t * deviation B t))
  have a (x) : bad x ≤ k * ∏ i, g i (x i) := by
    unfold k g
    rw [← exp_sum,← exp_add,← Finset.mul_sum]
    rcases le_or_gt (bad x) 0 with z|z
    · exact z.trans (exp_pos _).le
    exact (h x).trans (one_le_exp_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_left (u x z) c]))
  refine ((tensor p).p.expect_mono a).trans ?_
  rw [ProbDist.expect_const_mul,tensor_factor]
  have v := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => show 0 ≤ (p i).p.expect (g i) from Finset.sum_nonneg fun x _ =>
      mul_nonneg ((p i).p.nonneg x) (exp_pos _).le)
    (fun i _ => mgf_bound (p i).p (f i) (m i) (b i) c)
  refine (mul_le_mul_of_nonneg_left v (exp_pos _).le).trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← exp_nat_mul,← exp_add]
  unfold deviation
  congr 1
  ring

end Rati.Condensation.Law.Marginal
