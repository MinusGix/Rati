/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductScores
import Rati.Condensation.ProductTail

/-!
# Even moments of a sum under limited independence

A pointwise density cap transfers product exponential estimates
to shifts in a conditional mean. No concentration hypothesis is
needed on the tilted distribution.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E : Type} [Fintype E] {n r k : ℕ} {p : Fin n → Law E}
    {P Q : ProbDist (Fin n → E) ℝ} {f : Fin n → E → ℝ} {α t ε : ℝ}

omit [Fintype E] in
theorem Degree.power {u : (Fin n → E) → ℝ} (g : Degree 1 u) (k : ℕ) :
    Degree k (fun x => u x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact .const _
  | succ k ih => simp only [pow_succ]; exact ih.mul g

theorem product_exp (h : ∀ i, (p i).p.expect (f i) = 0)
    (b : ∀ i x, |f i x| ≤ 1) (c : 0 ≤ t) :
    (tensor p).p.expect (fun x => exp (t * linearScore f x)) ≤ exp (n * (2 * t ^ 2)) := by
  let g := fun i x => exp (t * f i x)
  have j (x) : exp (t * linearScore f x) = ∏ i, g i (x i) := by
    rw [linearScore,Finset.mul_sum,exp_sum]
  simp only [j,tensor_factor]
  have v := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => show 0 ≤ (p i).p.expect (g i) from Finset.sum_nonneg fun x _ =>
      mul_nonneg ((p i).p.nonneg x) (exp_pos _).le)
    (fun i _ => mgf_bound (p i).p (f i) (h i) (b i) c)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_pow,mul_one,
    exp_nat_mul] using v

private theorem power_exp (e : Even k) (l : k ≤ r) (v : 0 < (r : ℝ)) (x : ℝ) :
    (x / r)^k ≤ exp x + exp (-x) := by
  rw [← e.pow_abs,abs_div,abs_of_pos v]
  refine le_trans ?_ (show exp |x| ≤ exp x + exp (-x) from by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (exp_pos _).le)
  have a := pow_le_pow_left₀ (by positivity : 0 ≤ |x| / r)
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) k
  rw [← exp_nat_mul] at a
  exact a.trans (exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l)
    (div_nonneg (abs_nonneg _) v.le)).trans_eq (mul_div_cancel₀ _ v.ne')))

/-- Even moments of a centered sum, at any nonnegative tilt. -/
theorem product_moment {w : Fin n → E → ℝ}
    (h : ∀ i, (p i).p.expect (w i) = 0) (b : ∀ i x, |w i x| ≤ 1)
    (e : Even k) (l : k ≤ r) (v : 0 < (r : ℝ)) (c : 0 ≤ t) :
    (tensor p).p.expect (fun x => (t / r * linearScore w x)^k) ≤
      2 * exp (n * (2 * t^2)) := by
  have u₁ := (tensor p).p.expect_mono (fun x => power_exp e l v (t * linearScore w x))
  rw [ProbDist.expect_add] at u₁
  simp only [mul_div_right_comm] at u₁
  have m := product_exp (p := p) (f := fun i a => -w i a)
    (by intro i; simp only [ProbDist.expect,mul_neg,Finset.sum_neg_distrib]
        exact neg_eq_zero.mpr (h i))
    (fun i x => by rw [abs_neg]; exact b _ _) c
  have neg (x) : linearScore (fun i a => -w i a) x = -linearScore w x := Finset.sum_neg_distrib _
  simp only [neg,mul_neg] at m
  rw [two_mul]
  exact u₁.trans (add_le_add (product_exp (p := p) (f := w) h b c) m)

theorem even_mean (p : ProbDist E ℝ) (g : E → ℝ) (e : Even k) :
    (p.expect g)^k ≤ p.expect (fun x => g x ^ k) := by
  by_cases l : k = 0
  · simp [l,ProbDist.expect_const]
  by_cases v : p.expect g = 0
  · rw [v,zero_pow l]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg _) (e.pow_nonneg _)
  have h (a : ℝ) : 1 + k * (a - 1) ≤ a ^ k := by
    rcases le_total (-2) (a - 1) with b|b
    · simpa only [add_sub_cancel] using one_add_mul_le_pow b k
    have t : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr l
    exact le_trans (by linarith only [t,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg k)])
      (e.pow_nonneg _)
  have y := p.expect_mono (fun x => h ((p.expect g)⁻¹ * g x))
  simp only [ProbDist.expect_add,ProbDist.expect_const,ProbDist.expect_const_mul,
    ProbDist.expect_sub,inv_mul_cancel₀ v,sub_self,mul_zero,add_zero,mul_pow,inv_pow] at y
  exact (one_le_inv_mul₀ ((e.pow_nonneg _).lt_of_ne (Ne.symm (pow_ne_zero k v)))).mp y

variable {G : Type} [Fintype G] {ρ : Law G} {y : G → Fin n → E}

theorem tilt_moment (z : Agree r P.prob ((ρ.iid n).mass (fun v i => y (v i) i)))
    (a : ∀ x, α * Q x ≤ P x) (u : 0 < α) (v : 0 < (r : ℝ))
    (h : ∀ i, ρ.p.expect (fun w => f i (y w i)) = 0) (b : ∀ i x, |f i x| ≤ 1)
    (e : Even k) (l : k ≤ r) (c : 0 ≤ t) :
    α * (t / r * Q.expect (linearScore f))^k ≤ 2 * exp (n * (2 * t^2)) := by
  let g := fun x => t / r * linearScore f x
  have j := even_mean Q g e
  rw [← ProbDist.expect_const_mul]
  refine (mul_le_mul_of_nonneg_left j u.le).trans ?_
  have q : α * Q.expect (fun x => g x ^ k) ≤ P.expect (fun x => g x ^ k) := by
    rw [ProbDist.expect,ProbDist.expect,Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (a x) (e.pow_nonneg _)
  have d := z.degree ((((linear_degree f).scale (t/r)).power k).mono l)
  let w := fun i a => f i (y a i)
  let p := fun _ : Fin n => ρ
  have b' (i x) : |w i x| ≤ 1 := b _ _
  have u' : P.expect (fun x => g x ^ k) =
      (tensor p).p.expect (fun x => (t / r * linearScore w x)^k) :=
    d.trans (ρ.iid n |>.group_on (fun x i => y (x i) i) Finset.univ
      (fun _ => Finset.mem_univ _) (fun x => g x ^ k))
  exact (q.trans_eq u').trans (product_moment (p := p) h b' e l v c)

end Rati.Condensation.Law.Marginal
