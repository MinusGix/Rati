/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MomentAlgebra

/-!
# A test for the smallest possible likelihood cap

If the actual posterior and the product posterior agree through
order r, weight both by the same nonnegative test of degree at most
r−1. They still have the same mass and one-position marginals.
The entropy inequality on the two tilted distributions has no cost
for the size of the test.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r k : ℕ} {E : Type} [Fintype E] {p : Fin n → Law E} {μ : Law E}
    {u v q : (Fin n → E) → ℝ} {α : ℝ}

private theorem log_charge {a b c t : ℝ} (x : 0 < a) (y : 0 ≤ b) (z : 0 < c)
    (h : 0 < t) (e : t * b ≤ c) :
    b * (log (a/c) + log t) ≤ a - b := by
  rcases y.eq_or_lt with k|k
  · rw [← k,zero_mul,sub_zero]
    exact x.le
  have w := log_le_log (mul_pos h k) e
  rw [log_mul h.ne' k.ne'] at w
  have v := log_le_sub_one_of_pos (div_pos x k)
  rw [log_div x.ne' k.ne'] at v
  rw [log_div x.ne' z.ne']
  refine (mul_le_mul_of_nonneg_left (show log a - log c + log t ≤ a/b - 1 by
    linarith only [w,v]) y).trans ?_
  rw [mul_sub,mul_div_cancel₀ _ k.ne',mul_one]

def densitySum (p : Fin n → Law E) (μ : Law E) (x : Fin n → E) :=
  ∑ i, log ((p i).p (x i) / μ.p (x i))

theorem densitySum_eq (p : Fin n → Law E) (μ : Law E) (x : Fin n → E) :
    densitySum p μ x = log ((tensor p).p x / (μ.iid n).p x) := by
  rw [tensor_apply,iid_apply,← Finset.prod_div_distrib,
    log_prod (fun i _ => (div_pos ((p i).pos _) (μ.pos _)).ne')]
  rfl

/-- With a test of full degree r the bound still applies to the
actual posterior. Only the mass of the test needs to match. -/
theorem Agree.weighted (a : Agree r q (tensor p).p.prob) (w : ∀ x, 0 ≤ q x)
    (b : 0 < α) (h : ∀ x, α * q x ≤ (μ.iid n).p x)
    (d : Degree r u) (z : ∀ x, 0 ≤ u x) :
    (∑ x, q x * (u x * densitySum p μ x)) ≤
      (∑ x, q x * u x) * -log α := by
  have g (x : Fin n → E) :
      q x * (u x * densitySum p μ x) + q x * u x * log α ≤
        (tensor p).p x * u x - q x * u x := by
    rw [densitySum_eq]
    have v := log_charge ((tensor p).pos x) (w x) ((μ.iid n).pos x) b (h x)
    linarith only [mul_le_mul_of_nonneg_right v (z x)]
  have t := Finset.sum_le_sum (s := Finset.univ) fun x _ => g x
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← a.degree d] at t
  linarith only [t]

theorem Agree.charge (a : Agree r q (tensor p).p.prob) (w : ∀ x, 0 ≤ q x)
    (b : 0 < α) (h : ∀ x, α * q x ≤ (μ.iid n).p x) (l : k + 1 ≤ r)
    (d : Degree k u) (z : ∀ x, 0 ≤ u x) (m : (tensor p).p.expect u = 1) :
    (tensor p).p.expect (fun x => u x * densitySum p μ x) ≤ -log α := by
  have j : Degree 1 (densitySum p μ) :=
    Degree.sum Finset.univ fun i _ => Degree.letter i (fun y => log ((p i).p y / μ.p y))
  have e := a.degree ((d.mul j).mono l)
  have y := a.degree (d.mono (by omega))
  have t := a.weighted w b h (d.mono (by omega)) z
  rw [e,y] at t
  unfold ProbDist.expect at m ⊢
  rwa [m,one_mul] at t

end Rati.Condensation.Law.Marginal
