/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PeakSum
import Rati.Condensation.PairMoment

/-!
# Singleton moments force a logarithmic surprise correction

The posterior has the right mean for the sum of log likelihoods.
Its pointwise cap then makes its mass pay for the probability of
a bounded interval at the mean under the ideal product.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r : ℕ} {E : Type} [Fintype E] {μ : Law E} {p : Fin n → Law E}
    {q : ProbDist (Fin n → E) ℝ} {A D a V I α : ℝ}

theorem centered_log_eq (p : Fin n → Law E) (μ : Law E) (I : ℝ) (x : Fin n → E) :
    linearScore (centeredLog p μ I) x = log ((tensor p).p x / (μ.iid n).p x) - n * I := by
  rw [← densitySum_eq]
  simp [linearScore,centeredLog,densitySum,Finset.sum_sub_distrib]

private theorem tilt_cap {q u v m : ℝ} (b : 0 ≤ α) (g : 0 ≤ q) (h : α * q ≤ u)
    (y : 0 < v) (l : 0 < u) :
    α * exp m * (q * (1 + (log (v / u) - m))) ≤ v * kernel (log (v / u) - m) := by
  let w := log (v / u) - m
  have e : v * exp (-w) = u * exp m := by
    unfold w
    rw [neg_sub,exp_sub,exp_log (div_pos y l)]
    field_simp
  change α * exp m * (q * (1 + w)) ≤ v * kernel w
  calc
    _ = α * q * exp m * (1 + w) := by ring
    _ ≤ u * exp m * max (1 + w) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (mul_nonneg (mul_nonneg b g) (exp_pos m).le)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (exp_pos m).le)
        (le_max_right _ _))
    _ = _ := by rw [← e,kernel]; ring

private theorem tilt_mean {F : Type} [Fintype F] (P : Law F) (Q : ProbDist F ℝ)
    (w : F → ℝ) (k : Q.expect w = 0) (d : ℝ)
    (h : ∀ x, d * (Q x * (1 + w x)) ≤ P.p x * kernel (w x)) :
    d ≤ P.p.expect (fun x => kernel (w x)) := by
  have l : Q.expect (fun x => 1 + w x) = 1 := by
    rw [ProbDist.expect_add,ProbDist.expect_const,k,add_zero]
  have y := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [← Finset.mul_sum] at y
  change d * Q.expect (fun x => 1 + w x) ≤ _ at y
  rwa [l,mul_one] at y

theorem Agree.tilt (j : Agree r q.prob (tensor p).p.prob) (k : 1 ≤ r)
    (u : 0 < α) (h : ∀ x, α * q x ≤ (μ.iid n).p x)
    (m : ∀ i, (p i).p.expect (centeredLog p μ I i) = 0) :
    α * exp (n * I) ≤
      (tensor p).p.expect (fun x => kernel (linearScore (centeredLog p μ I) x)) := by
  refine tilt_mean (tensor p) q _ (j.linear_zero k m) _ fun x => ?_
  rw [centered_log_eq]
  exact tilt_cap u.le (q.nonneg x) (h x) ((tensor p).pos x) ((μ.iid n).pos x)

theorem Agree.logarithmic (j : Agree r q.prob (tensor p).p.prob) (k : 1 ≤ r) (t : 0 < n)
    (u : 0 < α) (h : ∀ x, α * q x ≤ (μ.iid n).p x)
    (b : ∀ i, Peak (p i) (centeredLog p μ I i) A D a V) (d : 0 < A) (e : 0 < a) :
    n * I + log n / 2 - log (peakFactor A D a V) ≤ -log α := by
  have w := (mul_le_mul_of_nonneg_left (j.tilt k u h fun i => (b i).mean)
    (sqrt_nonneg _)).trans (peak_small b d e t)
  have l : (0:ℝ) < n := Nat.cast_pos.mpr t
  have y := log_le_log (mul_pos (sqrt_pos.mpr l) (mul_pos u (exp_pos _))) w
  rw [log_mul (sqrt_pos.mpr l).ne' (by positivity),log_sqrt l.le,
    log_mul u.ne' (exp_pos _).ne',log_exp] at y
  linarith only [y]

end Rati.Condensation.Law.Marginal
