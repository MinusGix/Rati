/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramCharge
import Rati.Condensation.IsolatedLabel
import Rati.Learning.ProductError

/-!
# An absolute bound on the fluctuations of a log price

The source can put arbitrarily little mass on some atoms.
The elementary bound p log² p ≤ 1 controls the second
moment without a minimum probability assumption.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E X B : Type} [Fintype E] (μ : Law E)

theorem atom_square {p : ℝ} (h : p ∈ Ioc (0 : ℝ) 1) : p * (-log p)^2 ≤ 1 := by
  have u := sqrt_pos.mpr h.1
  have a := log_le_sub_one_of_pos (show 0 < (2 * √p)⁻¹ by positivity)
  rw [log_inv,log_mul two_ne_zero u.ne',log_sqrt h.1.le] at a
  have b : √p * (-log p) ≤ 1 := by
    have l : -log p ≤ 2 * (2 * √p)⁻¹ := by
      linarith only [a,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left l u.le).trans_eq ?_
    field_simp
  have s := pow_le_pow_left₀ (mul_nonneg u.le (neg_nonneg.mpr (log_nonpos h.1.le h.2))) b 2
  rwa [mul_pow,sq_sqrt h.1.le,one_pow] at s

theorem mass_bound (x : E → X) (a : E) : μ.mass x (x a) ≤ 1 := by
  refine le_trans ?_ μ.p.sum_eq_one.le
  apply Finset.sum_le_sum
  intro b _
  split <;> simp [μ.p.nonneg]

theorem surprise_bounds (x : E → X) (a : E) :
    surprise μ x a ∈ Icc 0 (-log (μ.p a)) :=
  ⟨neg_nonneg.mpr (log_nonpos (μ.mass_pos _ _).le (mass_bound μ x a)),
    neg_le_neg (log_le_log (μ.pos a) (μ.atom_le_mass x a))⟩

theorem charge_bounds (x : E → X) (s : E → B) (a : E) :
    μ.charge x s a ∈ Icc 0 (-log (μ.p a)) := by
  let y b := (x b,s b)
  have h : μ.mass y (y a) ≤ μ.mass s (s a) := by
    unfold mass
    exact Finset.sum_le_sum fun b _ => by
      by_cases e : y b = y a
      · simp [e,show s b = s a from congrArg Prod.snd e]
      simp only [ite_eq_right e]
      split <;> simp [μ.p.nonneg]
  refine ⟨sub_nonneg.mpr (log_le_log (μ.mass_pos _ _) h),?_⟩
  have l := log_nonpos (μ.mass_pos s a).le (mass_bound μ s a)
  have b : -log (μ.mass (fun t => (x t,s t)) (x a,s a)) ≤ -log (μ.p a) :=
    (surprise_bounds μ y a).2
  rw [charge]
  linarith only [l,b]

/-- Positive part of the total charge above its mean. -/
def over (f : E → ℝ) (n : ℕ) (v : Fin n → E) :=
  max ((∑ i, f (v i)) - n * μ.p.expect f) 0

theorem deviation (f : E → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, |f a| ≤ c * (-log (μ.p a))) (n : ℕ) :
    (μ.iid n).p.expect (over μ f n) ≤ c * √(n * (Fintype.card E:ℝ)) / 2 := by
  have sq : μ.p.expect (fun a => f a ^ 2) ≤ Fintype.card E * c^2 := by
    rw [expect,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro a _
    have k := pow_le_pow_left₀ (abs_nonneg _) (h a) 2
    rw [sq_abs,mul_pow] at k
    refine (mul_le_mul_of_nonneg_left k (μ.p.nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (sq_nonneg _) (atom_square ⟨μ.pos _,μ.p.le_one _⟩)
  let P := (μ.iid n).p
  let g (v : Fin n → E) := ∑ i, f (v i)
  have var : P.expect (fun v => (g v - P.expect g)^2) ≤ n * (Fintype.card E * c^2) :=
    (variance_iid_sum μ.p f n).trans (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg _))
  have a := (P.expect_abs_le_sqrt (fun v => g v - P.expect g)).trans (sqrt_le_sqrt var)
  rw [← mul_assoc,sqrt_mul (by positivity),sqrt_sq hc] at a
  have e : over μ f n = fun v => ((g v - P.expect g) + |g v - P.expect g|)/2 := by
    funext v
    rw [show P.expect g = n * μ.p.expect f from μ.iid_expect_sum n f]
    change max (g v - _) 0 = _
    rcases le_total 0 (g v - n * μ.p.expect f) with l|l
    · rw [max_eq_left l,abs_of_nonneg l]
      ring
    rw [max_eq_right l,abs_of_nonpos l]
    ring
  change P.expect _ ≤ _
  rw [e,div_eq_mul_inv]
  simp only [div_eq_mul_inv,expect_mul_const,expect_add,expect_sub,expect_const,sub_self,zero_add]
  linarith only [a]

end Rati.Condensation.TwoReader.Histogram
