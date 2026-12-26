/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteSample

/-!
# Exponential bounds for averages of independent draws

The second moment need only be bounded on the population. In particular
it may shrink with the error of a proposed decision.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E : Type} [Fintype E] (μ : Law E) (N : ℕ) [NeZero N]

theorem exponential_tail (f : E → ℝ) {θ m : ℝ} (ht : 0 ≤ θ)
    (bound : μ.p.expect (fun w => exp (θ * f w)) ≤ exp m) (r : ℝ) :
    (μ.iid N).chance (fun w => r ≤ (empirical w).expect f) ≤ exp (N * (m - θ*r)) := by
  have pos := exp_pos (N * (θ*r))
  apply le_of_mul_le_mul_right _ pos
  rw [← exp_add,show (N : ℝ) * (m - θ*r) + N * (θ*r) = N*m by ring,exp_nat_mul m N,
    chance,← ProbDist.expect_mul_const]
  let g (w : E) := exp (θ * f w)
  have h := μ.iid_factor N (fun _ => g)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  have h0 : 0 ≤ μ.p.expect g := by
    rw [← μ.p.expect_const 0]
    exact μ.p.expect_mono fun _ => (exp_pos _).le
  refine le_trans ?_ (h.trans_le (pow_le_pow_left₀ h0 bound N))
  apply ProbDist.expect_mono
  intro w
  dsimp only [g]
  rw [← exp_sum,← Finset.mul_sum]
  split
  · rename_i good
    rw [one_mul,exp_le_exp]
    rw [empirical_expect,← div_eq_inv_mul,
      le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos N) : (0 : ℝ) < N)] at good
    linarith only [mul_le_mul_of_nonneg_left good ht]
  rw [zero_mul]
  exact (exp_pos _).le

/-- Quadratic control of the exponential moment for small tilts. -/
theorem moment (f : E → ℝ) {θ u v : ℝ} (ht : 0 ≤ θ)
    (small : ∀ w, |θ * f w| ≤ 1)
    (first : μ.p.expect f ≤ u) (second : μ.p.expect (fun w => f w ^ 2) ≤ v) :
    μ.p.expect (fun w => exp (θ * f w)) ≤ exp (θ*u + θ^2*v) := by
  calc
    _ ≤ μ.p.expect (fun w => (θ*f w + θ^2 * f w^2) + 1) := by
      apply ProbDist.expect_mono
      intro w
      have h := (abs_le.mp (abs_exp_sub_one_sub_id_le (small w))).2
      rw [mul_pow] at h
      linarith only [h]
    _ ≤ θ*u + θ^2*v + 1 := by
      simp only [ProbDist.expect_add,ProbDist.expect_const,ProbDist.expect_const_mul]
      exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left first ht)
        (mul_le_mul_of_nonneg_left second (sq_nonneg _))) _
    _ ≤ _ := add_one_le_exp _

theorem mean_unit (p : ProbDist E ℝ) {f : E → ℝ} (h : ∀ w, |f w| ≤ 1) :
    |p.expect f| ≤ 1 := by
  rw [abs_le]
  constructor
  · rw [← p.expect_const (-1)]
    exact p.expect_mono fun w => (abs_le.mp (h w)).1
  rw [← p.expect_const 1]
  exact p.expect_mono fun w => (abs_le.mp (h w)).2

theorem mean_upper {f : E → ℝ} (h : ∀ w, |f w| ≤ 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (μ.iid N).chance (fun w => r ≤ (empirical w).expect f - μ.p.expect f) ≤
      exp (-N * r^2 / 4) := by
  let m := μ.p.expect f
  let g (w : E) := f w - m
  have second : μ.p.expect (fun w => g w ^ 2) ≤ 1 := by
    have first : μ.p.expect (fun w => f w ^ 2) ≤ 1 := by
      rw [← μ.p.expect_const 1]
      exact μ.p.expect_mono fun w => by
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h w) 2
    simp only [g,sub_sq,ProbDist.expect_add,ProbDist.expect_sub,ProbDist.expect_mul_const,
      ProbDist.expect_const_mul,ProbDist.expect_const]
    unfold m
    linarith only [first,sq_nonneg (μ.p.expect f)]
  have ht : 0 ≤ r/2 := div_nonneg hr.1 (by norm_num)
  have mg := μ.moment g ht (fun w => by
    rw [abs_mul,abs_of_nonneg ht]
    have le : |g w| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (h w) (mean_unit μ.p h)).trans (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left le ht,hr.2])
    (show μ.p.expect g ≤ 0 by simp [g,m,ProbDist.expect_sub]) second
  have b := μ.exponential_tail N g ht mg r
  simp only [g,m,ProbDist.expect_sub,ProbDist.expect_const] at b
  convert b using 2
  ring

theorem mean_tail {f : E → ℝ} (h : ∀ w, |f w| ≤ 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (μ.iid N).chance (fun w => r ≤ |(empirical w).expect f - μ.p.expect f|) ≤
      2 * exp (-N * r^2 / 4) := by
  have l := μ.mean_upper N (f := fun v => -1 * f v) (fun w => by simpa using h w) hr
  simp only [ProbDist.expect_const_mul] at l
  rw [two_mul]
  refine le_trans ?_ (add_le_add (μ.mean_upper N h hr) l)
  refine le_trans ?_ ((μ.iid N).chance_or _ _)
  apply chance_mono
  intro w
  simp only [le_abs]
  exact fun q => q.imp_right fun t => by linarith only [t]

end Rati.Condensation.Law
