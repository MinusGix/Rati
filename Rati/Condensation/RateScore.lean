/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.UniformFitting

/-!
# The first-order score is intrinsic to the price

The linear term from a signed adjustment must agree with
every touching score from the weighted experiments. An upper
comparison and the lower bias estimate together give an
absolute error bound for the random linear approximation.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Fitting Relative

variable {E X : Type} [Fintype E] {μ : Law E} {x : Bool → E → X}
    {n : ℕ} [NeZero n] {ε : ℝ} {g : E → ℝ}

def rateScore (μ : Law E) (x : Bool → E → X) : E → ℝ :=
  Classical.choose ((rate_envelope x).touch μ)

theorem rateScore_spec (μ : Law E) (x : Bool → E → X) :
    Score (rate x) μ (rateScore μ x) ∧ μ.p.expect (rateScore μ x) = rate x μ.p :=
  Classical.choose_spec ((rate_envelope x).touch μ)

theorem contact_eq {l : E → ℝ} (c : Score (rate x) μ l) (m : μ.p.expect l = rate x μ.p)
    (h : Tangent (rate x) μ.p g) : l = g := by
  refine funext fun i => h.agree m (fun Q d => c.minor Q ?_) i (μ.pos i)
  exact fun j => by linarith only [d j,μ.p.nonneg j]

theorem rateScore_eq (h : Tangent (rate x) μ.p g) : rateScore μ x = g :=
  contact_eq (rateScore_spec μ x).1 (rateScore_spec μ x).2 h

theorem rateScore_unique (c : Score (rate x) μ g) (m : μ.p.expect g = rate x μ.p) :
    rateScore μ x = g := by
  obtain ⟨l,h⟩ := support_tangent x μ.p
  exact (rateScore_eq h).trans (contact_eq c m h).symm

theorem score_quadratic (μ : Law E) (x : Bool → E → X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ProbDist E ℝ, rate x Q ≤ Q.expect (rateScore μ x) +
      C * chi Q.prob μ.p.prob := by
  obtain ⟨l,C,c,h,k⟩ := rate_tangent μ x
  rw [← rate_positive x μ] at h
  have eq : rateScore μ x = l := rateScore_eq ⟨h,C,c,fun Q _ => k Q⟩
  rw [eq]
  exact ⟨C,c,k⟩

def linearError (μ : Law E) (x : Bool → E → X) (z : Sample E n) :=
  |benchmark x z - ∑ i, rateScore μ x (z i)|

theorem linear_estimate (μ : Law E) (x : Bool → E → X) (n : ℕ) [NeZero n]
    (b : Sample E n → ℝ) (p : ∀ z, 0 ≤ b z) (u : ∀ z : Sample E n,
      rate x (Law.empirical z) ≤ (Law.empirical z).expect (rateScore μ x) + b z) :
    (μ.iid n).p.expect (linearError μ x) ≤
      2 * (n * (μ.iid n).p.expect b) + (Fintype.card E - 1 : ℝ) := by
  have l (z : Sample E n) : linearError μ x z ≤
      2 * (n * b z) + (∑ i, rateScore μ x (z i)) - benchmark x z := by
    have g := mul_le_mul_of_nonneg_left (u z) (Nat.cast_nonneg (α := ℝ) n)
    rw [mul_add,Law.empirical_expect,mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne n)] at g
    rw [linearError,abs_le,benchmark]
    constructor <;> linarith only [g,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (p z)]
  refine ((μ.iid n).p.expect_mono l).trans ?_
  rw [expect_sub,expect_add,expect_const_mul,expect_const_mul,μ.iid_expect_sum,
    (rateScore_spec μ x).2,rate_positive]
  unfold benchmark
  linarith only [rate_floor μ x n]

theorem linear_pointwise (μ : Law E) (x : Bool → E → X) :
    ∃ C : ℝ, ∀ (n : ℕ) [NeZero n], (μ.iid n).p.expect (linearError μ x) ≤ C := by
  obtain ⟨c,d,k⟩ := score_quadratic μ x
  let N := (Fintype.card E - 1 : ℝ)
  refine ⟨2 * (c * N) + N,fun n _ => ?_⟩
  refine (linear_estimate μ x n (fun z => c * chi (Law.empirical z).prob μ.p.prob)
    (fun _ => mul_nonneg d (chi_nonneg μ _)) (fun z => k _)).trans_eq ?_
  rw [expect_const_mul,mul_left_comm (n:ℝ),empirical_chi]

theorem linear_uniform (x : Bool → E → X) (e : 0 < ε) :
    ∃ C : ℝ, ∀ (μ : Law E) (n : ℕ) [NeZero n],
      (μ.iid n).p.expect (linearError μ x) ≤ ε * √(n:ℝ) + C := by
  let N := (Fintype.card E:ℝ)
  let r := ε / (2 * (√N + 1))
  have p : 0 < r := by unfold r; positivity
  have l : 2 * r * √N ≤ ε := by
    have v := div_mul_cancel₀ ε (show 2 * (√N + 1) ≠ 0 by positivity)
    change r * (2 * (√N + 1)) = ε at v
    linarith only [v,p]
  obtain ⟨B,c,u⟩ := uniform_remainder (rate_envelope x) (support_tangent x) p
  refine ⟨2 * (B * (N - 1)) + (N - 1),fun μ n _ => ?_⟩
  obtain ⟨s,d,y,b⟩ := u μ
  rw [← rateScore_unique d y] at b
  let z := fun v : Sample E n => chi (Law.empirical v).prob μ.p.prob
  refine (linear_estimate μ x n (fun v => r * √(z v) + B * z v)
    (fun _ => add_nonneg (by positivity) (mul_nonneg c (chi_nonneg μ _)))
    (fun v => by rw [← add_assoc]; exact b _)).trans ?_
  unfold z
  rw [expect_add,expect_const_mul,expect_const_mul]
  have v := mul_le_mul_of_nonneg_left (root_mean μ n) p.le
  have w := mul_le_mul_of_nonneg_right l (sqrt_nonneg (n:ℝ))
  have m := congrArg (B * ·) (empirical_chi μ n)
  unfold N at w ⊢
  linarith only [v,w,m]

end Rati.Condensation.TwoReader.Histogram
