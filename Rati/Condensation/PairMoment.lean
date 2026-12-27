/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductScores
import Rati.Condensation.MomentCharge

/-!
# Using two exact moments and one unconditional fourth moment

The test is a nonnegative quadratic in a centered sum T. Its
mass is fixed by the pair laws. A third moment involving the
information density need not be fixed. A square bounds it in
terms of a second moment and the fourth moment of T.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E : Type} [Fintype E]

def squareTest (a : ℝ) (f : E → ℝ) (x : E) := (a + f x)^2

theorem quadratic_charge (q : ProbDist E ℝ) (T W : E → ℝ)
    {n V Z γ cost : ℝ} (L : ℝ) (d : 0 ≤ n)
    (t : q.expect T = 0) (w : q.expect W = 0)
    (v : q.expect (fun x => T x ^ 2) = n * V)
    (z : q.expect (fun x => W x ^ 2) ≤ n * Z)
    (m : q.expect (fun x => T x * W x) = n * γ)
    (b : q.expect (fun x => squareTest (L * √n) T x * W x) ≤
      q.expect (squareTest (L * √n) T) * cost) :
    4 * L * n ^ 2 * γ ≤ 2 * √n * (n * (L ^ 2 + V)) * cost +
      n ^ 2 * Z + q.expect (fun x => (T x ^ 2)^2) := by
  have a (x) : squareTest (L * √n) T x = (L * √n)^2 + 2 * (L * √n) * T x + T x^2 :=
    add_sq _ _
  have e : q.expect (squareTest (L * √n) T) = n * (L^2 + V) := by
    rw [q.expect_congr a,ProbDist.expect_add,ProbDist.expect_add,ProbDist.expect_const,
      ProbDist.expect_const_mul,t,v,mul_pow,sq_sqrt d]
    ring
  have l (x) : squareTest (L * √n) T x * W x =
      (L * √n)^2 * W x + 2 * (L * √n) * (T x * W x) + T x ^ 2 * W x := by
    rw [a]; ring
  rw [e,q.expect_congr l,ProbDist.expect_add,ProbDist.expect_add,
    ProbDist.expect_const_mul,ProbDist.expect_const_mul,w,m] at b
  have y (x) : 0 ≤ 2 * √n * (T x ^ 2 * W x) + n * W x ^ 2 + (T x ^ 2)^2 := by
    have f := sq_nonneg (T x ^ 2 + √n * W x)
    rw [add_sq,mul_pow,sq_sqrt d] at f
    linarith only [f]
  have u := expect_nonnegative q y
  rw [ProbDist.expect_add,ProbDist.expect_add,ProbDist.expect_const_mul,
    ProbDist.expect_const_mul] at u
  have j := mul_le_mul_of_nonneg_left b (show 0 ≤ 2 * √n by positivity)
  linarith only [u,j,mul_le_mul_of_nonneg_left z d,
    congrArg (fun a => 4*L*a*(n*γ)) (sq_sqrt d)]

variable {n r : ℕ} {p : Fin n → Law E} {μ : Law E} {q : ProbDist (Fin n → E) ℝ}
    {I α : ℝ} {f : Fin n → E → ℝ}

def centeredLog (p : Fin n → Law E) (μ : Law E) (I : ℝ) (i : Fin n) (x : E) :=
  log ((p i).p x / μ.p x) - I

theorem Agree.square_test (a : Agree r q.prob (tensor p).p.prob) (b : 2 ≤ r)
    (e : 0 < α) (h : ∀ x, α * q x ≤ (μ.iid n).p x) (I A : ℝ) (f : Fin n → E → ℝ) :
    q.expect (fun x => squareTest A (linearScore f) x * linearScore (centeredLog p μ I) x) ≤
      q.expect (squareTest A (linearScore f)) * (-log α - n*I) := by
  have d := (Degree.const A).add (linear_degree f)
  have u : Degree r (squareTest A (linearScore f)) := by
    unfold squareTest
    simp only [_root_.sq]
    exact ((d.mul d).mono b)
  have m (x : Fin n → E) : linearScore (centeredLog p μ I) x = densitySum p μ x - n * I := by
    simp [linearScore,centeredLog,densitySum,Finset.sum_sub_distrib]
  simp only [m,mul_sub,ProbDist.expect_sub,ProbDist.expect_mul_const]
  exact sub_le_sub (a.weighted q.nonneg e h u (fun _ => sq_nonneg _)) le_rfl

/-- Moment data needed from each one-letter posterior. The same
statistic f must be available on the source before the message. -/
structure PairScore (μ ρ : Law E) (f : E → ℝ) (I V Z γ : ℝ) : Prop where
  info : klDiv ρ.p μ.p = I
  centered : ρ.p.expect f = 0
  second : ρ.p.expect (fun x => f x ^ 2) = V
  variance : ρ.p.expect (fun x => (log (ρ.p x / μ.p x) - I) ^ 2) ≤ Z
  cross : ρ.p.expect (fun x => f x * (log (ρ.p x / μ.p x) - I)) = γ

theorem Agree.pair_estimate (a : Agree r q.prob (tensor p).p.prob) (b : 2 ≤ r)
    (e : 0 < α) (h : ∀ x, α * q x ≤ (μ.iid n).p x)
    {f : E → ℝ} {V Z γ : ℝ} (c : ∀ i, PairScore μ (p i) f I V Z γ) (L : ℝ) :
    4 * L * (n:ℝ) ^ 2 * γ ≤ 2 * √n * (n * (L ^ 2 + V)) * (-log α - n * I) +
      (n:ℝ) ^ 2 * Z + q.expect (fun x => (linearScore (fun _ => f) x ^ 2)^2) := by
  have m (i) : (p i).p.expect (centeredLog p μ I i) = 0 := by
    unfold centeredLog
    rw [ProbDist.expect_sub,ProbDist.expect_const,sub_eq_zero]
    exact (c i).info
  have z (i) : (p i).p.expect (fun x => centeredLog p μ I i x ^ 2) ≤ Z := (c i).variance
  have y (i) : (p i).p.expect (fun x => f x * centeredLog p μ I i x) = γ := (c i).cross
  have u : 1 ≤ r := by omega
  have v : ∀ i, (p i).p.expect ((fun _ => f) i) = 0 := fun i => (c i).centered
  refine quadratic_charge q (linearScore (fun _ => f)) (linearScore (centeredLog p μ I))
    L (Nat.cast_nonneg _) (a.linear_zero u v) (a.linear_zero u m) ?_ ?_ ?_
    (a.square_test b e h I _ _)
  · rw [a.sq b v]
    simp only [fun i => (c i).second,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  · rw [a.sq b m]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => z i)
  rw [a.pair b v]
  simp only [y,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Rati.Condensation.Law.Marginal
