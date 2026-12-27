/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MomentShift
import Rati.Condensation.MomentCharge

/-!
# A square-root lower bound from exact moments

Use approximately r/2 groups of comparable size. A product of
quadratics moves every first moment by a multiple of √(r/n).
Multiplying by a sum of one-letter scores still uses at most r letters.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r k : ℕ} {E : Type} [Fintype E] {p : Fin n → Law E} {μ : Law E}
    {u v q : (Fin n → E) → ℝ} {α : ℝ}
    {g : Fin n → E → ℝ}

private theorem groups (l : 3 ≤ r) (b : r ≤ n) :
    ∃ a m : ℕ, a * 2 + 1 ≤ r ∧ n ≤ a * m ∧ m * r ≤ 8 * n := by
  let a := (r-1) / 2
  have c : 0 < a := by unfold a; omega
  have e : a ≤ n := by unfold a; omega
  have y : r ≤ 4 * a := by unfold a; omega
  let m := n / a + 1
  have j := Nat.div_add_mod n a
  have v := Nat.mod_lt n c
  have w : n ≤ a*m ∧ a*m ≤ 2*n := by unfold m; rw [Nat.mul_add,Nat.mul_one]; omega
  refine ⟨a,m,by unfold a; omega,w.1,?_⟩
  calc
    _ ≤ m * (4*a) := Nat.mul_le_mul_left m y
    _ = 4 * (a*m) := by ring
    _ ≤ 8*n := by omega

def stepSize (n r : ℕ) := √((r:ℝ) / (8 * n))

theorem root_shift (l : 3 ≤ r) (b : r ≤ n)
    (h : ∀ i, (p i).p.expect (g i) = 0) (e : ∀ i z, |g i z| ≤ 1) :
    ∃ k u, k + 1 ≤ r ∧ Shift p (fun i x => stepSize n r * g i x) Finset.univ k u := by
  obtain ⟨a,m,d,y,w⟩ := groups l b
  have t : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have s : stepSize n r ^ 2 = (r:ℝ) / (8 * n) := sq_sqrt (by positivity)
  have c (i) : (p i).p.expect (fun x => stepSize n r * g i x) = 0 := by
    rw [ProbDist.expect_const_mul,h,mul_zero]
  have v (B : Finset (Fin n)) (u : B.card ≤ m) (x : Fin n → E) :
      ∑ i ∈ B, (stepSize n r * g i (x i)) ^ 2 ≤ 1 := by
    have o : (B.card:ℝ) * r ≤ 8 * n := by exact_mod_cast (Nat.mul_le_mul_right r u).trans w
    calc
      _ ≤ ∑ _i ∈ B, stepSize n r ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (by
          simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (e i (x i)) 2)
      _ ≤ 1 := by
        rw [Finset.sum_const,nsmul_eq_mul,s,← mul_div_assoc,div_le_one (by positivity)]
        exact o
  obtain ⟨u,k⟩ := exists_shift (A := Finset.univ) (a := a) c v (by simpa using y)
  exact ⟨_,u,d,k⟩

/-- Every bounded centered score may be used. The covariance is
taken separately against the information density of each letter. -/
theorem Agree.root (a : Agree r q (tensor p).p.prob) (w : ∀ x, 0 ≤ q x)
    (b : 0 < α) (h : ∀ x, α * q x ≤ (μ.iid n).p x) (l : 3 ≤ r) (t : r ≤ n)
    (c : ∀ i, (p i).p.expect (g i) = 0) (e : ∀ i z, |g i z| ≤ 1) :
    (∑ i, ((p i).p.expect (fun y => log ((p i).p y / μ.p y)) +
      stepSize n r * (p i).p.expect (fun y => g i y * log ((p i).p y / μ.p y)))) ≤
        -log α := by
  obtain ⟨k,u,d,j⟩ := root_shift l t c e
  refine le_trans ?_ (a.charge w b h d j.degree j.nonneg j.total)
  simp only [densitySum,Finset.mul_sum,expect_partial]
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [j.letter i (Finset.mem_univ i) (fun y => log ((p i).p y / μ.p y))]
  simp only [mul_assoc,ProbDist.expect_const_mul]

theorem stepSize_eq (l : 0 < n) (r : ℕ) :
    n * stepSize n r = √((n:ℝ) * r / 8) := by
  have h : (0:ℝ) < n := Nat.cast_pos.mpr l
  have b : 0 ≤ stepSize n r := sqrt_nonneg _
  rw [← sqrt_sq (show (0:ℝ) ≤ n * stepSize n r by positivity)]
  congr 1
  rw [stepSize,mul_pow,sq_sqrt (by positivity)]
  field_simp

end Rati.Condensation.Law.Marginal
