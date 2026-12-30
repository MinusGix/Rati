/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ProductVariance
import Rati.Learning.FiniteSample

/-!
# An absolute deviation lower bound for iid sums

A nonconstant centered score on a finite source cannot have
mean absolute sum smaller than square-root order. The second
and fourth moments suffice, without a normal approximation.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Real Finset

variable {A : Type*} [Fintype A]

private theorem moment_bound (x y : ℝ) (p : 1 ≤ y) :
    y * x^2 ≤ y^2 * |x| + x^4 := by
  rcases le_total |x| y with e|e
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have l := mul_le_mul_of_nonneg_left e (mul_nonneg (zero_le_one.trans p) (abs_nonneg x))
    rw [← sq_abs]
    linarith only [l]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have k : y ≤ x^2 := by
    have t := pow_le_pow_left₀ (zero_le_one.trans p) e 2
    rw [sq_abs] at t
    nlinarith only [p,t]
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg x)]

theorem absolute_moment_lower (p : ProbDist A ℝ) (f : A → ℝ) {B : ℝ} (e : 1 ≤ B) :
    B * p.expect (fun i => f i ^ 2) ≤
      B^2 * p.expect (fun i => |f i|) + p.expect (fun i => f i^4) := by
  have h := p.expect_mono (fun i => moment_bound (f i) B e)
  rwa [expect_const_mul,expect_add,expect_const_mul] at h

theorem iid_score_moments (p : ProbDist A ℝ) (g : A → ℝ) (a : p.expect g = 0)
    (n : ℕ) [NeZero n] :
    let S := fun z : Fin n → A => (∑ i, g (z i)) / √(n:ℝ)
    (p.iid n).expect (fun z => S z ^ 2) = p.expect (fun i => g i ^ 2) ∧
      (p.iid n).expect (fun z => S z ^ 4) ≤ p.expect (fun i => g i ^ 4) +
        3 * p.expect (fun i => g i ^ 2) ^ 2 := by
  intro S
  have b : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let s (z : Fin n → A) := ∑ i, g (z i)
  have e : (p.iid n).expect s = 0 := by
    rw [iid,show s = (fun z => ∑ i, g (z i)) from rfl,
      expect_sum _ (fun (i : Fin n) (z : Fin n → A) => g (z i))]
    exact sum_eq_zero fun i _ => (expect_pi_eval (fun _ : Fin n => p) i g).trans a
  have j : (p.iid n).centralMoment s 2 = n * p.centralMoment g 2 := by
    rw [iid,centralSecond_pi _ (fun _ => g),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have k : (p.iid n).centralMoment s 4 ≤ n * p.centralMoment g 4 +
      3 * (p.iid n).centralMoment s 2 ^ 2 := by
    simpa only [iid,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      centralFourth_pi_le (fun _ : Fin n => p) (fun _ => g)
  rw [j] at k
  simp only [centralMoment,a,e,sub_zero] at j k
  have eq (r : ℕ) : (p.iid n).expect (fun z => S z ^ r) =
      (p.iid n).expect (fun z => s z ^ r) / √(n:ℝ) ^ r := by
    simp only [S,s,div_pow,expect,← mul_div_assoc,← Finset.sum_div]
  rw [eq 2,eq 4,j,sq_sqrt b.le,show √(n:ℝ) ^ 4 = (n:ℝ)^2 by rw [show 4=2*2 by rfl,pow_mul,
    sq_sqrt b.le],mul_div_cancel_left₀ _ b.ne']
  refine ⟨rfl,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have l : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
  have u : 0 ≤ p.expect (fun i => g i ^ 4) :=
    sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (by positivity)
  linarith only [k,mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) u]

theorem absolute_sum_lower (p : ProbDist A ℝ) (g : A → ℝ) (a : p.expect g = 0)
    (b : 0 < p.expect (fun i => g i ^ 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n],
      c * √(n:ℝ) ≤ (p.iid n).expect (fun z => |∑ i, g (z i)|) := by
  let v := p.expect (fun i => g i ^ 2)
  let M := p.expect (fun i => g i^4) + 3 * v^2
  have e : 0 ≤ M := add_nonneg (sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (by positivity))
    (by positivity)
  let B := M / v + 1
  have k : 1 ≤ B := le_add_of_nonneg_left (div_nonneg e b.le)
  have d := zero_lt_one.trans_le k
  refine ⟨v / B^2,div_pos b (sq_pos_of_pos d),fun n _ => ?_⟩
  let S := fun z : Fin n → A => (∑ i, g (z i)) / √(n:ℝ)
  have u := absolute_moment_lower (p.iid n) S k
  obtain ⟨j,r⟩ := iid_score_moments p g a n
  change (p.iid n).expect (fun z => S z ^ 2) = v at j
  change (p.iid n).expect (fun z => S z ^ 4) ≤ M at r
  have m : B * v = M + v := by unfold B; rw [add_mul,div_mul_cancel₀ _ b.ne',one_mul]
  have h : v / B^2 ≤ (p.iid n).expect (fun z => |S z|) := by
    rw [div_le_iff₀ (sq_pos_of_pos d)]
    rw [j,m] at u
    linarith only [u,r]
  have eq : (p.iid n).expect (fun z => |S z|) =
      (p.iid n).expect (fun z => |∑ i, g (z i)|) / √(n:ℝ) := by
    simp only [S,expect,abs_div,abs_of_nonneg (sqrt_nonneg _),← mul_div_assoc,← sum_div]
  exact (le_div_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))).mp (h.trans_eq eq)

end Rati.Learning.ProbDist
