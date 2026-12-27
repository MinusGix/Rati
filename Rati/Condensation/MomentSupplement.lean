/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DivergenceRefinement
import Rati.Condensation.MomentVariation
import Rati.Condensation.SubsetAverage

/-!
# The entropy required to move many marginals

On every inspected subset the information gains add up to
at most the entropy of a supplementary record. Combining this
with the moment estimate removes its additive charge per position.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Marginal Rati.Learning

variable {E F S T : Type} [Fintype E] [Fintype F]
    {n r : ℕ} {ν : Law F} {z : F → Fin n → E} {s : F → S} (t : F → T)

omit [Fintype E] in
theorem Independent.add_gain (a : Independent ν z s r) {A : Finset (Fin n)} (l : A.card ≤ r) :
    (∑ i ∈ A, (ν.given (fresh z i) s - ν.given (fresh z i) (fun w => (t w,s w)))) +
      ν.given t (reveal z s A) ≤ ν.given t s := by
  induction A using Finset.induction_on with
  | empty =>
    have k : FactorsThrough s (reveal z s ∅) := fun _ _ e => congrArg Prod.snd e
    rw [Finset.sum_empty,zero_add]
    exact ν.given_le t k
  | @insert i A h ih =>
    rw [Finset.card_insert_of_notMem h] at l
    rw [Finset.sum_insert h]
    have k := ν.given_chain_pair t (fresh z i) (reveal z s A)
    have g : ν.given t (fun v => (fresh z i v,reveal z s A v)) =
        ν.given t (reveal z s (insert i A)) := ν.given_congr _ fun _ _ => at_insert
    have f : FactorsThrough (fun w => (t w,s w)) (fun w => (t w,reveal z s A w)) :=
      fun _ _ e => congrArg (Prod.map id Prod.snd) e
    rw [g,a l i h] at k
    linarith only [k,ν.given_le (fresh z i) f,ih (by omega)]

theorem Independent.sum_square [NeZero n] (a : Independent ν z s r) (l : r ≤ n) :
    r * ν.p.expect (fun w => ∑ i, 2 * (movement ν z s t w i)^2) ≤ n * ν.given t s := by
  obtain ⟨A,_,e⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := Fin n))
    (show r ≤ _ by simpa using l)
  have h (B : Finset (Fin n)) (b : B.card = A.card) :
      ∑ i ∈ B, ν.p.expect (fun w => 2 * (movement ν z s t w i)^2) ≤ ν.given t s := by
    refine (Finset.sum_le_sum fun i _ => Relative.tv_change
      (s := s) (t := fun v => (t v,s v)) (fun _ _ w => congrArg Prod.snd w) ν (fresh z i)).trans ?_
    exact (le_add_of_nonneg_right (ν.given_nonneg _ _)).trans (a.add_gain t (b.trans e).le)
  have k := translate_bound _ A h
  rw [e] at k
  simp only [ProbDist.expect,Finset.mul_sum] at k ⊢
  rw [Finset.sum_comm]
  exact k

theorem Independent.square_cost (a : Independent ν z s r) (j : 1 ≤ r) (l : r ≤ n)
    {ε : ℝ} (u : 0 < ε)
    (k : n * ε ≤ ν.p.expect (fun w => ∑ i, movement ν z s t w i)) :
    ε^2 * r ≤ ν.given t s := by
  have y : 0 < n := j.trans l
  let _ : NeZero n := ⟨y.ne'⟩
  have h (v) : 2 * ε * (∑ i, movement ν z s t v i) ≤
      (∑ i, 2*(movement ν z s t v i)^2) + n * ε^2 := by
    have p : n * ε^2 = ∑ _ : Fin n, ε^2 := by simp
    rw [Finset.mul_sum,p,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      linarith only [sq_nonneg (movement ν z s t v i - ε),sq_nonneg (movement ν z s t v i)]
  have g := ν.p.expect_mono h
  rw [ProbDist.expect_const_mul,ProbDist.expect_add,ProbDist.expect_const] at g
  have d := (mul_le_mul_of_nonneg_left k (mul_pos zero_lt_two u).le).trans g
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr y : (0 : ℝ) < n)
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg r),a.sum_square t l]

theorem Independent.move_cost (a : Independent ν z s r) (j : 2 ≤ r) (l : r ≤ n)
    {ε : ℝ} (u : ε ∈ Ioc (0 : ℝ) 1)
    (k : n * (2 * ε) ≤ ν.p.expect (fun w => ∑ i, movement ν z s t w i)) :
    n * ε * modulus (r / (n : ℝ)) ≤ (4 + tiltFee ε / ε^2) * ν.given t s := by
  have y : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have r' : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have e : (r / (n : ℝ)) ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos r' y,(div_le_one y).mpr (by exact_mod_cast l)⟩
  have q := a.square_cost t (by omega) l u.1
    (le_trans (by linarith only [mul_pos y u.1] : (n:ℝ)*ε ≤ n*(2*ε)) k)
  have h := a.variation t e (mul_div_cancel₀ _ y.ne') j u
  have p := mul_le_mul_of_nonneg_left q (div_pos (tiltFee_pos u) (sq_pos_of_pos u.1)).le
  rw [← mul_assoc,div_mul_cancel₀ _ (sq_pos_of_pos u.1).ne'] at p
  linarith only [p,h,mul_le_mul_of_nonneg_left k (modulus_mem e).1.le]

end Rati.Condensation.Law.Local
