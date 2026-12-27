/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ShellMode

/-!
# Conditioning fair letters on their count over a subset

A bounded density enforces the requested number of successes.
A letter outside the subset retains its original distribution.
-/

noncomputable section
namespace Rati.Condensation.Law.Shell
open Real Set Rati.Learning

open Marginal Function

variable {n : ℕ} {i : Fin n} {A : Finset (Fin n)} {ν : Law Bool}

def count (A : Finset (Fin n)) (x : Fin n → Bool) := (A.filter (fun i => x i)).card

theorem count_le (A : Finset (Fin n)) (x : Fin n → Bool) : count A x ≤ A.card :=
  Finset.card_filter_le _ _

theorem count_outside (h : i ∉ A) (x : Fin n → Bool) (y : Bool) :
    count A (update x i y) = count A x := by
  unfold count
  refine congrArg Finset.card (Finset.filter_congr fun j b => ?_)
  rw [update_of_ne (show j ≠ i from fun e => h (e ▸ b))]

theorem count_insert (h : i ∉ A) (x : Fin n → Bool) (y : Bool) :
    count (insert i A) (update x i y) = count A x + if y then 1 else 0 := by
  rw [← count_outside h x y]
  unfold count
  cases y <;> simp [Finset.filter_insert,h]

theorem count_sum (A : Finset (Fin n)) (x : Fin n → Bool) :
    (count A x : ℝ) = ∑ i, if i ∈ A ∧ x i then (1:ℝ) else 0 := by
  unfold count
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext i
  simp

def hit (k : ℕ) (A : Finset (Fin n)) (x : Fin n → Bool) :=
  if count A x = k then (1 : ℝ) else 0

theorem step (f : ∀ b, ν.p b = 1 / 2) (g : (Fin n → Bool) → ℝ) (i : Fin n) :
    (ν.iid n).p.expect g = (ν.iid n).p.expect (fun x =>
      (1/2) * g (update x i true) + (1/2) * g (update x i false)) := by
  refine (avg_expect (fun _ => ν) i g).symm.trans ?_
  exact (ν.iid n).p.expect_congr fun x => by simp [avg,ProbDist.expect,f]

theorem hit_mean (f : ∀ b, ν.p b = 1 / 2) (k : ℕ) (A : Finset (Fin n)) :
    (ν.iid n).p.expect (hit k A) = A.card.choose k / (2:ℝ)^A.card := by
  induction A using Finset.induction_on generalizing k with
  | empty =>
    unfold hit
    cases k <;> simp [count,ProbDist.expect_const]
  | @insert i A h ih =>
    rw [step f _ i,Finset.card_insert_of_notMem h,pow_succ]
    cases k with
    | zero =>
      have t (x : Fin n → Bool) :
          hit 0 (insert i A) (update x i true) = 0 ∧
          hit 0 (insert i A) (update x i false) = hit 0 A x := by
        simp [hit,count_insert h]
      simp only [fun x => (t x).1,fun x => (t x).2,mul_zero,zero_add,
        ProbDist.expect_const_mul,ih,Nat.choose_zero_right]
      ring
    | succ k =>
      have t (x : Fin n → Bool) :
          hit (k+1) (insert i A) (update x i true) = hit k A x ∧
          hit (k+1) (insert i A) (update x i false) = hit (k+1) A x := by
        simp [hit,count_insert h]
      simp only [fun x => (t x).1,fun x => (t x).2,ProbDist.expect_add,ProbDist.expect_const_mul,
        ih,Nat.choose_succ_succ',Nat.cast_add]
      ring

theorem outside (f : ∀ b, ν.p b = 1 / 2) (g : ℕ → ℝ) (h : i ∉ A) (y : Bool → ℝ) :
    (ν.iid n).p.expect (fun x => g (count A x) * y (x i)) =
      (ν.iid n).p.expect (fun x => g (count A x)) * ν.p.expect y := by
  rw [step f _ i,← ProbDist.expect_mul_const]
  exact (ν.iid n).p.expect_congr fun x => by
    simp [count_outside h,ProbDist.expect,f]
    ring

def density (m k l : ℕ) := if l = k then factor m k else 0

variable {k : ℕ}

theorem density_mean (f : ∀ b, ν.p b = 1 / 2) (h : k ≤ A.card) :
    (ν.iid n).p.expect (fun x => density A.card k (count A x)) = 1 := by
  have j (x : Fin n → Bool) : density A.card k (count A x) = factor A.card k * hit k A x := by
    unfold density hit
    split <;> simp
  simp only [j,ProbDist.expect_const_mul,hit_mean f,factor]
  have t : 0 < (A.card.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  field_simp

theorem density_count (f : ∀ b, ν.p b = 1 / 2) (h : k ≤ A.card) :
    (ν.iid n).p.expect (fun x => density A.card k (count A x) * count A x) = k := by
  have j (x : Fin n → Bool) : density A.card k (count A x) * count A x =
      density A.card k (count A x) * k := by
    unfold density
    split <;> simp_all only [zero_mul]
  simp only [j,ProbDist.expect_mul_const,density_mean f h,one_mul]

end Rati.Condensation.Law.Shell
