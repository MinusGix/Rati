/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountKernel
import Rati.Learning.ProductError

/-!
# Recovering a full binary sample from a count

Conditional on the number of successes the order of the outcomes
is uniform for every success probability. Even the reports at
impossible counts are specified so that the simulator is total.
-/

noncomputable section
namespace Rati.Learning.CountSimulation
open Set Real ProbDist

variable {n : ℕ} (Q : ProbDist Bool ℝ)

abbrev Word (n : ℕ) := Fin n → Bool

def hit (b : Bool) : ℝ := if b then 1 else 0

def count (w : Word n) : ℝ := ∑ i, hit (w i)

def ones (w : Word n) := (Finset.univ.filter fun i => w i = true).card

theorem count_eq (w : Word n) : count w = ones w :=
  Finset.sum_boole (fun i => w i = true) _

theorem word_law (w : Word n) :
    Q.iid n w = Q true ^ ones w * Q false ^ (n - ones w) := by
  have he (i) : Q (w i) = if w i then Q true else Q false := by cases w i <;> rfl
  have hu := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => w i = true)
  rw [Finset.card_univ, Fintype.card_fin] at hu
  rw [iid_apply]
  simp_rw [he]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ones]
  congr 2
  omega

def level (n : ℕ) (k : ℤ) := Finset.univ.filter (fun w : Word n => (ones w : ℤ) = k)

def shuffle (n : ℕ) (k : ℤ) : ProbDist (Word n) ℝ :=
  if h : (level n k).Nonempty then uniformOn (level n k) h else dirac (fun _ => false)

theorem shuffle_apply (w y : Word n) :
    shuffle n (ones w) y =
      if ones y = ones w then ((level n (ones w)).card : ℝ)⁻¹ else 0 := by
  have hh : (level n (ones w)).Nonempty := ⟨w, by simp [level]⟩
  rw [shuffle, dite_eq_left hh, uniformOn_apply]
  simp [level]

theorem shuffle_balance (w y : Word n) :
    Q.iid n w * shuffle n (ones w) y = Q.iid n y * shuffle n (ones y) w := by
  rw [shuffle_apply, shuffle_apply]
  by_cases hh : ones y = ones w
  · rw [word_law, word_law, hh]
  simp [hh, Ne.symm hh]

theorem shuffle_exact (n : ℕ) :
    (Q.iid n).bind (fun w => shuffle n (ones w)) = Q.iid n := by
  ext y
  rw [bind_apply]
  simp_rw [shuffle_balance Q _ y]
  rw [← Finset.mul_sum, sum_eq_one, mul_one]

theorem shuffle_test (z : Word n → ℝ) :
    (Q.iid n).expect z =
      (Q.iid n).expect (fun w => (blend (shuffle n) (count w)).expect z) := by
  have he (w : Word n) : blend (shuffle n) (count w) = shuffle n (ones w) := by
    rw [count_eq, ← Int.cast_natCast, blend_int]
  simp_rw [he, ← expect_bind, shuffle_exact]

end Rati.Learning.CountSimulation
