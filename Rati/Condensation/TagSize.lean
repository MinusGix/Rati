/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LinearTags

/-!
# Explicit lengths for simultaneous coverage

Use the r-th term of the binomial expansion of 5^n = (1+4)^n.
One binary tag per letter works from n = 6r onward.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

namespace SubsetSums

variable {n r L d : ℕ}

theorem length (d : ℕ) : ∃ L : ℕ, 0 < L ∧ 8 * d * 5 ^ L < 8 ^ L := by
  obtain ⟨k,b⟩ := pow_unbounded_of_one_lt (8 * (d:ℝ)) (by norm_num : (1:ℝ) < 8/5)
  have v := b.trans (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 8/5) (Nat.lt_succ_self k))
  rw [div_pow,lt_div_iff₀ (by positivity)] at v
  exact ⟨k+1,Nat.succ_pos _,by exact_mod_cast v⟩

private theorem binomial (l : r ≤ n) : n.choose r * 4 ^ (n - r) ≤ 5^n := by
  rw [show 5 = (1:ℕ) + 4 from rfl,add_pow]
  have h : r ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le l)
  simpa [mul_comm] using Finset.single_le_sum (f := fun i => (1:ℕ)^i * 4^(n-i) * ↑(n.choose i))
    (fun i _ => Nat.zero_le _) h

theorem size (l : 0 < L) (b : 8 * d * 5 ^ L < 8 ^ L) (p : 1 ≤ r) (w : L * r ≤ n) :
    n.choose r * d^r < 2 ^ (n - r) := by
  have u : r ≤ n := (Nat.le_mul_of_pos_left _ l).trans w
  have c : 5^n * (8*d)^r < 8^n := by
    have k := Nat.pow_lt_pow_left b (show r ≠ 0 by omega)
    rw [mul_pow,← pow_mul,← pow_mul] at k
    have v := Nat.pow_le_pow_left (by decide : 5 ≤ 8) (n - L*r)
    calc
      _ = 5^(n - L*r) * ((8*d)^r * 5^(L*r)) := by
        rw [mul_left_comm,Nat.pow_sub_mul_pow _ w,mul_comm]
      _ < 8^(n - L*r) * 8^(L*r) := Nat.mul_lt_mul_of_le_of_lt v k (by positivity)
      _ = _ := Nat.pow_sub_mul_pow 8 w
  have m := (Nat.mul_le_mul_right ((8*d)^r) (binomial u)).trans_lt c
  apply (Nat.mul_lt_mul_right (by positivity : 0 < 2^r * 4^n)).mp
  calc
    _ = n.choose r * 4^(n-r) * (8*d)^r := by
      rw [← Nat.pow_sub_mul_pow 4 u,show 8*d = 2*4*d by ring,mul_pow,mul_pow]
      ring
    _ < 8^n := m
    _ = _ := by rw [← mul_assoc,Nat.pow_sub_mul_pow 2 u,← mul_pow]; rfl

theorem size_bit (p : 1 ≤ r) (w : 6 * r ≤ n) :
    n.choose r * 2^r < 2 ^ (n - r) :=
  size (by decide : 0 < 6) (by decide) p w

end SubsetSums

end Rati.Condensation.Law.Marginal
