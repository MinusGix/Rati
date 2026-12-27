/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TruncatedBinomial

/-!
# A common scale for subword costs

For a fraction t = r/n of positions, every combinatorial term in
the construction costs at most a constant times n · t(1 − log t).
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

def modulus (t : ℝ) := t - t * log t

@[simp] theorem modulus_zero : modulus 0 = 0 := by simp [modulus]

@[fun_prop] theorem continuous_modulus : Continuous modulus :=
  continuous_id'.sub continuous_mul_log

structure Scale (n r : ℕ) (t : ℝ) : Prop where
  positive : 1 ≤ r
  mem : t ∈ Ioc (0 : ℝ) (1/2)
  ratio : n * t = r

theorem scale {n r : ℕ} (u : 1 ≤ r) (v : 2 * r ≤ n) : Scale n r (r / (n : ℝ)) := by
  have d : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have j : (1:ℝ) ≤ r := by exact_mod_cast u
  have m : 2 * (r:ℝ) ≤ n := by exact_mod_cast v
  exact ⟨u,⟨by positivity,(div_le_iff₀ d).mpr (by linarith)⟩,mul_div_cancel₀ _ d.ne'⟩

variable {n r M N : ℕ} {t B C I : ℝ} (a : Scale n r t)

include a

theorem Scale.le_one : t ≤ 1 := a.mem.2.trans (by norm_num)

theorem Scale.one_r : (1:ℝ) ≤ r := by exact_mod_cast a.positive

theorem Scale.one_n : (1:ℝ) ≤ n :=
  a.one_r.trans (a.ratio.symm.trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _) a.le_one))

theorem Scale.log_nonpos : log t ≤ 0 := Real.log_nonpos a.mem.1.le a.le_one

theorem Scale.eq : n * modulus t = (r:ℝ) - r * log t := by
  rw [modulus,mul_sub,← mul_assoc,a.ratio]

theorem Scale.size : (r:ℝ) ≤ n * modulus t := by
  rw [a.eq]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) r) a.log_nonpos]

theorem Scale.one : 1 ≤ n * modulus t := a.one_r.trans a.size

theorem Scale.log_t : -log t ≤ n * modulus t := by
  rw [a.eq]
  linarith only [a.one_r,mul_le_mul_of_nonpos_right a.one_r a.log_nonpos]

theorem Scale.log_n : log n ≤ n * modulus t := by
  have d := zero_lt_one.trans_le a.one_n
  have v := zero_lt_one.trans_le a.one_r
  have q := log_le_sub_one_of_pos v
  nth_rw 1 [← a.ratio,log_mul d.ne' a.mem.1.ne'] at q
  rw [a.eq]
  linarith only [q,mul_le_mul_of_nonpos_right a.one_r a.log_nonpos]

theorem Scale.log_count {k : ℕ} (c : 0 ≤ C) (u : k ≤ 2 * r) :
    log (count C n k) ≤ (C+2) * (n * modulus t) := by
  refine (log_count_le c ⟨a.mem.1,a.le_one⟩).trans ?_
  have l : (k : ℝ) ≤ 2*r := by exact_mod_cast u
  rw [a.eq,mul_left_comm,a.ratio]
  linarith only [mul_le_mul_of_nonpos_right l a.log_nonpos,a.one_r,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg c (Nat.cast_nonneg (α := ℝ) r)) a.log_nonpos]

theorem Scale.log_two : log 2 ≤ n * modulus t :=
  (log_le_sub_one_of_pos zero_lt_two).trans (by linarith only [a.one])

end Rati.Condensation.Law.Marginal
