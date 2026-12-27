/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LayerCost

/-!
# Summing the exact design overhead on the square-root scale

For a short inspected fraction the published lists cost at most
n t(1−log t), up to a constant. At larger fractions the uncompressed
table already gives the required order.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r N M : ℕ} {I B C x : ℝ}

def fixedFee := 3 * log 2 + 2 * log 16 + 4 * log 4 + 1

def rootFee (M N : ℕ) (B C : ℝ) :=
  (1 + 2 * B ^ 2) * (level C 1 + 2 * log 4) + fixedFee +
    2 * (tableFactor N C + 3 * ((M : ℝ)+3))

theorem fixedFee_pos : 0 ≤ fixedFee := by
  unfold fixedFee
  linarith only [log_nonneg (show (1:ℝ) ≤ 2 by norm_num),log_nonneg (show (1:ℝ) ≤ 4 by norm_num),
    log_nonneg (show (1:ℝ) ≤ 16 by norm_num)]

theorem rootFee_lower (M N : ℕ) (B : ℝ) (c : 1 ≤ C) :
    6 * ((M : ℝ)+1) ≤ rootFee M N B C := by
  have w : 0 ≤ level C 1 + 2 * log 4 :=
    add_nonneg (zero_le_two.trans (level_two c le_rfl))
      (mul_nonneg zero_le_two (log_nonneg (by norm_num)))
  unfold rootFee
  linarith only [fixedFee_pos,tableFactor_pos N c,mul_nonneg
    (show 0 ≤ 1 + 2 * B ^ 2 by positivity) w]

theorem modulus_sqrt (h : 0 < x) : modulus x ≤ 2 * √x := by
  have e := sqrt_pos.mpr h
  have a := log_le_sub_one_of_pos (inv_pos.mpr e)
  rw [log_inv,log_sqrt h.le] at a
  have m : x * (√x)⁻¹ = √x := by
    rw [← div_eq_mul_inv,div_eq_iff e.ne',mul_self_sqrt h.le]
  have b := mul_le_mul_of_nonneg_left a h.le
  rw [mul_sub,m] at b
  unfold modulus
  linarith only [b,h]

theorem scale_root (s : Scale n r x) : n * √x = √((n : ℝ)*r) := by
  rw [← s.ratio,← mul_assoc,← sq,sqrt_mul (sq_nonneg _),sqrt_sq (Nat.cast_nonneg _)]

theorem root_cost (s : Scale n r x) (c : 1 ≤ C) :
    firstCost N n I B C x + costStep n B x * log 4 + 2 * log 2 + 1 -
      n * I + 3 * listCost M n r ≤ rootFee M N B C * √((n : ℝ)*r) := by
  have l : (n : ℝ) * modulus x ≤ 2 * √((n : ℝ)*r) := by
    rw [← scale_root s,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (modulus_sqrt s.mem.1) (Nat.cast_nonneg _)
  have m : 1 ≤ √((n : ℝ)*r) :=
    one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le s.one_n s.one_r)
  have j := mul_le_mul_of_nonneg_left l
    (add_nonneg (tableFactor_pos N c) (show 0 ≤ 3 * ((M : ℝ)+3) by positivity))
  have k := le_mul_of_one_le_right fixedFee_pos m
  unfold firstCost costStep rootFee
  rw [scale_root s]
  unfold fixedFee at k ⊢
  linarith only [j,k,s.list_le M]

private theorem log_more (l : 1 ≤ (n : ℝ)) {y : ℝ} (b : 1 ≤ y) (e : log y ≤ n * (M : ℝ)) :
    log (y + 1) ≤ n * ((M : ℝ) + 1) := by
  have g := zero_lt_one.trans_le b
  have h := log_le_log (show 0 < y + 1 by positivity)
    (show y + 1 ≤ 2 * y by linarith only [b])
  rw [log_mul two_ne_zero g.ne'] at h
  linarith only [l,e,h,log_le_sub_one_of_pos zero_lt_two]

theorem full_list (l : 1 ≤ (n : ℝ)) (M r : ℕ) : listCost M n r ≤ n * ((M : ℝ)+1) := by
  let s := min n r
  have t := Nat.cast_nonneg (α := ℝ) M
  have b := count_one t n s
  have a : (listSize M n r : ℝ) ≤ count M n s + 1 := by
    rw [listSize,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow]
    exact add_le_add (choose_count t) le_rfl
  refine (log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) a).trans (log_more l b ?_)
  simpa using log_count_le (n := n) (r := s) t (show (1:ℝ) ∈ Ioc 0 1 by norm_num)

theorem full_book (l : 1 ≤ (n : ℝ)) (m : 0 < M) :
    log ((M : ℝ)^n + 1) ≤ n * ((M : ℝ)+1) := by
  have c : (1:ℝ) ≤ M := by exact_mod_cast m
  apply log_more l (one_le_pow₀ c)
  rw [log_pow]
  exact mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (zero_lt_one.trans_le c)).trans
    (sub_le_self _ zero_le_one)) (Nat.cast_nonneg _)

theorem wide_cost (l : 1 ≤ (n : ℝ)) (m : 0 < M) (b : n ≤ 2 * r) (c : 1 ≤ C) (i : 0 ≤ I) :
    log ((M : ℝ)^n + 1) - n * I + 3 * listCost M n r ≤ rootFee M N B C * √((n : ℝ)*r) := by
  have e : (n : ℝ) ≤ 2 * r := by exact_mod_cast b
  have u : 2 * (n : ℝ) ≤ 3 * √((n : ℝ)*r) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow 3,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) r)]
  linarith only [full_list l M r,full_book l m,mul_nonneg (Nat.cast_nonneg n) i,
    mul_le_mul_of_nonneg_right u (show 0 ≤ (M : ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right (rootFee_lower M N B c) (sqrt_nonneg ((n : ℝ)*r))]

end Rati.Condensation.Law.Marginal
