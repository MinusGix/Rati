/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RationalEntropy

/-!
# Rounded evaluation of the odd logarithm series

Horner evaluation at a fixed binary precision. Every recursive result
lies on the same grid. The multiplication by the square of the argument
bounds the cumulative rounding error independently of the term count.
-/

noncomputable section
namespace Rati.Condensation.Bracket
open Real Set

/-- One unit on the grid with `b` binary places. -/
def unitError (b : ℕ) : ℝ := 1 / 2 ^ b

theorem unitError_pos (b : ℕ) : 0 < unitError b := by
  unfold unitError
  positivity

theorem unitError_anti : Antitone unitError := by
  intro b c h
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)

/-- Keep `b` places past the binary point, rounding toward minus infinity. -/
def chop (b : ℕ) (x : ℚ) : ℚ := (x*2 ^ b).floor / 2 ^ b

theorem chop_error (b : ℕ) (x : ℚ) : |(chop b x : ℝ) - x| ≤ unitError b := by
  have lo : chop b x ≤ x := (div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ b)).mpr (Rat.floor_le _)
  have hi : x ≤ chop b x + 1 / 2 ^ b := by
    rw [chop, ← add_div, le_div_iff₀ (by positivity)]
    simpa only [Int.cast_add, Int.cast_one] using (Rat.lt_floor_add_one (x * 2 ^ b)).le
  rw [abs_of_nonpos (sub_nonpos.mpr (Rat.cast_le.mpr lo)), neg_sub, sub_le_iff_le_add']
  unfold unitError
  simpa using (Rat.cast_le (K := ℝ)).mpr hi

private def horner (b : ℕ) (z : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n+1, i => chop b (z / (2*i+1) + z ^ 2 * horner b z n (i+1))

private noncomputable def tail (z : ℝ) (n i : ℕ) :=
  ∑ k ∈ Finset.range n, z^(2*k+1) / (2*(k + (i : ℝ))+1)

private theorem tail_succ (z : ℝ) (n i : ℕ) :
    tail z (n+1) i = z / (2*i+1) + z ^ 2 * tail z n (i+1) := by
  rw [tail, Finset.sum_range_succ', add_comm, tail, Finset.mul_sum]
  congr 1
  · simp
  apply Finset.sum_congr rfl
  intro k _
  rw [show 2*(k+1)+1 = 2+(2*k+1) by omega, pow_add, mul_div_assoc']
  push_cast
  ring

private theorem horner_error (b : ℕ) {z : ℚ} (small : (z : ℝ) ^ 2 ≤ 1 / 8) (n i : ℕ) :
    |(horner b z n i : ℝ) - tail z n i| ≤ 2 * unitError b := by
  induction n generalizing i with
  | zero =>
    simp only [horner, tail, Finset.range_zero, Finset.sum_empty, Rat.cast_zero, sub_zero,
      abs_zero]
    exact mul_nonneg (by norm_num) (unitError_pos b).le
  | succ n ih =>
    let x := z / (2*i+1) + z ^ 2 * horner b z n (i+1)
    rw [horner, tail_succ]
    refine (abs_sub_le _ (x : ℝ) _).trans ((add_le_add (chop_error b x)
      (show |_ - _| ≤ 1 / 8 * (2 * unitError b) from ?_)).trans ?_)
    · dsimp only [x]
      push_cast
      rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul small (ih _) (abs_nonneg _) (by norm_num)
    · linarith only [unitError_pos b]

/-- Approximate a logarithm on `[1,2]`. Three output bits per term
suffice since the series argument has square at most `1 / 9`. -/
def logLocal (b : ℕ) (x : ℚ) : ℚ :=
  2 * horner b ((x-1)/(x+1)) ((b+2)/3) 0

private theorem rest {b n : ℕ} (hb : b ≤ 3 * n) {z : ℝ} (hz : |z| ≤ 1 / 3) :
    |z|^(2*n+1) / (1-z ^ 2) ≤ unitError b := by
  have small : z ^ 2 ≤ 1 / 8 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans (by norm_num)
  have h : |z|^(2*n) ≤ unitError b := by
    rw [pow_mul, sq_abs]
    refine (pow_le_pow_left₀ (sq_nonneg _) small n).trans (le_trans ?_ (unitError_anti hb))
    rw [unitError, pow_mul, div_pow, one_pow, show (2:ℝ) ^ 3 = 8 by norm_num]
  rw [div_le_iff₀ (by linarith only [small]), pow_succ]
  exact mul_le_mul h (by linarith only [hz, small]) (abs_nonneg _) (unitError_pos b).le

theorem logLocal_error (b : ℕ) {x : ℚ} (hx : x ∈ Icc (1 : ℚ) 2) :
    |(logLocal b x : ℝ) - log x| ≤ 6 * unitError b := by
  let z := (x-1)/(x+1)
  let n := (b+2)/3
  have lo : (1 : ℝ) ≤ x := by simpa using (Rat.cast_le (K := ℝ)).mpr hx.1
  have hi : (x : ℝ) ≤ 2 := by simpa using (Rat.cast_le (K := ℝ)).mpr hx.2
  have eq : (z : ℝ) = ((x : ℝ)-1)/(x+1) := by unfold z; push_cast; rfl
  have hz : |(z : ℝ)| ≤ 1 / 3 := by
    rw [eq, abs_le, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
    constructor <;> linarith
  have he : (1 + (z : ℝ))/(1 - z) = x := by
    rw [div_eq_iff (by linarith [(abs_le.mp hz).2] : (1 : ℝ) - z ≠ 0), eq]
    field_simp
    ring
  have small : (z : ℝ) ^ 2 ≤ 1 / 8 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans (by norm_num)
  have rem := (sum_range_sub_log_div_le (hz.trans_lt (by norm_num)) n).trans
    (rest (b := b) (by unfold n; omega) hz)
  have main := horner_error b small n 0
  rw [he] at rem
  simp only [tail, Nat.cast_zero, add_zero] at main
  change |((2 * horner b z n 0 : ℚ) : ℝ) - log x| ≤ _
  push_cast
  rw [abs_le] at main rem ⊢
  constructor <;> linarith only [main.1,main.2,rem.1,rem.2]

end Rati.Condensation.Bracket
