/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PrecisionSeries

/-!
# Arbitrary precision logarithms of positive rationals

Normalize the argument into the interval from one to two. The binary
length of the denominator bounds the number of doublings needed. Add
guard bits for the error in the multiple of log two.
-/

noncomputable section
namespace Rati.Condensation.Bracket
open Real Set

private def shifts : ℕ → ℚ → ℕ
  | 0, _ => 0
  | n+1, x => if x < 1 then shifts n (2*x) + 1 else 0

private theorem shifts_spec (n : ℕ) {x : ℚ} (lo : 1 ≤ 2 ^ n * x) (hi : x ≤ 2) :
    2^(shifts n x) * x ∈ Icc (1 : ℚ) 2 := by
  induction n generalizing x with
  | zero => simpa [shifts] using And.intro lo hi
  | succ n ih =>
    rw [shifts]
    split
    · rw [pow_succ, mul_assoc]
      rw [pow_succ, mul_assoc] at lo
      exact ih lo (by linarith)
    simpa using And.intro (by linarith : 1 ≤ x) hi

private theorem normalize {x : ℚ} (hx : 0 < x) (hi : x ≤ 2) :
    2^(shifts (x.den.log2+1) x) * x ∈ Icc (1 : ℚ) 2 := by
  apply shifts_spec _ _ hi
  have h : (x.den : ℚ) ≤ 2 ^ (x.den.log2+1) := by
    exact_mod_cast (Nat.lt_log2_self (n := x.den)).le
  have he : (x.den : ℚ) * x = x.num := by
    have m := (div_eq_iff (by exact_mod_cast x.den_nz : (x.den : ℚ) ≠ 0)).mp x.num_div_den
    exact (mul_comm _ _).trans m.symm
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hx.le)
  rw [he]
  exact_mod_cast (show (1 : ℤ) ≤ x.num from Rat.num_pos.mpr hx)

private def guardBits (s : ℕ) := (s+1).log2 + 4

private theorem guardBits_spec (s b : ℕ) :
    6 * unitError (b + guardBits s) + s * (6 * unitError (b + guardBits s)) ≤ unitError b := by
  have h : (s : ℝ) + 1 ≤ 2 ^ ((s+1).log2+1) := by
    exact_mod_cast (Nat.lt_log2_self (n := s+1)).le
  have ht : 6 + (s : ℝ)*6 ≤ 2 ^ guardBits s := by
    rw [guardBits, pow_add]
    rw [pow_succ] at h
    linarith only [h, Nat.cast_nonneg (α := ℝ) s]
  rw [unitError, unitError, pow_add]
  field_simp
  linarith only [ht]

private def logSmall (b : ℕ) (x : ℚ) : ℚ :=
  let s := shifts (x.den.log2+1) x
  let k := b + guardBits s
  logLocal k (2^s * x) - s * logLocal k 2

private theorem logSmall_error (b : ℕ) {x : ℚ} (hx : 0 < x) (hi : x ≤ 2) :
    |(logSmall b x : ℝ) - log x| ≤ unitError b := by
  let s := shifts (x.den.log2+1) x
  let k := b + guardBits s
  have h := logLocal_error k (normalize hx hi)
  have two := logLocal_error k (show (2 : ℚ) ∈ Icc 1 2 by norm_num)
  have hx' : (0 : ℝ) < x := Rat.cast_pos.mpr hx
  change |(logLocal k (2^s * x) : ℝ) - _| ≤ _ at h
  push_cast at h two
  rw [log_mul (by positivity) hx'.ne', log_pow] at h
  change |((logLocal k (2^s * x) - s * logLocal k 2 : ℚ) : ℝ) - log x| ≤ _
  push_cast
  have t := mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (α := ℝ) s)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s)] at t
  apply le_trans _ (guardBits_spec s b)
  change _ ≤ 6 * unitError k + s * (6 * unitError k)
  rw [abs_le] at h t ⊢
  constructor <;> linarith only [h.1,h.2,t.1,t.2]

/-- A rational approximation with absolute error at most `2⁻ᵇ`. -/
def logBits (b : ℕ) (x : ℚ) : ℚ :=
  if x ≤ 2 then logSmall b x else -logSmall b x⁻¹

theorem logBits_error (b : ℕ) {x : ℚ} (hx : 0 < x) :
    |(logBits b x : ℝ) - log x| ≤ unitError b := by
  rw [logBits]
  split
  · exact logSmall_error b hx ‹_›
  have h := logSmall_error b (inv_pos.mpr hx) (by rw [inv_le_iff_one_le_mul₀ hx]; linarith)
  rw [Rat.cast_inv, log_inv, sub_neg_eq_add] at h
  rw [Rat.cast_neg, neg_sub_left, abs_neg, add_comm]
  exact h

/-- A contribution to Shannon entropy, including zero mass. -/
def atomBits (b : ℕ) (x : ℚ) := -x * logBits b x

/-- Binary entropy in nats, with both endpoints included. -/
def binaryBits (b : ℕ) (x : ℚ) := atomBits b x + atomBits b (1-x)

theorem atomBits_error (b : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    |(atomBits b x : ℝ) - negMulLog x| ≤ x * unitError b := by
  rcases hx.eq_or_lt with rfl | h
  · simp [atomBits]
  have p : 0 ≤ (x : ℝ) := (Rat.cast_pos.mpr h).le
  rw [atomBits, Rat.cast_mul, Rat.cast_neg, negMulLog, ← mul_sub, abs_mul, abs_neg,
    abs_of_nonneg p]
  exact mul_le_mul_of_nonneg_left (logBits_error b h) p

theorem binaryBits_error (b : ℕ) {x : ℚ} (hx : x ∈ Icc (0 : ℚ) 1) :
    |(binaryBits b x : ℝ) - binEntropy x| ≤ unitError b := by
  have h := atomBits_error b (sub_nonneg.mpr hx.2)
  rw [Rat.cast_sub, Rat.cast_one] at h
  rw [binaryBits, Rat.cast_add, binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (atomBits_error b hx.1) h).trans ?_)
  linarith

end Rati.Condensation.Bracket
