/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RationalEntropy

/-!
# A compact logarithm calculation for large price certificates

Combining the odd powers over a single denominator lets the kernel
do the polynomial evaluation with integers. This avoids normalizing
a rational fraction after every monomial.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Fast
open Real Set Rati.Learning

open Rati.Condensation.Bracket

/-- Odd powers in the atanh series with a single denominator. -/
private def poly (a b : ℤ) :=
  Rat.divInt (316234143225 * a ^ 1 * b ^ 22 +
    105411381075 * a ^ 3 * b ^ 20 +
    63246828645 * a ^ 5 * b ^ 18 +
    45176306175 * a ^ 7 * b ^ 16 +
    35137127025 * a ^ 9 * b ^ 14 +
    28748558475 * a ^ 11 * b ^ 12 +
    24325703325 * a ^ 13 * b ^ 10 +
    21082276215 * a ^ 15 * b ^ 8 +
    18602008425 * a ^ 17 * b ^ 6 +
    16643902275 * a ^ 19 * b ^ 4 +
    15058768725 * a ^ 21 * b ^ 2 +
    13749310575 * a ^ 23 * b ^ 0) (316234143225 * b ^ 23)

private theorem poly_eq (a b : ℤ) (hb : 0 < b) :
    (poly a b : ℝ) =
      ∑ i ∈ Finset.range 12, ((a:ℝ)/b) ^ (2*i+1) / (2 * (i:ℝ) + 1) := by
  rw [poly,Rat.cast_divInt]
  have h : (0:ℝ) < b := by exact_mod_cast hb
  norm_num [Finset.sum_range_succ]
  field_simp
  ring

def localLog (q : ℚ) : Bounds :=
  let z := (q-1)/(q+1)
  let s := poly z.num z.den
  let e := |z|^25 / (1-z^2)
  ⟨2*(s-e), 2*(s+e)⟩

theorem localLog_spec {q : ℚ} (hq : 0 < q) : Holds (localLog q) (log q) := by
  let z := (q-1)/(q+1)
  have pos : (0 : ℝ) < q := Rat.cast_pos.mpr hq
  have eq : (z : ℝ) = ((q : ℝ)-1)/(q+1) := by unfold z; push_cast; rfl
  have h : |(z : ℝ)| < 1 := by
    rw [eq, abs_lt, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> linarith
  have he : (1 + (z : ℝ))/(1 - z) = q := by
    rw [div_eq_iff (by linarith [(abs_lt.mp h).2] : (1 : ℝ) - z ≠ 0), eq]
    field_simp
    ring
  have s := poly_eq z.num z.den (by exact_mod_cast z.den_pos)
  have id : (z.num:ℝ)/(z.den:ℝ) = z := by exact_mod_cast z.num_div_den
  simp only [Int.cast_natCast,id] at s
  have rem := abs_le.mp (sum_range_sub_log_div_le h 12)
  rw [he, ← s] at rem
  change ((2*(poly z.num z.den - |z|^25 / (1-z^2)) : ℚ) : ℝ) ≤ _ ∧
    _ ≤ ((2*(poly z.num z.den + |z|^25 / (1-z^2)) : ℚ) : ℝ)
  push_cast
  norm_num only [show 2 * 12 + 1 = 25 by rfl] at rem
  constructor <;> linarith only [rem.1, rem.2]

private def two : Bounds := ⟨0.69314718055994, 0.69314718055995⟩

private theorem two_spec : Holds two (log 2) := by
  have a := ln_spec (show (0 : ℚ) < 2 by decide +kernel)
  norm_num only [Rat.cast_ofNat] at a
  exact ⟨(Rat.cast_le.mpr (show two.lo ≤ (Bracket.ln 2).lo by decide +kernel)).trans a.1,
    a.2.trans (Rat.cast_le.mpr (show (Bracket.ln 2).hi ≤ two.hi by decide +kernel))⟩

private def outward (a : Bounds) : Bounds :=
  let k : ℚ := 10^12
  ⟨(k*a.lo).floor / k, ((k*a.hi).floor + 1 : ℤ) / k⟩

private theorem outward_spec {a : Bounds} {x : ℝ} (ha : Holds a x) : Holds (outward a) x := by
  let k : ℚ := 10^12
  have lo : (outward a).lo ≤ a.lo :=
    (div_le_iff₀ (by norm_num : (0 : ℚ) < k)).mpr (by rw [mul_comm]; exact Rat.floor_le _)
  have hi : a.hi ≤ (outward a).hi :=
    (le_div_iff₀ (by norm_num : (0 : ℚ) < k)).mpr (by
      rw [mul_comm]
      exact (Rat.lt_floor_add_one _).le)
  exact ⟨(Rat.cast_le.mpr lo).trans ha.1, ha.2.trans (Rat.cast_le.mpr hi)⟩

/-- Shift once, then reduce both endpoint denominators. -/
def logs (q : ℚ) : Bounds :=
  let k := q.den.log2 - q.num.natAbs.log2
  let n := if 2^k*q < 1 then k + 1 else k
  outward (add (localLog (2^n*q)) (neg (Bracket.scale n two)))

theorem logs_spec {q : ℚ} (hq : 0 < q) : Holds (logs q) (log q) := by
  let k := q.den.log2 - q.num.natAbs.log2
  let n := if 2^k*q < 1 then k + 1 else k
  have h := (localLog_spec (show 0 < 2^n*q by positivity)).add
    ((two_spec.scale (Nat.cast_nonneg n)).neg)
  push_cast at h
  rw [log_mul (by positivity) (Rat.cast_pos.mpr hq).ne', log_pow, add_comm, ← add_assoc,
    neg_add_cancel, zero_add] at h
  exact outward_spec h

def atomLog (q : ℚ) := Bracket.scale q (neg (logs q))

theorem part_spec {q : ℚ} (hq : 0 < q) : Holds (atomLog q) (negMulLog q) := by
  simpa only [atomLog,negMulLog,mul_neg,neg_mul] using (logs_spec hq).neg.scale hq.le

def binaryLog (q : ℚ) := add (atomLog q) (atomLog (1-q))

theorem bit_spec {q : ℚ} (h : q ∈ Ioo (0 : ℚ) 1) : Holds (binaryLog q) (binEntropy q) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simpa only [binaryLog,Rat.cast_sub,Rat.cast_one] using
    (part_spec h.1).add (part_spec (sub_pos.mpr h.2))

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Fast
