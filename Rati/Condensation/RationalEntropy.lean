/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BinaryRecord

/-!
# Rational entropy bounds

Small certificates for strict comparisons of finite entropies. Use the
logarithm series at (x-1)/(x+1), after scaling by a power of two. This
works even for the large rational denominators in the parity threshold.
-/

namespace Rati.Condensation.Bracket
open Real

structure Bounds where
  lo : ℚ
  hi : ℚ

def Holds (a : Bounds) (x : ℝ) := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def add (a b : Bounds) : Bounds := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Bounds) : Bounds := ⟨-a.hi, -a.lo⟩
def scale (k : ℚ) (a : Bounds) : Bounds := ⟨k * a.lo, k * a.hi⟩

variable {a b : Bounds} {x y : ℝ}

theorem Holds.add (ha : Holds a x) (hb : Holds b y) : Holds (add a b) (x + y) := by
  simpa only [Holds, Bracket.add, Rat.cast_add] using
    And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem Holds.neg (ha : Holds a x) : Holds (neg a) (-x) := by
  simpa only [Holds, Bracket.neg, Rat.cast_neg] using
    And.intro (neg_le_neg ha.2) (neg_le_neg ha.1)

theorem Holds.scale (ha : Holds a x) {k : ℚ} (hk : 0 ≤ k) :
    Holds (scale k a) ((k : ℝ) * x) := by
  have pos : (0 : ℝ) ≤ k := by exact_mod_cast hk
  simpa only [Holds, Bracket.scale, Rat.cast_mul] using
    And.intro (mul_le_mul_of_nonneg_left ha.1 pos) (mul_le_mul_of_nonneg_left ha.2 pos)

theorem Holds.lt (ha : Holds a x) (hb : Holds b y) (h : a.hi < b.lo) : x < y :=
  lt_of_le_of_lt ha.2 (lt_of_lt_of_le (Rat.cast_lt.mpr h) hb.1)

private def series (z : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => series z n + z^(2*n+1) / (2 * n + 1)

private theorem series_eq (z : ℚ) (n : ℕ) :
    (series z n : ℝ) = ∑ i ∈ Finset.range n, (z : ℝ) ^ (2*i+1) / (2 * (i : ℝ) + 1) := by
  induction n with
  | zero => simp [series]
  | succ n ih => simp only [series, Finset.sum_range_succ, Rat.cast_add, ih, Rat.cast_div,
      Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]

/-- Use this form near one when subtracting close logarithms.
Rounding each logarithm separately can erase a small difference. -/
def directLog (x : ℚ) : Bounds :=
  let z := (x-1)/(x+1)
  let s := series z 20
  let e := |z|^41 / (1-z^2)
  ⟨2*(s-e), 2*(s+e)⟩

theorem directLog_spec {q : ℚ} (hq : 0 < q) : Holds (directLog q) (log q) := by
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
  have rem := abs_le.mp (sum_range_sub_log_div_le h 20)
  rw [he, ← series_eq] at rem
  change ((2*(series z 20 - |z|^41 / (1-z^2)) : ℚ) : ℝ) ≤ _ ∧
    _ ≤ ((2*(series z 20 + |z|^41 / (1-z^2)) : ℚ) : ℝ)
  push_cast
  norm_num only [show 2 * 20 + 1 = 41 by rfl] at rem
  constructor <;> linarith only [rem.1, rem.2]

-- Truncate denominator growth between logarithms. Round outwards.
private def round (a : Bounds) : Bounds :=
  let k : ℚ := 10^21
  ⟨(k*a.lo).floor / k, ((k*a.hi).floor + 1 : ℤ) / k⟩

private theorem round_spec (ha : Holds a x) : Holds (round a) x := by
  let k : ℚ := 10^21
  have lo : (round a).lo ≤ a.lo :=
    (div_le_iff₀ (by norm_num : (0 : ℚ) < k)).mpr (by rw [mul_comm]; exact Rat.floor_le _)
  have hi : a.hi ≤ (round a).hi :=
    (le_div_iff₀ (by norm_num : (0 : ℚ) < k)).mpr (by
      rw [mul_comm]
      exact (Rat.lt_floor_add_one _).le)
  exact ⟨(Rat.cast_le.mpr lo).trans ha.1, ha.2.trans (Rat.cast_le.mpr hi)⟩

-- Any shift gives a valid bound. Use the bit lengths to keep the series
-- argument in [1,2] even for one atom in a very large uniform alphabet.
private def shift (q : ℚ) : ℕ :=
  let k := q.den.log2 - q.num.natAbs.log2
  if 2^k * q < 1 then k + 1 else k

def ln (q : ℚ) : Bounds :=
  let n := shift q
  round (add (directLog (2^n*q)) (neg (scale n (directLog 2))))

theorem ln_spec {q : ℚ} (hq : 0 < q) : Holds (ln q) (log q) := by
  let n := shift q
  have h := (directLog_spec (show 0 < 2^n*q by positivity)).add
    (((directLog_spec (by norm_num : (0 : ℚ) < 2)).scale (Nat.cast_nonneg n)).neg)
  push_cast at h
  rw [log_mul (by positivity) (Rat.cast_pos.mpr hq).ne', log_pow, add_comm, ← add_assoc,
    neg_add_cancel, zero_add] at h
  exact round_spec h

def atom (q : ℚ) := scale q (neg (ln q))

theorem atom_spec {q : ℚ} (hq : 0 < q) : Holds (atom q) (negMulLog q) := by
  simpa only [atom, negMulLog, mul_neg, neg_mul] using (ln_spec hq).neg.scale hq.le

def binary (q : ℚ) := add (atom q) (atom (1-q))

theorem binary_spec {q : ℚ} (h : q ∈ Set.Ioo (0 : ℚ) 1) :
    Holds (binary q) (binEntropy q) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simpa only [binary, Rat.cast_sub, Rat.cast_one] using
    (atom_spec h.1).add (atom_spec (sub_pos.mpr h.2))

end Rati.Condensation.Bracket
