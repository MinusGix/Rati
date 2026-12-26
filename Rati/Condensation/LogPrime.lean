/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.LogRelation
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Prime exponents of rational probabilities and their complements
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.LogRelation
open Real Set

variable {ℓ : ℕ} {a b : ℚ}

@[simp] theorem ord_one (ℓ : ℕ) : ord ℓ 1 = 0 := by simp [ord]

theorem ord_two (ℓ : ℕ) : 0 ≤ ord ℓ 2 := by
  have h : 0 ≤ ord ℓ ((2 : ℕ) : ℚ) := by rw [ord,padicValRat.of_nat]; positivity
  simpa using h

theorem ord_int {a : ℚ} (ha : ∃ z : ℤ, a = z) (h : 0 < a) :
    0 ≤ ord ℓ a ∧ ord ℓ a < a := by
  obtain ⟨z,rfl⟩ := ha
  have hz : 0 < z := by exact_mod_cast h
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hz.le
  simp only [ord,Int.cast_natCast,padicValRat.of_nat]
  have k : multiplicity ℓ n < n := by
    have w : 0 < n := by exact_mod_cast hz
    by_cases t : ℓ ≤ 1
    · interval_cases ℓ <;> simp [w]
    nlinarith only [w,mul_multiplicity_le (p := ℓ) (n := n),
      Nat.mul_le_mul_right (multiplicity ℓ n) (show 2 ≤ ℓ by omega)]
  exact ⟨by positivity,by exact_mod_cast k⟩

theorem ord_diff (h : ord ℓ a < ord ℓ b) :
    0 ≤ ord ℓ (ord ℓ b - ord ℓ a) ∧ ord ℓ (ord ℓ b - ord ℓ a) < ord ℓ b - ord ℓ a :=
  ord_int ⟨padicValRat ℓ b - padicValRat ℓ a,by simp [ord]⟩ (sub_pos.mpr h)

/-- A proper positive fraction has a prime in its reduced denominator. -/
theorem denominator {x : ℚ} (h : x ∈ Ioo (0 : ℚ) 1) :
    ∃ ℓ, ℓ.Prime ∧ ord ℓ x < 0 := by
  have ne : x.den ≠ 1 := by
    intro e
    have a := h.2
    rw [← Rat.intCast_num_of_den_eq_one e] at a
    have b : x.num < 1 := by exact_mod_cast a
    have c := Rat.num_pos.mpr h.1
    omega
  obtain ⟨ℓ,prime,dvd⟩ := Nat.exists_prime_and_dvd ne
  have : Fact ℓ.Prime := ⟨prime⟩
  have no : ¬ ℓ ∣ x.num.natAbs := by
    intro k
    exact prime.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd k dvd)
  have big : multiplicity ℓ x.den ≠ 0 := (dvd_iff_multiplicity_ne_zero x.den_nz).mp dvd
  refine ⟨ℓ,prime,?_⟩
  rw [ord,padicValRat_def,padicValInt,multiplicity_eq_zero_of_not_dvd no]
  exact_mod_cast (show (0 : ℤ) - multiplicity ℓ x.den < 0 by omega)

variable [Fact ℓ.Prime]

theorem ord_mul (ha : a ≠ 0) (hb : b ≠ 0) :
    ord ℓ (a*b) = ord ℓ a + ord ℓ b := by simp [ord,padicValRat.mul ha hb]

theorem ord_sub (ha : a ≠ 0) (hb : b ≠ 0) (ab : a - b ≠ 0)
    (ne : ord ℓ a ≠ ord ℓ b) :
    ord ℓ (a-b) = min (ord ℓ a) (ord ℓ b) := by
  have neq : padicValRat ℓ a ≠ padicValRat ℓ (-b) := by simpa [ord] using ne
  rw [sub_eq_add_neg] at ab ⊢
  rw [ord,padicValRat.add_eq_min ab ha (neg_ne_zero.mpr hb) neq,padicValRat.neg]
  simp [ord]

theorem ord_add (ha : a ≠ 0) (hb : b ≠ 0) (ab : a + b ≠ 0)
    (ne : ord ℓ a ≠ ord ℓ b) :
    ord ℓ (a+b) = min (ord ℓ a) (ord ℓ b) := by
  simpa [ord] using ord_sub (ℓ := ℓ) ha (neg_ne_zero.mpr hb) (by simpa)
    (by simpa [ord] using ne)

theorem complement {p : ℚ} (hp : p ∈ Ioo (0 : ℚ) 1) (neg : ord ℓ p < 0) :
    ord ℓ (1-p) = ord ℓ p := by
  rw [ord_sub one_ne_zero hp.1.ne' (sub_pos.mpr hp.2).ne' (by simpa using neg.ne'),
    ord_one,min_eq_right neg.le]

theorem complement_zero {p : ℚ} (hp : p ∈ Ioo (0 : ℚ) 1) (pos : 0 < ord ℓ p) :
    ord ℓ (1-p) = 0 := by
  rw [ord_sub one_ne_zero hp.1.ne' (sub_pos.mpr hp.2).ne' (by simpa using pos.ne),
    ord_one,min_eq_left pos.le]

theorem complement_nonneg {p : ℚ} (hp : p ∈ Ioo (0 : ℚ) 1) (pos : 0 ≤ ord ℓ p) :
    0 ≤ ord ℓ (1-p) := by
  have a := @padicValRat.min_le_padicValRat_add ℓ _ 1 (-p)
    (by rw [← sub_eq_add_neg]; exact (sub_pos.mpr hp.2).ne')
  simp only [ord] at *
  simp only [padicValRat.one,padicValRat.neg,← sub_eq_add_neg] at a
  exact_mod_cast (le_trans (le_min le_rfl (by exact_mod_cast pos : 0 ≤ padicValRat ℓ p)) a)

theorem binary_neg {p : ℚ} (hp : p ∈ Ioo (0 : ℚ) 1) (neg : ord ℓ p < 0) :
    binary ℓ p = -ord ℓ p := by rw [binary,complement hp neg]; ring

theorem binary_bound {p : ℚ} (hp : p ∈ Ioo (0 : ℚ) 1) (pos : 0 ≤ ord ℓ p) :
    binary ℓ p ≤ -p * ord ℓ p := by
  unfold binary
  linarith only [mul_nonneg (sub_pos.mpr hp.2).le (complement_nonneg hp pos)]

theorem binary_pos {p : ℚ} (hp : p ∈ Ioo (0 : ℚ) 1) (pos : 0 < ord ℓ p) :
    binary ℓ p = -p * ord ℓ p := by rw [binary,complement_zero hp pos]; ring

end Rati.Condensation.LogRelation
