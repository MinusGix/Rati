/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Analysis over Linearly Ordered Fields (`ℝ`-Free)

Domain-independent ordered-field tools used across Rati without invoking real numbers `ℝ`, `log`,
or `exp`:

1. **§1 Continuous Piecewise-Linear Threshold Ramps**:
   `ctsIndGt`, `ctsIndLt`, `ctsIndBetween` and their clamping / positivity lemmas.
2. **§2 Closed-Form Dyadic Geometric Sums**:
   `sum_half_pow_succ`, `sum_succ_mul_half_pow_succ`, `sum_succ_mul_half_pow_succ_lt_two`.
3. **§3 Purely Algebraic Kelly / Bernoulli Product Divergence**:
   `one_add_zpow_le_one_add` and `prod_one_add_unbounded_of_sum_unbounded` — proving unbounded
   growth of `∏ (1 + x_j)` from unboundedness of `∑ (x_j - 2 x_j²)` over any linearly ordered
   `FloorRing` field `R` (e.g., `ℚ`).
-/

namespace Rati.Math

/-! ### §1 Continuous Piecewise-Linear Threshold Ramps -/

section PiecewiseLinear

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Continuous piecewise-linear threshold indicator `Ind_δ(x > y)`:
`0` for `x ≤ y`, linear `(x - y) / δ` on `[y, y + δ]`, and `1` for `y + δ ≤ x`. -/
def ctsIndGt (δ x y : R) : R :=
  max 0 (min 1 ((x - y) / δ))

/-- Continuous piecewise-linear threshold indicator `Ind_δ(x < y) := Ind_δ(y > x)`. -/
def ctsIndLt (δ x y : R) : R :=
  ctsIndGt δ y x

/-- Continuous piecewise-linear interval indicator `Ind_δ(a < x < b)`. -/
def ctsIndBetween (δ a b x : R) : R :=
  min (ctsIndGt δ x a) (ctsIndLt δ x b)

omit [IsStrictOrderedRing R] in
theorem ctsIndGt_nonneg (δ x y : R) : 0 ≤ ctsIndGt δ x y :=
  le_max_left _ _

theorem ctsIndGt_le_one (δ x y : R) : ctsIndGt δ x y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem ctsIndGt_eq_zero_of_le {δ x y : R} (hδ : 0 < δ) (h : x ≤ y) :
    ctsIndGt δ x y = 0 := by
  unfold ctsIndGt
  have hdiv : (x - y) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le
  have hmin : min 1 ((x - y) / δ) ≤ 0 := (min_le_right _ _).trans hdiv
  exact max_eq_left hmin

theorem ctsIndGt_eq_one_of_ge {δ x y : R} (hδ : 0 < δ) (h : y + δ ≤ x) :
    ctsIndGt δ x y = 1 := by
  unfold ctsIndGt
  have hdiv : 1 ≤ (x - y) / δ := (one_le_div hδ).mpr (by linarith)
  rw [min_eq_left hdiv, max_eq_right zero_le_one]

theorem lt_of_ctsIndGt_pos {δ x y : R} (hδ : 0 < δ) (h : 0 < ctsIndGt δ x y) :
    y < x := by
  by_contra hle
  push Not at hle
  rw [ctsIndGt_eq_zero_of_le hδ hle] at h
  exact lt_irrefl 0 h

omit [IsStrictOrderedRing R] in
theorem ctsIndBetween_nonneg (δ a b x : R) : 0 ≤ ctsIndBetween δ a b x :=
  le_min (ctsIndGt_nonneg _ _ _) (ctsIndGt_nonneg _ _ _)

theorem ctsIndBetween_le_one (δ a b x : R) : ctsIndBetween δ a b x ≤ 1 :=
  (min_le_left _ _).trans (ctsIndGt_le_one _ _ _)

theorem mem_Ioo_of_ctsIndBetween_pos {δ a b x : R} (hδ : 0 < δ)
    (h : 0 < ctsIndBetween δ a b x) : a < x ∧ x < b :=
  ⟨lt_of_ctsIndGt_pos hδ (lt_of_lt_of_le h (min_le_left _ _)),
    lt_of_ctsIndGt_pos hδ (lt_of_lt_of_le h (min_le_right _ _))⟩

end PiecewiseLinear

/-! ### §2 Closed-Form Dyadic Geometric Sums -/

section DyadicSums

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Closed-form finite geometric sum: `∑_{n=0}^{N} (1/2)^(n+1) = 1 - (1/2)^(N+1)`. -/
theorem sum_half_pow_succ (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((1 / 2 : R)) ^ (n + 1) = 1 - ((1 / 2 : R)) ^ (N + 1) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Closed-form weighted geometric sum:
`∑_{b=0}^{m} (b + 1) * (1/2)^(b+1) = 2 - (m + 3) * (1/2)^(m+1)`. -/
theorem sum_succ_mul_half_pow_succ (m : ℕ) :
    ∑ b ∈ Finset.range (m + 1), ((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1) =
      2 - ((m + 3 : ℕ) : R) * ((1 / 2 : R)) ^ (m + 1) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_succ_mul_half_pow_succ_lt_two (m : ℕ) :
    ∑ b ∈ Finset.range (m + 1), ((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1) < 2 := by
  rw [sum_succ_mul_half_pow_succ]
  have hpos : (0 : R) < ((m + 3 : ℕ) : R) * ((1 / 2 : R)) ^ (m + 1) :=
    mul_pos (by positivity) (pow_pos (by norm_num) _)
  linarith

end DyadicSums

/-! ### §3 Purely Algebraic Kelly / Bernoulli Product Divergence -/

section AlgebraicKelly

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Purely Algebraic Kelly Single-Step Bound (No `log`/`exp`/`ℝ`)**:
For any `x ≥ -1/2`, `t > 0`, and integer `z : ℤ` with `z * t ≤ x - 2 * x^2`,
we have `(1 + t) ^ z ≤ 1 + x`. -/
theorem one_add_zpow_le_one_add {x t : R} {z : ℤ}
    (hx_lo : -(1 / 2 : R) ≤ x) (ht : 0 < t)
    (hz : (z : R) * t ≤ x - 2 * x ^ 2) :
    (1 + t) ^ z ≤ 1 + x := by
  let y : R := x - 2 * x ^ 2
  have hprod : 1 ≤ (1 + x) * (1 - y) := by
    have hfact : (1 + x) * (1 - y) = 1 + x ^ 2 * (1 + 2 * x) := by dsimp [y]; ring
    rw [hfact]
    have hnn : 0 ≤ x ^ 2 * (1 + 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    linarith
  have h1x_pos : 0 < 1 + x := by linarith
  have h1y_pos : 0 < 1 - y := by
    by_contra hle
    push Not at hle
    have : (1 + x) * (1 - y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1x_pos.le hle
    linarith
  have hinv_le : 1 / (1 - y) ≤ 1 + x := (div_le_iff₀ h1y_pos).mpr (by linarith)
  have h1t_pos : 0 < 1 + t := by linarith
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    have hnt : (n : R) * t ≤ y := by simpa using hz
    have hfrac_le : t / (1 + t) ≤ t := div_le_self ht.le (by linarith)
    have hfrac_le1 : t / (1 + t) ≤ 1 := (div_le_one h1t_pos).mpr (by linarith)
    have hbern : 1 - (n : R) * (t / (1 + t)) ≤ (1 - t / (1 + t)) ^ n := by
      have h := one_add_mul_le_pow (a := -(t / (1 + t))) (by linarith) n
      simpa [sub_eq_add_neg, mul_neg] using h
    have h1sub : 1 - t / (1 + t) = 1 / (1 + t) := by
      field_simp [ne_of_gt h1t_pos]
      ring
    rw [h1sub, one_div, inv_pow] at hbern
    have hle_inv : 1 - y ≤ ((1 + t) ^ n)⁻¹ := by
      have h1 : (n : R) * (t / (1 + t)) ≤ (n : R) * t :=
        mul_le_mul_of_nonneg_left hfrac_le (Nat.cast_nonneg n)
      linarith
    have hpow_pos : 0 < (1 + t) ^ n := pow_pos h1t_pos n
    have hstep : (1 + t) ^ n ≤ 1 / (1 - y) := by
      rw [le_div_iff₀ h1y_pos]
      have h := mul_le_mul_of_nonneg_left hle_inv hpow_pos.le
      rwa [mul_inv_cancel₀ (ne_of_gt hpow_pos)] at h
    exact hstep.trans hinv_le
  | negSucc n =>
    simp only [zpow_negSucc]
    have hnt : -((n + 1 : ℕ) : R) * t ≤ y := by
      have hcast : ((Int.negSucc n : ℤ) : R) = -((n + 1 : ℕ) : R) := by
        simp [Int.cast_negSucc]
      rwa [hcast] at hz
    have hbern : 1 + ((n + 1 : ℕ) : R) * t ≤ (1 + t) ^ (n + 1) := by
      have h := one_add_mul_le_pow (a := t) (by linarith) (n + 1)
      simpa using h
    have hle_pow : 1 - y ≤ (1 + t) ^ (n + 1) := by linarith
    have hstep : ((1 + t) ^ (n + 1))⁻¹ ≤ 1 / (1 - y) := by
      rw [one_div]
      exact inv_anti₀ h1y_pos hle_pow
    exact hstep.trans hinv_le

/-- **Purely Algebraic Kelly Wealth Divergence Theorem (`ℚ`-Native, No `log`/`exp`/`ℝ`)**:
If `x j ≥ -1 / 2` for all `j` and the quadratic-penalized sum `∑_{j < k} (x j - 2 * (x j)^2)`
is unbounded above, then the multiplicative product `∏_{j < k} (1 + x j)` is unbounded above. -/
theorem prod_one_add_unbounded_of_sum_unbounded [FloorRing R]
    {x : ℕ → R} (hx : ∀ j, -(1 / 2 : R) ≤ x j)
    (hunb : ∀ B : R, ∃ k : ℕ, B < ∑ j ∈ Finset.range k, (x j - 2 * (x j) ^ 2)) :
    ∀ M : R, ∃ k : ℕ, M < ∏ j ∈ Finset.range k, (1 + x j) := by
  intro M
  let B : R := max M 0 + 1
  obtain ⟨k, hk⟩ := hunb B
  refine ⟨k, ?_⟩
  let t : R := 1 / (2 * ((k + 1 : ℕ) : R))
  have hk1_pos : (0 : R) < ((k + 1 : ℕ) : R) := by positivity
  have ht : 0 < t := div_pos zero_lt_one (by linarith)
  have hkt : (k : R) * t ≤ 1 / 2 := by
    dsimp [t]
    rw [mul_one_div, div_le_iff₀ (by linarith : (0 : R) < 2 * ((k + 1 : ℕ) : R))]
    push_cast
    linarith
  let z : ℕ → ℤ := fun j => ⌊(x j - 2 * (x j) ^ 2) / t⌋
  have hz_le : ∀ j, (z j : R) * t ≤ x j - 2 * (x j) ^ 2 := fun j =>
    (le_div_iff₀ ht).mp (Int.floor_le _)
  have hz_gt : ∀ j, x j - 2 * (x j) ^ 2 - t < (z j : R) * t := by
    intro j
    have hlt := Int.lt_floor_add_one ((x j - 2 * (x j) ^ 2) / t)
    have h1 := (div_lt_iff₀ ht).mp hlt
    dsimp [z]
    linarith
  have hprod_ge : (1 + t) ^ (∑ j ∈ Finset.range k, z j) ≤ ∏ j ∈ Finset.range k, (1 + x j) := by
    have h1t_ne : (1 + t : R) ≠ 0 := ne_of_gt (by linarith)
    have hpow_sum : ∀ m,
        (1 + t) ^ (∑ j ∈ Finset.range m, z j) = ∏ j ∈ Finset.range m, (1 + t) ^ (z j) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.prod_range_succ, zpow_add₀ h1t_ne, ih]
    rw [hpow_sum k]
    have hprod_le : ∀ m,
        ∏ j ∈ Finset.range m, (1 + t) ^ (z j) ≤ ∏ j ∈ Finset.range m, (1 + x j) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (one_add_zpow_le_one_add (hx m) ht (hz_le m))
          (zpow_nonneg (by linarith) _) (Finset.prod_nonneg fun j _ => by linarith [hx j])
    exact hprod_le k
  have hZ_mul : B - 1 / 2 < ((∑ j ∈ Finset.range k, z j : ℤ) : R) * t := by
    have hsum_gt : ∑ j ∈ Finset.range k, (x j - 2 * (x j) ^ 2 - t) ≤
        ∑ j ∈ Finset.range k, (z j : R) * t :=
      Finset.sum_le_sum fun j _ => (hz_gt j).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul] at hsum_gt
    rw [Int.cast_sum]
    linarith
  have hZ_pos : (0 : ℤ) ≤ ∑ j ∈ Finset.range k, z j := by
    have hposR : (0 : R) < ((∑ j ∈ Finset.range k, z j : ℤ) : R) * t := by
      have : (0 : R) ≤ max M 0 := le_max_right _ _
      dsimp [B] at hZ_mul
      linarith
    have hZ_R : (0 : R) < ((∑ j ∈ Finset.range k, z j : ℤ) : R) :=
      pos_of_mul_pos_left hposR ht.le
    exact_mod_cast hZ_R.le
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hZ_pos
  have hbern : 1 + (n : R) * t ≤ (1 + t) ^ n := by
    have h := one_add_mul_le_pow (a := t) (by linarith) n
    simpa using h
  have hZ_eq : (1 + t) ^ (∑ j ∈ Finset.range k, z j) = (1 + t) ^ n := by
    rw [hn, zpow_natCast]
  have hnt_gt : B - 1 / 2 < (n : R) * t := by
    have hcast : ((∑ j ∈ Finset.range k, z j : ℤ) : R) = (n : R) := by rw [hn]; simp
    rwa [← hcast]
  have hM_le : M ≤ max M 0 := le_max_left _ _
  dsimp [B] at hnt_gt
  linarith [hprod_ge, hZ_eq, hbern]

end AlgebraicKelly

end Rati.Math
