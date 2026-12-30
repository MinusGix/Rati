/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalCardinalityDyadic
import Rati.LogicalInduction.UniversalFundingGap

/-!
# Finite solutions of a missing ratio

In an incomplete Archimedean ordered field, approach a missing least
upper bound to within the square of the dyadic radius. No element of
the field tracks the approximations within a fixed multiple of that
radius. Every finite prefix nevertheless admits a bounded solution of
the comparison equations, with uniformly controlled drift.
-/

namespace Rati.LogicalInduction.Universal.MissingRatio

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

abbrev r := Dyadic.radius R

theorem r_pos (i : ℕ) : 0 < r R i := Dyadic.radius_pos i

theorem r_le_one (i : ℕ) : r R i ≤ 1 :=
  pow_le_one₀ (by norm_num : (0 : R) ≤ 1 / 2) (by norm_num)

theorem r_anti : Antitone (r R) :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

variable {R}

private noncomputable def cut (gap : ¬ HasSuprema R) :=
  (FundingGap.missing_family gap).choose

variable [Archimedean R] (gap : ¬ HasSuprema R)

private theorem approx (k : ℕ) :
    ∃ a ∈ (cut gap).points, ∀ b ∈ (cut gap).points, b ≤ a + r R k * r R k / 2 :=
  near_max (cut gap).live ⟨2 / 3, fun _ h => (cut gap).upper _ h⟩
    (by have := r_pos R k; positivity)

noncomputable def c (k : ℕ) : R := (approx gap k).choose

private theorem inside (k : ℕ) : c gap k ∈ (cut gap).points :=
  (approx gap k).choose_spec.1

private theorem above (k : ℕ) : ∀ b ∈ (cut gap).points, b ≤ c gap k + r R k * r R k / 2 :=
  (approx gap k).choose_spec.2

theorem c_bound (k : ℕ) : |c gap k| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [(cut gap).lower _ (inside gap k), (cut gap).upper _ (inside gap k)]

theorem c_close {k i : ℕ} (h : k ≤ i) : |c gap i - c gap k| ≤ r R k * r R k / 2 := by
  rw [abs_le]
  have scale := mul_self_le_mul_self (r_pos R i).le (r_anti R h)
  constructor <;> linarith [above gap i _ (inside gap k), above gap k _ (inside gap i)]

/-- Any fixed-multiple approximation would be a least upper bound. -/
theorem c_missing (z t : R) (pos : 0 < t) : ∃ k, r R k * t < |z - c gap k| := by
  by_contra! small
  have tiny {u : R} (hu : 0 < u) : ∃ k, r R k * (t + 1) < u := by
    have ht : 0 < t + 1 := by positivity
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hu ht) (by norm_num : (1/2 : R) < 1)
    exact ⟨k, (lt_div_iff₀ ht).mp hk⟩
  apply (FundingGap.missing_family gap).choose_spec
  refine ⟨z, ?_, ?_⟩
  · intro b hb
    by_contra! lt
    obtain ⟨k, hk⟩ := tiny (sub_pos.mpr lt)
    have sq := mul_le_mul_of_nonneg_left (r_le_one R k) (r_pos R k).le
    linarith [(abs_le.mp (small k)).1, above gap k _ hb, r_pos R k]
  intro b hb
  by_contra! lt
  obtain ⟨k, hk⟩ := tiny (sub_pos.mpr lt)
  linarith [(abs_le.mp (small k)).2, hb (inside gap k), r_pos R k]

noncomputable def mark (i j : ℕ) : R :=
  match j with
  | 0 => c gap i / 2
  | 1 => 1 / 2
  | k + 2 => if k ≤ i then (c gap i - c gap k) / (2 * r R k) else 0

theorem mark_one (i : ℕ) : mark gap i 1 = 1 / 2 := rfl

theorem mark_match {k i : ℕ} (h : k ≤ i) :
    mark gap i 0 - c gap k * mark gap i 1 - r R k * mark gap i (k + 2) = 0 := by
  have pos := r_pos R k
  simp only [mark, ite_eq_left h]
  field_simp
  ring

private theorem divided {k i n : ℕ} (early : k ≤ i) (late : i ≤ n) :
    |(c gap n - c gap i) / (2 * r R k)| ≤ r R i / 4 := by
  have pos : 0 < 2 * r R k := by have := r_pos R k; positivity
  rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
  linarith [c_close gap late, mul_le_mul_of_nonneg_left (r_anti R early) (r_pos R i).le]

theorem mark_bound (i j : ℕ) : |mark gap i j| ≤ 1 / 2 := by
  match j with
  | 0 =>
    rw [mark, abs_div, abs_of_pos (by norm_num : (0 : R) < 2)]
    exact div_le_div_of_nonneg_right (c_bound gap i) (by norm_num)
  | 1 => norm_num [mark]
  | k + 2 =>
    rw [mark]
    split
    · next h => exact (divided gap le_rfl h).trans (by linarith [r_le_one R k])
    norm_num

/-- Every later mark stays uniformly close, even on coordinates
first activated between the two dates. -/
theorem mark_drift {i n : ℕ} (h : i ≤ n) (j : ℕ) :
    |mark gap n j - mark gap i j| ≤ r R i / 4 := by
  have pos := r_pos R i
  match j with
  | 0 =>
    rw [mark, mark, ← sub_div]
    simpa only [show r R 0 = 1 by simp [r, Dyadic.radius], mul_one] using
      divided gap (Nat.zero_le i) h
  | 1 => simp only [mark_one, sub_self, abs_zero]; positivity
  | k + 2 =>
    by_cases early : k ≤ i
    · simp only [mark, ite_eq_left early, ite_eq_left (early.trans h), ← sub_div,
        sub_sub_sub_cancel_right]
      exact divided gap early h
    simp only [mark, ite_eq_right early, sub_zero]
    split
    · next hit =>
      exact (divided gap le_rfl hit).trans
        (div_le_div_of_nonneg_right (r_anti R (le_of_not_ge early)) (by norm_num))
    rw [abs_zero]
    positivity

theorem mark_step (i j : ℕ) : |mark gap (i + 1) j - mark gap i j| ≤ r R i :=
  (mark_drift gap (Nat.le_succ i) j).trans (by linarith [r_pos R i])

end Rati.LogicalInduction.Universal.MissingRatio
