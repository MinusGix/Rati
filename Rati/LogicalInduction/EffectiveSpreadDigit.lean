/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadGrid
import Rati.LogicalInduction.EffectiveMovingExamples

/-!
# Two binary digit schedules

A sufficiently fine digit takes each value on an open subinterval
of every grid cell. Jointly unbounded positions give such dates at
any sequence of resolutions. A bounded digit position instead gives
a uniform interval at zero on which the answer is false.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread.Digit

/-- Of the two digit cells immediately after cell `j`, one has the
opposite answer to `b`. -/
private theorem opposite (j : ℕ) (b : Bool) :
    ∃ a : ℕ, j < a ∧ a ≤ j + 2 ∧ decide (a % 2 = 1) ≠ b := by
  by_cases eq : decide ((j + 1) % 2 = 1) = b
  · refine ⟨j + 2, by omega, le_rfl, ?_⟩
    rw [← eq, Ne, decide_eq_decide]
    omega
  exact ⟨j + 1, Nat.lt_succ_self _, Nat.le_succ _, eq⟩

theorem holes {N k : ℕ} (pos : 0 < N) (fine : 4 * N ≤ 2 ^ (k + 1)) (b : Bool) :
    MeshGaps (Reader.digit k ⁻¹' {b}) (1 / N) N := by
  intro i hi
  let z := (2 : ℚ) ^ (k + 1)
  let x := (i : ℚ) * (1 / N)
  let y := ((i + 1 : ℕ) : ℚ) * (1 / N)
  have zp : 0 < z := by unfold z; positivity
  have np : (0 : ℚ) < N := by exact_mod_cast pos
  have nn : 0 ≤ x := (mesh_cell pos hi).1
  have span : z * x + 4 ≤ z * y := by
    have wide : 4 ≤ z * (1 / N) := by
      rw [← mul_div_assoc, mul_one, le_div_iff₀ np]
      unfold z
      exact_mod_cast fine
    rw [show y = x + 1 / N by simp [y, x, add_mul], mul_add]
    exact add_le_add le_rfl wide
  let j := ⌊z * x⌋₊
  obtain ⟨a, after, close, diff⟩ := opposite j b
  have left : x < (a : ℚ) / z := by
    apply (lt_div_iff₀' zp).mpr
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast after)
  have right : ((a : ℚ) + 1) / z < y := by
    have low : (j : ℚ) ≤ z * x := Nat.floor_le (mul_nonneg zp.le nn)
    have near : (a : ℚ) ≤ j + 2 := by exact_mod_cast close
    exact (div_lt_iff₀' zp).mpr (by linarith only [low, near, span])
  refine ⟨_, _, left, div_lt_div_of_pos_right (lt_add_one _) zp, right, ?_⟩
  intro d lo hi
  have positive := nn.trans_lt (left.trans lo)
  have cell : ⌊z * |d|⌋₊ = a := by
    rw [abs_of_pos positive, Nat.floor_eq_iff (by positivity)]
    exact ⟨((div_lt_iff₀' zp).mp lo).le, (lt_div_iff₀' zp).mp hi⟩
  change decide (⌊z * |d|⌋₊ % 2 = 1) ≠ b
  rwa [cell]

theorem small {k M : ℕ} (le : k ≤ M) {x : ℚ} (nn : 0 ≤ x)
    (lt : x < 1 / 2 ^ (M + 1)) : Reader.digit k x = false := by
  have first : x < 1 / 2 ^ (k + 1) := lt.trans_le
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ le)))
  rw [Reader.digit, abs_of_nonneg nn,
    Nat.floor_eq_zero.mpr ((lt_div_iff₀' (by positivity)).mp first)]
  rfl

/-- Each chosen date meets both requested resolutions, with no need
for either digit schedule to increase monotonically. -/
theorem calendar {i j : ℕ → ℕ} (high : ¬ BddAbove (Set.range fun n => min (i n) (j n)))
    (N : ℕ → ℕ) : ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ n, 4 * N n ≤ 2 ^ (i (t n) + 1) ∧ 4 * N n ≤ 2 ^ (j (t n) + 1) := by
  let f n := min (i n) (j n)
  have hit (m n : ℕ) : ∃ d > m, 4 * N n ≤ f d := by
    obtain ⟨_, ⟨d, rfl⟩, large⟩ :=
      not_bddAbove_iff.mp high (max ((Finset.range (m + 1)).sup f) (4 * N n))
    obtain ⟨late, big⟩ := max_lt_iff.mp large
    refine ⟨d, ?_, big.le⟩
    by_contra! early
    exact late.not_ge (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le early)))
  choose next late large using hit
  let t : ℕ → ℕ := Nat.rec (next 0 0) fun n d => next d (n + 1)
  refine ⟨t, strictMono_nat_of_lt_succ (fun n => late (t n) (n + 1)), fun n => ?_⟩
  have enough : 4 * N n ≤ f (t n) := by
    cases n with
    | zero => exact large 0 0
    | succ n => exact large (t n) (n + 1)
  obtain ⟨left, right⟩ := le_min_iff.mp enough
  exact ⟨(Nat.le_succ_of_le left).trans Nat.lt_two_pow_self.le,
    (Nat.le_succ_of_le right).trans Nat.lt_two_pow_self.le⟩

end Rati.LogicalInduction.Universal.Effective.Spread.Digit
