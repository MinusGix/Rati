/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMoving
import Rati.LogicalInduction.EffectiveReaderExamples

/-!
# Moving thresholds and binary digits

A threshold strictly inside the window costs its full value to
exclude on that date. In contrast, reading an arbitrarily deep binary
digit can force a loss of almost the entire interval on isolated dates.
Both classifications use rational inequalities and finite sums.
-/

namespace Rati.LogicalInduction.Universal.Effective.Moving

open Finset Reader Signal

variable {σ : Type*} {s : ℕ → ℚ → σ} {t u : ℕ → ℚ}

/-- Every fixed interior subinterval must eventually admit a dense
answer on each date. The answer may depend on the date. -/
theorem Windows.eventually_dense (win : Windows s) :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ ∀ a : ℚ, 0 < a →
      ∃ m, ∀ n ≥ m, ∃ b, DenseAnswer (s n) a c b := by
  obtain ⟨c, pos, le, d, cost, hits⟩ := win
  refine ⟨c, pos, le, fun a ha => ?_⟩
  obtain ⟨m, _, small⟩ := cost.small 0 ha
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨b, dense⟩ := hits n
  exact ⟨b, fun l r al => dense l r ((small n hn).trans_lt al)⟩

private theorem dyadic : FiniteCost (fun n => (1 / 2 : ℚ) ^ n) := by
  refine ⟨fun _ => by positivity, 2, fun n => ?_⟩
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ, ← sum_mul]
    linarith

/-- A fixed signal recovers the interior criterion. -/
theorem windows_constant_iff (f : ℚ → σ) : Windows (fun _ => f) ↔ Interior f := by
  constructor
  · intro win
    obtain ⟨c, pos, le, hits⟩ := win.eventually_dense
    refine ⟨c, pos, le, fun a ha _ => ?_⟩
    obtain ⟨m, later⟩ := hits a ha
    exact later m le_rfl
  rintro ⟨c, pos, le, hits⟩
  let a (n : ℕ) := min (c / 2) ((1 / 2 : ℚ) ^ n)
  have small (n) : 0 < a n := lt_min (half_pos pos) (by positivity)
  exact ⟨c, pos, le, a, dyadic.of_eventually_le (fun n => (small n).le)
    ⟨0, fun _ _ => min_le_right ..⟩,
    fun n => hits _ (small n) ((min_le_left ..).trans_lt (half_lt_self pos))⟩

/-- Reading just one Boolean test on each date suffices whenever
every finite collection can be read together on a common interval. -/
theorem windows_of_room {f : ℕ → ℚ → Bool} (room : Room f) : Windows f := by
  obtain ⟨c, pos, le, rich⟩ := room
  refine ⟨c, pos, le, fun _ => 0, ⟨fun _ => le_rfl, 0, by simp⟩, fun n => ?_⟩
  obtain ⟨b, dense⟩ := rich {n}
  refine ⟨decide (n ∈ b), fun l r lo lt hi => ?_⟩
  obtain ⟨d, ld, dr, eq⟩ := dense l r lo lt hi
  have mem : n ∈ pattern f {n} d ↔ n ∈ b := by rw [eq]
  exact ⟨d, ld, dr, Bool.eq_iff_iff.mpr (by simpa [pattern] using mem)⟩

/-- An open interval supports a dense answer exactly when it excludes
the threshold. Equality with either endpoint is harmless. -/
theorem dense_threshold_iff (t : ℕ → ℚ) (n : ℕ) (a c : ℚ) :
    (∃ b, DenseAnswer (threshold t n) a c b) ↔ t n ≤ a ∨ c ≤ t n := by
  constructor
  · rintro ⟨b, hits⟩
    by_contra! gap
    obtain ⟨l, al, lt⟩ := exists_between gap.1
    obtain ⟨r, tr, rc⟩ := exists_between gap.2
    obtain ⟨x, _, xt, hx⟩ := hits l (t n) al lt gap.2
    obtain ⟨y, ty, _, hy⟩ := hits (t n) r gap.1 tr rc
    have eq := hx.trans hy.symm
    simp [threshold, xt, not_lt.mpr ty.le] at eq
  rintro (left | right)
  · refine ⟨false, fun l r al lr _ => ?_⟩
    obtain ⟨d, ld, dr⟩ := exists_between lr
    exact ⟨d, ld, dr, by simp [threshold, not_lt.mpr (left.trans (al.trans ld).le)]⟩
  refine ⟨true, fun l r _ lr rc => ?_⟩
  obtain ⟨d, ld, dr⟩ := exists_between lr
  exact ⟨d, ld, dr, by simp [threshold, (dr.trans rc).trans_le right]⟩

/-- Only sufficiently small positive thresholds contribute to the cost. -/
theorem windows_threshold_iff (t : ℕ → ℚ) :
    Windows (threshold t) ↔ ∃ c : ℚ, 0 < c ∧
      FiniteCost (fun n => if 0 < t n ∧ t n < c then t n else 0) := by
  constructor
  · rintro ⟨c, pos, _, a, cost, dense⟩
    refine ⟨c, pos, cost.of_eventually_le (fun n => ?_) ⟨0, fun n _ => ?_⟩⟩
    · split
      · next h => exact h.1.le
      exact le_rfl
    split
    · next h => exact ((dense_threshold_iff t n (a n) c).mp (dense n)).resolve_right h.2.not_ge
    exact cost.1 n
  rintro ⟨c, pos, cost⟩
  refine ⟨min c 1, lt_min pos one_pos, min_le_right .., _, cost,
    fun n => (dense_threshold_iff t n _ _).mpr ?_⟩
  by_cases low : t n < min c 1
  · left
    split
    · exact le_rfl
    next miss => exact le_of_not_gt fun ht => miss ⟨ht, low.trans_le (min_le_left ..)⟩
  exact .inr (le_of_not_gt low)

theorem windows_threshold_of_cost (cost : FiniteCost t) : Windows (threshold t) :=
  ⟨1, one_pos, le_rfl, t, cost, fun n => (dense_threshold_iff t n _ _).mpr (.inl le_rfl)⟩

/-- For nonnegative thresholds tending to zero the whole series counts. -/
theorem windows_vanishing_threshold_iff (nn : ∀ n, 0 ≤ t n)
    (vanish : ∀ ε : ℚ, 0 < ε → ∃ m, ∀ n ≥ m, t n ≤ ε) :
    Windows (threshold t) ↔ FiniteCost t := by
  refine ⟨fun win => ?_, windows_threshold_of_cost⟩
  obtain ⟨c, pos, cost⟩ := (windows_threshold_iff t).mp win
  obtain ⟨m, late⟩ := vanish _ (half_pos pos)
  refine cost.of_eventually_le nn ⟨m, fun n hn => ?_⟩
  split
  · exact le_rfl
  next missed =>
    exact le_of_not_gt fun hp => missed ⟨hp, (late n hn).trans_lt (half_lt_self pos)⟩

theorem scale_one (s : ℕ → ℚ → σ) : scale s (fun _ => 1) = s := by
  funext n d
  simp [scale]

theorem scale_threshold (t : ℕ → ℚ) (pos : ∀ n, 0 < u n) :
    scale (threshold t) u = threshold (fun n => t n / u n) := by
  funext n d
  simp only [scale, threshold, lt_div_iff₀' (pos n)]

/-- With changing payoff widths the threshold is measured as a
fraction of the current width. -/
theorem windows_scale_threshold_iff (t : ℕ → ℚ) (pos : ∀ n, 0 < u n) :
    Windows (scale (threshold t) u) ↔ ∃ c : ℚ, 0 < c ∧ FiniteCost
      (fun n => if 0 < t n / u n ∧ t n / u n < c then t n / u n else 0) := by
  rw [scale_threshold t pos, windows_threshold_iff]

theorem windows_dyadic : Windows (threshold (fun n => (1 / 2 : ℚ) ^ n)) :=
  windows_threshold_of_cost dyadic

/-- Each block from `m` through `2m - 1` costs at least one half. -/
theorem not_windows_harmonic :
    ¬ Windows (threshold (fun n => 1 / ((n : ℚ) + 1))) := by
  have small (ε : ℚ) (pos : 0 < ε) :
      ∃ m : ℕ, ∀ n ≥ m, 1 / ((n : ℚ) + 1) ≤ ε := by
    obtain ⟨m, high⟩ := exists_nat_gt (1 / ε)
    refine ⟨m, fun n hn => ?_⟩
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ pos]
    exact high.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
  intro win
  have cost := (windows_vanishing_threshold_iff (fun _ => by positivity) small).mp win
  obtain ⟨C, cap⟩ := cost.2
  obtain ⟨m, mp, tail⟩ := quiet_tail cost.1 cap 1 (show (0 : ℚ) < 1 / 4 by norm_num)
  have pm : (0 : ℚ) < m := by exact_mod_cast mp
  have block : (1 / 2 : ℚ) ≤ ∑ j ∈ Ico m (m + m), 1 / ((j : ℚ) + 1) := by
    calc
      _ = ∑ _j ∈ Ico m (m + m), 1 / (2 * (m : ℚ)) := by
        simp only [sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp
      _ ≤ _ := by
        refine sum_le_sum fun j hj => one_div_le_one_div_of_le (by positivity) ?_
        rw [two_mul]
        exact_mod_cast Nat.succ_le_of_lt (mem_Ico.mp hj).2
  exact (by norm_num : ¬ (1 / 2 : ℚ) ≤ 1 / 4)
    (block.trans (tail m le_rfl (m + m) (Nat.le_add_right ..)))

/-- When the threshold equals the available loss, normalization
moves it to the right endpoint even if the losses have infinite sum. -/
theorem windows_scale_self (pos : ∀ n, 0 < u n) :
    Windows (scale (threshold u) u) := by
  rw [windows_scale_threshold_iff u pos]
  refine ⟨1, one_pos, ?_⟩
  have zero : FiniteCost (fun _ => (0 : ℚ)) := ⟨fun _ => le_rfl, 0, by simp⟩
  simpa [fun n => div_self (pos n).ne'] using zero

/-- Shrinking the width can also destroy a window. A summable
threshold becomes harmonic when measured in units of the width. -/
theorem dyadic_reversal :
    let width := fun n : ℕ => (1 / 2 : ℚ) ^ n
    let test := threshold (fun n => width n / ((n : ℚ) + 1))
    Windows test ∧ ¬ Windows (scale test width) := by
  intro width test
  have pos (n : ℕ) : 0 < width n := by unfold width; positivity
  constructor
  · apply windows_threshold_of_cost
    refine dyadic.of_eventually_le (fun n => div_nonneg (pos n).le (by positivity))
      ⟨0, fun n _ => ?_⟩
    exact div_le_self (pos n).le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  unfold test
  rw [scale_threshold _ pos]
  have eq (n : ℕ) : width n / ((n : ℚ) + 1) / width n = 1 / ((n : ℚ) + 1) := by
    rw [div_right_comm, div_self (pos n).ne']
  simpa only [eq] using not_windows_harmonic

private theorem cell_span {z a c : ℚ} {b : Bool} (zp : 0 < z) (nn : 0 ≤ a)
    (hits : DenseAnswer (fun d => decide (⌊z * |d|⌋₊ % 2 = 1)) a c b) :
    c ≤ a + 1 / z := by
  let j := ⌊z * a⌋₊
  have low : (j : ℚ) ≤ z * a := Nat.floor_le (mul_nonneg zp.le nn)
  have high : z * a < (j : ℚ) + 1 := Nat.lt_floor_add_one _
  let t := ((j : ℚ) + 1) / z
  have at' : a < t := (lt_div_iff₀' zp).mpr high
  by_contra! wide
  have tc : t < c := by
    refine lt_of_le_of_lt ((div_le_iff₀' zp).mpr ?_) wide
    change (j : ℚ) + 1 ≤ z * (a + 1 / z)
    rw [mul_add, mul_one_div_cancel zp.ne']
    exact add_le_add low le_rfl
  have more : t < ((j : ℚ) + 1 + 1) / z :=
    div_lt_div_of_pos_right (lt_add_one _) zp
  obtain ⟨l, al, lt⟩ := exists_between at'
  obtain ⟨r, tr, upper⟩ := exists_between (lt_min tc more)
  obtain ⟨x, lx, xt, hx⟩ := hits l t al lt tc
  obtain ⟨y, ty, yr, hy⟩ := hits t r at' tr (lt_min_iff.mp upper).1
  have px := nn.trans_lt (al.trans lx)
  have py := nn.trans_lt (at'.trans ty)
  have fx : ⌊z * |x|⌋₊ = j := by
    rw [abs_of_pos px, Nat.floor_eq_iff (by positivity)]
    exact ⟨low.trans (mul_le_mul_of_nonneg_left (al.trans lx).le zp.le),
      (lt_div_iff₀' zp).mp xt⟩
  have fy : ⌊z * |y|⌋₊ = j + 1 := by
    rw [abs_of_pos py, Nat.floor_eq_iff (by positivity), Nat.cast_succ]
    exact ⟨((div_lt_iff₀' zp).mp ty).le, (lt_div_iff₀' zp).mp
      (yr.trans (lt_min_iff.mp upper).2)⟩
  have parity := hx.trans hy.symm
  simp only [fx, fy, decide_eq_decide] at parity
  omega

private theorem scale_digit_eq (k : ℕ → ℕ) (pos : ∀ n, 0 < u n) :
    scale (fun n => digit (k n)) u =
      fun n d => decide (⌊(2 : ℚ) ^ (k n + 1) * u n * |d|⌋₊ % 2 = 1) := by
  funext n d
  simp only [scale, digit, abs_mul, abs_of_pos (pos n), mul_assoc]

/-- A dense answer on any fixed interval of positive width on all
sufficiently late dates bounds the number of digit cells per unit. -/
theorem scale_digit_bound (k : ℕ → ℕ) (pos : ∀ n, 0 < u n) {a c : ℚ}
    (nn : 0 ≤ a) (wide : a < c)
    (dense : ∃ m, ∀ n ≥ m, ∃ b, DenseAnswer (scale (fun j => digit (k j)) u n) a c b) :
    BddAbove (Set.range fun n => (2 : ℚ) ^ (k n + 1) * u n) := by
  let z (n : ℕ) := (2 : ℚ) ^ (k n + 1) * u n
  have zp (n : ℕ) : 0 < z n := mul_pos (by positivity) (pos n)
  rw [scale_digit_eq k pos] at dense
  obtain ⟨m, late⟩ := dense
  obtain ⟨B, early⟩ := ((Set.finite_Iio m).image z).bddAbove
  refine ⟨max B (1 / (c - a)), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n m with lt | ge
  · exact (early ⟨n, lt, rfl⟩).trans (le_max_left ..)
  obtain ⟨b, hits⟩ := late n ge
  have span := cell_span (zp n) nn hits
  refine le_trans ?_ (le_max_right ..)
  rw [le_div_iff₀' (sub_pos.mpr wide), ← le_div_iff₀ (zp n)]
  exact sub_le_iff_le_add'.mpr span

/-- After rescaling, the number of digit cells per unit interval
must stay bounded. This condition also suffices. -/
theorem windows_scale_digit_iff (k : ℕ → ℕ) (pos : ∀ n, 0 < u n) :
    Windows (scale (fun n => digit (k n)) u) ↔
      BddAbove (Set.range fun n => (2 : ℚ) ^ (k n + 1) * u n) := by
  constructor
  · intro win
    obtain ⟨c, cp, _, dense⟩ := win.eventually_dense
    exact scale_digit_bound k pos (half_pos cp).le (half_lt_self cp) (dense _ (half_pos cp))
  let z (n : ℕ) := (2 : ℚ) ^ (k n + 1) * u n
  have zp (n : ℕ) : 0 < z n := mul_pos (by positivity) (pos n)
  rw [scale_digit_eq k pos]
  rintro ⟨B, bound⟩
  have bp := (zp 0).trans_le (bound (Set.mem_range_self 0))
  refine ⟨min 1 (1 / B), lt_min one_pos (by positivity), min_le_left .., fun _ => 0,
    ⟨fun _ => le_rfl, 0, by simp⟩, fun n => ⟨false, fun l r lo lt hi => ?_⟩⟩
  obtain ⟨d, ld, dr⟩ := exists_between lt
  have small : d < 1 / z n :=
    (dr.trans (lt_min_iff.mp hi).2).trans_le
      (one_div_le_one_div_of_le (zp n) (bound (Set.mem_range_self n)))
  refine ⟨d, ld, dr, ?_⟩
  change decide (⌊z n * |d|⌋₊ % 2 = 1) = false
  rw [abs_of_pos (lo.trans ld), Nat.floor_eq_zero.mpr ((lt_div_iff₀' (zp n)).mp small)]
  rfl

/-- Even arbitrarily sparse requests for unbounded bit positions
obstruct a common window at unit width. -/
theorem windows_digit_iff (k : ℕ → ℕ) :
    Windows (fun n => digit (k n)) ↔ BddAbove (Set.range k) := by
  constructor
  · intro win
    have iff := windows_scale_digit_iff k (u := fun _ => 1) (fun _ => zero_lt_one)
    simp only [scale_one, mul_one] at iff
    obtain ⟨B, bound⟩ := iff.mp win
    obtain ⟨j, large⟩ := pow_unbounded_of_one_lt B one_lt_two
    refine ⟨j, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_contra! gt
    exact large.not_ge ((pow_le_pow_right₀ one_le_two (by omega)).trans
      (bound (Set.mem_range_self n)))
  exact fun bounded => windows_of_room ((room_digit_iff k).mpr bounded)

/-- A width of one cell permits any depth. -/
theorem windows_digit_cell (k : ℕ → ℕ) :
    Windows (scale (fun n => digit (k n)) (fun n => 1 / 2 ^ (k n + 1))) := by
  apply (windows_scale_digit_iff k (fun n => by positivity)).mpr
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (mul_one_div_cancel (by positivity)).le

end Rati.LogicalInduction.Universal.Effective.Moving
