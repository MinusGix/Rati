/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.BayesianTeam
import Rati.Values.DriftingValues

/-!
# A Market of Trackers

`DriftingValues` follows a changing value by moving a fixed fraction towards each answer. The best
fraction depends on how fast the value changes. Nobody may know that, and it may itself change: a
long calm, then a busy time. Here many trackers with different fractions run side by side and trade
with each other. Each one starts with some wealth. The forecast is the average of their estimates,
weighted by wealth. When an answer arrives, each tracker bets on the surprise, with a stake
proportional to its wealth and to its disagreement with the forecast. Afterwards a small share of
all wealth is handed out again, so that nobody becomes too poor to come back.

## Results

* **`wealth_conserved`**: what some trackers win others lose, exactly, and the sharing only moves
  wealth around. So all trackers together always hold what they held at the start.
* **`bet_ge`**: a tracker never loses more than `7 / 20` of its wealth on one answer, since a
  tracker that is wrong about an answer cannot disagree much with a forecast that is also wrong.
* **`sum_purse`**: a prior `D` on dates decides how much is shared out after each asking. Then each
  tracker holds exactly what virtual trackers would hold together that copy it, but start betting
  at different askings: at asking `m` with the fraction `D.start m` of its starting wealth, the
  prior chance of `m`. So **`purse_le_wealth`**: it holds at least as much as each of them.
* **`slowPrior_bits_le`**: with the prior `slowPrior`, naming the asking `m` takes about `log₂ m`
  bits, up to a doubly logarithmic term.

`MarketGuarantee` bounds the errors of the forecasts. `ChangingSpeeds` applies this to steps
`1 / 8, 1 / 16, …`. `CalmThenChange` shows that the sharing is needed, and that no method avoids a
cost that grows with the logarithm of the length of a calm.
-/

namespace Rati.Values.TrackerMarket

open scoped BigOperators
open Rati.LogicalInduction.AdaptiveBanditOmniprediction Rati.LogicalInduction.BanditDefensiveLI
open Rati.LogicalInduction.PerformativeOmniprediction
open Rati.Values.RareQuestions Rati.Values.RunningAverage Rati.Values.DriftingValues
open Rati.Values.NoticingCost (slowly slowly_zero slowly_anti slowly_nonneg dateCost log_slowly_le
  dateCost_nonneg)

/-! ## §1. The market -/

section Market

variable {J : Type*} [Fintype J]

/-- What each tracker holds: its estimate and its wealth. -/
abbrev Holdings (J : Type*) := J → ℚ × ℚ

/-- The forecast of the market: the average of the estimates, weighted by wealth. -/
def price (s : Holdings J) : ℚ := (∑ j, (s j).2 * (s j).1) / ∑ j, (s j).2

/-- What a tracker stakes for each unit of its disagreement with the forecast: `7 / 5` for a gain
`g` up to `2`, and `14 / (5 * g)` for a larger one. -/
def stake (g : ℚ) : ℚ := min (7 / 5) (14 / (5 * g))

/-- The bet of tracker `j` on the surprise `b - p`, where `p` is the forecast, as a share of its
wealth. The stake is proportional to its disagreement with the forecast. -/
def bet (g : ℚ) (s : Holdings J) (b : ℚ) (j : J) : ℚ :=
  stake g * (((s j).1 - price s) * (b - price s))

/-- The estimate of tracker `j` after the answer `b`. It moves towards the answer by `step j` times
the surprise, and back towards the forecast by `step j / g` times its disagreement. Estimates are
kept in the unit interval. -/
def moved (g : ℚ) (step : J → ℚ) (s : Holdings J) (b : ℚ) (j : J) : ℚ :=
  max 0 (min 1 ((s j).1 + step j * (b - price s) - step j / g * ((s j).1 - price s)))

/-- One answer `b`, for a question with gain `g`. All trackers bet and move their estimates. Then a
share `tax` of all wealth is collected and handed out again in proportion to the starting wealths
`(1 / 2) ^ bits j`. -/
def trade (g : ℚ) (step : J → ℚ) (bits : J → ℕ) (tax : ℚ) (s : Holdings J) (b : ℚ) : Holdings J :=
  fun j => (moved g step s b j,
    (1 - tax) * ((s j).2 * (1 + bet g s b j)) + tax * (1 / 2) ^ bits j)

/-- Estimates in the unit interval and positive wealth. -/
def Sound (s : Holdings J) : Prop := ∀ j, (0 ≤ (s j).1 ∧ (s j).1 ≤ 1) ∧ 0 < (s j).2

theorem stake_pos {g : ℚ} (hg : 0 < g) : 0 < stake g := lt_min (by norm_num) (by positivity)

theorem stake_le (g : ℚ) : stake g ≤ 7 / 5 := min_le_left _ _

theorem stake_cases {g : ℚ} (hg : 0 < g) :
    g ≤ 2 ∧ stake g = 7 / 5 ∨ 2 ≤ g ∧ g * stake g = 14 / 5 := by
  rcases le_total g 2 with h1 | h1
  · exact Or.inl ⟨h1, min_eq_left ((le_div_iff₀ (by positivity)).mpr (by linarith))⟩
  · refine Or.inr ⟨h1, ?_⟩
    rw [stake, min_eq_right ((div_le_iff₀ (by positivity)).mpr (by linarith))]
    field_simp

/-- The factor `2 * g / stake g` turns winnings, on a logarithmic scale, into squared error. -/
theorem worth_eq {g : ℚ} (hg : 0 < g) : 2 * g / stake g = 5 / 7 * (g * max 2 g) := by
  rw [div_eq_iff (stake_pos hg).ne']
  rcases stake_cases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, max_eq_left h1]
    ring
  · rw [max_eq_right h1]
    linear_combination (-(5 / 7) * g) * h2

variable [Nonempty J]

theorem wealth_pos {s : Holdings J} (hs : Sound s) : 0 < ∑ j, (s j).2 :=
  Finset.sum_pos (fun j _ => (hs j).2) Finset.univ_nonempty

theorem price_in_unit {s : Holdings J} (hs : Sound s) : 0 ≤ price s ∧ price s ≤ 1 := by
  have hW := wealth_pos hs
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hs j).2.le (hs j).1.1) hW.le
  · rw [price, div_le_one hW]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hs j).2.le (hs j).1.2

/-- A tracker that loses a bet disagrees with the forecast by at most `1` less the surprise. -/
theorem loser_near {s : Holdings J} (hs : Sound s) {b : ℚ} (hb : 0 ≤ b ∧ b ≤ 1) (j : J)
    (h : ((s j).1 - price s) * (b - price s) ≤ 0) :
    |(s j).1 - price s| * |b - price s| ≤ (1 - |b - price s|) * |b - price s| := by
  have hp := price_in_unit hs
  have hx := (hs j).1
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rcases le_total 0 ((s j).1 - price s) with hd | hd <;>
    rcases le_total 0 (b - price s) with hc | hc
  · rcases (mul_nonneg hd hc).antisymm' h |> mul_eq_zero.mp with h0 | h0
    · rw [h0, abs_zero, abs_of_nonneg hc]
      linarith
    · rw [h0, abs_zero, abs_of_nonneg hd]
      linarith
  · rw [abs_of_nonneg hd, abs_of_nonpos hc]
    linarith
  · rw [abs_of_nonpos hd, abs_of_nonneg hc]
    linarith
  · rcases (mul_nonneg_of_nonpos_of_nonpos hd hc).antisymm' h |> mul_eq_zero.mp with h0 | h0
    · rw [h0, abs_zero, abs_of_nonpos hc]
      linarith
    · rw [h0, abs_zero, abs_of_nonpos hd]
      linarith

/-- **Safe Bets**: a tracker cannot lose more than `7 / 20` of its wealth on one answer. -/
theorem bet_ge {s : Holdings J} (hs : Sound s) {g b : ℚ} (hg : 1 ≤ g) (hb : 0 ≤ b ∧ b ≤ 1)
    (j : J) : -(7 / 20) ≤ bet g s b j := by
  have hg0 := stake_pos (by linarith : 0 < g)
  rw [bet]
  rcases le_total 0 (((s j).1 - price s) * (b - price s)) with h | h
  · linarith [mul_nonneg hg0.le h]
  · have h1 := loser_near hs hb j h
    rw [← abs_mul, abs_of_nonpos h] at h1
    have h2 : -(1 / 4) ≤ ((s j).1 - price s) * (b - price s) := by
      nlinarith [sq_nonneg (|b - price s| - 1 / 2)]
    linarith [mul_le_mul_of_nonneg_left h2 hg0.le, stake_le g]

theorem Sound.trade {s : Holdings J} (hs : Sound s) {g b tax : ℚ} (hg : 1 ≤ g)
    (hb : 0 ≤ b ∧ b ≤ 1) (htax : 0 ≤ tax ∧ tax < 1) (step : J → ℚ) (bits : J → ℕ) :
    Sound (trade g step bits tax s b) := fun j => by
  refine ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  have h1 : 0 < (s j).2 * (1 + bet g s b j) :=
    mul_pos (hs j).2 (by linarith [bet_ge hs hg hb j])
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h1) (mul_nonneg htax.1 (by positivity))

/-- **Bets Cancel**: the disagreements with the forecast, weighted by wealth, add up to zero, so
what some trackers win others lose. -/
theorem bets_cancel {s : Holdings J} (hs : Sound s) (g b : ℚ) :
    ∑ j, (s j).2 * (1 + bet g s b j) = ∑ j, (s j).2 := by
  have h : ∑ j, (s j).2 * ((s j).1 - price s) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [price, mul_div_cancel₀ _ (wealth_pos hs).ne', sub_self]
  calc _ = ∑ j, ((s j).2 + stake g * (b - price s) * ((s j).2 * ((s j).1 - price s))) :=
        Finset.sum_congr rfl fun j _ => by
          rw [bet]
          ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, add_zero]

variable {ι : Type*} [DecidableEq ι]

/-- A separate market for each question. Every tracker starts at the estimate `1 / 2`, and tracker
`j` starts with wealth `(1 / 2) ^ bits j`. After the asking number `n` of a question, counted from
`0`, the share `tax n` of the wealth in its market is handed out again. -/
def market (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (tax : ℕ → ℚ) : (t : ℕ) → (Fin t → Bool) → ι → Holdings J
  | 0, _ => fun _ j => (1 / 2, (1 / 2) ^ bits j)
  | t + 1, h =>
    let M := market q gain step bits tax t (Fin.init h)
    fun i => if i = q t (Fin.init h) then
      trade (gain i) step bits (tax (asked (one q) i t (Fin.init h))) (M i)
        (boolToRat (h (Fin.last t))) else M i

/-- The forecast is the price in the market of the question being asked. -/
def quote (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (tax : ℕ → ℚ) (t : ℕ) (h : Fin t → Bool) : ℚ :=
  price (market q gain step bits tax t h (q t h))

omit [Nonempty J] in
theorem market_snoc (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (tax : ℕ → ℚ) (t : ℕ) (h₀ : Fin t → Bool) (b : Bool) (i : ι) :
    market q gain step bits tax (t + 1) (Fin.snoc h₀ b) i = if i = q t h₀ then
      trade (gain i) step bits (tax (asked (one q) i t h₀)) (market q gain step bits tax t h₀ i)
        (boolToRat b) else market q gain step bits tax t h₀ i := by
  conv_lhs => unfold market
  simp only [Fin.init_snoc, Fin.snoc_last]

theorem market_sound (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) {tax : ℕ → ℚ} (htax : ∀ n, 0 ≤ tax n ∧ tax n < 1) (t : ℕ)
    (h : Fin t → Bool) (i : ι) : Sound (market q gain step bits tax t h i) := by
  induction t with
  | zero =>
    intro j
    simp only [market]
    exact ⟨by norm_num, by positivity⟩
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [market_snoc]
    split_ifs
    · exact (ih h₀).trade (hg i) (boolToRat_in_unit b) (htax _) step bits
    · exact ih h₀

/-- **Wealth Is Conserved**: however long the market runs and whatever the answers are, all trackers
together hold what they held at the start. -/
theorem wealth_conserved (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) {tax : ℕ → ℚ} (htax : ∀ n, 0 ≤ tax n ∧ tax n < 1) (t : ℕ)
    (h : Fin t → Bool) (i : ι) :
    ∑ j, (market q gain step bits tax t h i j).2 = ∑ j, (1 / 2) ^ bits j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [market_snoc]
    split_ifs
    · simp only [trade, Finset.sum_add_distrib, ← Finset.mul_sum,
        bets_cancel (market_sound q hg step bits htax t h₀ i), ih h₀]
      ring
    · exact ih h₀

theorem wealth_le (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) {tax : ℕ → ℚ} (htax : ∀ n, 0 ≤ tax n ∧ tax n < 1) (t : ℕ)
    (h : Fin t → Bool) (i : ι) (j : J) :
    (market q gain step bits tax t h i j).2 ≤ ∑ j, (1 / 2) ^ bits j := by
  rw [← wealth_conserved q hg step bits htax t h i]
  exact Finset.single_le_sum (f := fun j => (market q gain step bits tax t h i j).2)
    (fun j _ => (market_sound q hg step bits htax t h i j).2.le) (Finset.mem_univ j)

omit [Nonempty J] in
theorem market_of_not_asked (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (tax : ℕ → ℚ) {i : ι} {T : ℕ} {h : Fin T → Bool}
    (h0 : asked (one q) i T h = 0) (j : J) :
    market q gain step bits tax T h i j = (1 / 2, (1 / 2) ^ bits j) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    rw [asked_snoc] at h0
    have hq : i ≠ q T h₀ := fun hq => by
      rw [ite_eq_left (Finset.mem_singleton.mpr hq)] at h0
      omega
    rw [market_snoc, ite_eq_right hq]
    exact ih (by omega)

end Market

/-! ## §2. A virtual tracker for every starting point -/

/-- Prior chances for the asking number at which a stretch worth following starts. `late n` is the
chance that it starts at number `n` or later. -/
structure DatePrior where
  /-- Chance of a start at an asking number or later. -/
  late : ℕ → ℚ
  late_zero : late 0 = 1
  late_anti : StrictAnti late
  late_nonneg : ∀ n, 0 ≤ late n

namespace DatePrior

variable (D : DatePrior)

/-- Chance that the stretch starts at asking number `n`. -/
def start (n : ℕ) : ℚ := D.late n - D.late (n + 1)

/-- The share of wealth handed out again after asking number `n`. -/
def sharing (n : ℕ) : ℚ := D.start (n + 1) / (1 - D.late (n + 2))

/-- Bits it takes to name the starting point `m`. -/
def bits (m : ℕ) : ℕ := Nat.clog 2 ⌈1 / D.start m⌉₊

theorem start_pos (n : ℕ) : 0 < D.start n := sub_pos.mpr (D.late_anti (Nat.lt_succ_self n))

theorem late_lt_one (n : ℕ) : D.late (n + 1) < 1 := by
  rw [← D.late_zero]
  exact D.late_anti (Nat.succ_pos n)

theorem sharing_bounds (n : ℕ) : 0 ≤ D.sharing n ∧ D.sharing n < 1 := by
  have h := D.late_lt_one (n + 1)
  refine ⟨div_nonneg (D.start_pos _).le (by linarith), ?_⟩
  rw [sharing, div_lt_one (by linarith), start]
  linarith [D.late_lt_one n]

theorem bits_ge (m : ℕ) : (1 / 2 : ℚ) ^ D.bits m ≤ D.start m := by
  have h : 1 / D.start m ≤ 2 ^ D.bits m :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)
  rw [one_div_pow]
  exact (one_div_le (D.start_pos m) (by positivity)).mp h

theorem bits_sum_le (M : ℕ) : ∑ m ∈ Finset.range M, (1 / 2 : ℚ) ^ D.bits m ≤ 1 := by
  refine (Finset.sum_le_sum fun m _ => D.bits_ge m).trans ?_
  simp only [start]
  rw [Finset.sum_range_sub', D.late_zero]
  linarith [D.late_nonneg M]

end DatePrior

/-- A prior that names late dates cheaply. The chance of a start at number `n` or later is
`1 / (1 + (1 + 1 / 2 + ⋯ + 1 / n))`. -/
def slowPrior : DatePrior where
  late := slowly
  late_zero := slowly_zero
  late_anti := slowly_anti
  late_nonneg := slowly_nonneg

/-- **One Bit for Each Doubling**: with `slowPrior`, naming the starting point `m` takes
`log₂ (m + 1)` bits, a doubly logarithmic term, and at most one bit for rounding. -/
theorem slowPrior_bits_le (m : ℕ) :
    slowPrior.bits m * Real.log 2 ≤
      Real.log (m + 1) + 2 * Real.log (2 + Real.log (m + 1)) + Real.log 2 := by
  have hcost : Real.log (1 / slowPrior.start m : ℚ) ≤ dateCost m := by
    have := log_slowly_le m
    simpa only [slowPrior, DatePrior.start, Rat.cast_div, Rat.cast_one, Rat.cast_sub] using this
  have h2 := Real.log_pos one_lt_two
  rw [dateCost] at hcost
  rcases Nat.eq_zero_or_pos (slowPrior.bits m) with h | h
  · rw [h, Nat.cast_zero, zero_mul]
    have := dateCost_nonneg m
    rw [dateCost] at this
    linarith
  · have h1 : 2 ^ (slowPrior.bits m - 1) < ⌈1 / slowPrior.start m⌉₊ :=
      Nat.pow_lt_of_lt_clog (Nat.sub_lt h one_pos)
    have h3 : (2 : ℝ) ^ (slowPrior.bits m - 1) ≤ (1 / slowPrior.start m : ℚ) := by
      have := (Nat.lt_ceil.mp h1).le
      push_cast at this
      exact_mod_cast this
    have h4 := (Real.log_le_log (by positivity) h3).trans hcost
    rw [Real.log_pow, Nat.cast_sub h, Nat.cast_one] at h4
    linarith

section Sharing

variable {J : Type*} [Fintype J] {ι : Type*} [DecidableEq ι]

/-- Wealth of a virtual tracker that follows `j` and starts betting at asking number `m`. -/
def purse (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (D : DatePrior) (i : ι) (j : J) (m : ℕ) : (t : ℕ) → (Fin t → Bool) → ℚ
  | 0, _ => (1 / 2) ^ bits j * D.start m
  | t + 1, h =>
    let s := market q gain step bits D.sharing t (Fin.init h) i
    purse q gain step bits D i j m t (Fin.init h) *
      if i = q t (Fin.init h) ∧ m ≤ asked (one q) i t (Fin.init h) then
        1 + bet (gain i) s (boolToRat (h (Fin.last t))) j else 1

theorem purse_snoc (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (D : DatePrior) (i : ι) (j : J) (m t : ℕ) (h₀ : Fin t → Bool) (b : Bool) :
    purse q gain step bits D i j m (t + 1) (Fin.snoc h₀ b) = purse q gain step bits D i j m t h₀ *
      if i = q t h₀ ∧ m ≤ asked (one q) i t h₀ then
        1 + bet (gain i) (market q gain step bits D.sharing t h₀ i) (boolToRat b) j else 1 := by
  conv_lhs => unfold purse
  simp only [Fin.init_snoc, Fin.snoc_last]

/-- Until its first asking a virtual tracker keeps what it was given. -/
private theorem purse_of_early (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ)
    (bits : J → ℕ) (D : DatePrior) (i : ι) (j : J) {m t : ℕ} {h : Fin t → Bool}
    (hm : asked (one q) i t h ≤ m) :
    purse q gain step bits D i j m t h = (1 / 2) ^ bits j * D.start m := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [asked_snoc] at hm
    rw [purse_snoc, ih (by omega), ite_eq_right, mul_one]
    rintro ⟨hq, h1⟩
    rw [ite_eq_left (Finset.mem_singleton.mpr hq)] at hm
    omega

/-- **The Virtual Trackers Make Up the Real Ones**: after `n` askings, the virtual trackers that
follow `j` and have started by then hold together exactly the part `1 - late (n + 1)` of what `j`
holds. The rest is kept for those that start later. -/
theorem sum_purse (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (D : DatePrior) (i : ι) (j : J) (t : ℕ) (h : Fin t → Bool) :
    ∑ m ∈ Finset.range (asked (one q) i t h + 1), purse q gain step bits D i j m t h =
      (1 - D.late (asked (one q) i t h + 1)) * (market q gain step bits D.sharing t h i j).2 := by
  induction t with
  | zero =>
    simp only [asked, market, purse, zero_add, Finset.sum_range_one, DatePrior.start, D.late_zero]
    ring
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    by_cases hq : i = q t h₀
    · have hlast : purse q gain step bits D i j (asked (one q) i t h₀ + 1) (t + 1)
          (Fin.snoc h₀ b) = (1 / 2) ^ bits j * D.start (asked (one q) i t h₀ + 1) :=
        purse_of_early q gain step bits D i j (by
          rw [asked_snoc, ite_eq_left (Finset.mem_singleton.mpr hq)])
      rw [asked_snoc, ite_eq_left (Finset.mem_singleton.mpr hq), Finset.sum_range_succ, hlast,
        market_snoc, ite_eq_left hq]
      have hsum := ih h₀
      set n := asked (one q) i t h₀
      have h1 : ∑ m ∈ Finset.range (n + 1), purse q gain step bits D i j m (t + 1)
          (Fin.snoc h₀ b) = (∑ m ∈ Finset.range (n + 1), purse q gain step bits D i j m t h₀) *
            (1 + bet (gain i) (market q gain step bits D.sharing t h₀ i) (boolToRat b) j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [purse_snoc, ite_eq_left ⟨hq, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩]
      have h2 : D.sharing n * (1 - D.late (n + 2)) = D.late (n + 1) - D.late (n + 2) := by
        rw [DatePrior.sharing, div_mul_cancel₀ _ (sub_pos.mpr (D.late_lt_one (n + 1))).ne',
          DatePrior.start]
      rw [h1, hsum]
      simp only [trade, DatePrior.start]
      linear_combination ((market q gain step bits D.sharing t h₀ i j).2 *
        (1 + bet (gain i) (market q gain step bits D.sharing t h₀ i) (boolToRat b) j) -
          (1 / 2) ^ bits j) * h2
    · have hne : i ∉ one q t h₀ := fun h => hq (Finset.mem_singleton.mp h)
      rw [asked_snoc, ite_eq_right hne, add_zero, market_snoc, ite_eq_right hq, ← ih h₀]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [purse_snoc, ite_eq_right fun h => hq h.1, mul_one]

variable [Nonempty J]

theorem purse_pos (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) (D : DatePrior) (i : ι) (j : J) (m t : ℕ) (h : Fin t → Bool) :
    0 < purse q gain step bits D i j m t h := by
  induction t with
  | zero => exact mul_pos (by positivity) (D.start_pos m)
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [purse_snoc]
    refine mul_pos (ih h₀) ?_
    split_ifs
    · linarith [bet_ge (market_sound q hg step bits D.sharing_bounds t h₀ i) (hg i)
        (boolToRat_in_unit b) j]
    · exact one_pos

/-- **The Virtual Trackers Fit into the Real Ones**: from its first asking on, no virtual tracker
holds more than the tracker it follows. -/
theorem purse_le_wealth (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) (D : DatePrior) (i : ι) (j : J) {m t : ℕ} {h : Fin t → Bool}
    (hm : m ≤ asked (one q) i t h) :
    purse q gain step bits D i j m t h ≤ (market q gain step bits D.sharing t h i j).2 := by
  have h1 := Finset.single_le_sum
    (f := fun m => purse q gain step bits D i j m t h)
      (fun m _ => (purse_pos q hg step bits D i j m t h).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  refine (h1.trans (sum_purse q gain step bits D i j t h).le).trans ?_
  exact mul_le_of_le_one_left (market_sound q hg step bits D.sharing_bounds t h i j).2.le
    (by linarith [D.late_nonneg (asked (one q) i t h + 1)])

theorem purse_le_one (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) {bits : J → ℕ} (hbits : ∑ j, (1 / 2 : ℚ) ^ bits j ≤ 1) (D : DatePrior) (i : ι)
    (j : J) (m t : ℕ) (h : Fin t → Bool) : purse q gain step bits D i j m t h ≤ 1 := by
  rcases Nat.lt_or_ge (asked (one q) i t h) m with hm | hm
  · rw [purse_of_early q gain step bits D i j hm.le, DatePrior.start]
    have h1 : (1 / 2 : ℚ) ^ bits j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 := D.late_anti.antitone (Nat.zero_le m)
    rw [D.late_zero] at h2
    exact (mul_le_of_le_one_left (D.start_pos m).le h1).trans
      (by linarith [D.late_nonneg (m + 1)] : D.late m - D.late (m + 1) ≤ 1)
  · exact (purse_le_wealth q hg step bits D i j hm).trans
      ((wealth_le q hg step bits D.sharing_bounds t h i j).trans hbits)

end Sharing

end Rati.Values.TrackerMarket
