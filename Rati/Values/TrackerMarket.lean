/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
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
* **`bet_ge`**: a tracker never loses more than a quarter of its wealth on one answer, since a
  tracker that is wrong about an answer cannot disagree much with a forecast that is also wrong.
* **`purse_le_wealth`**: with the share `1 / (n + 2) ^ 2` after asking number `n`, each tracker
  always holds at least what a virtual tracker would hold that copies it but starts betting at
  asking `m` with a fraction `1 / ((m + 1) * (m + 2))` of its starting wealth. These fractions add
  up to `1`.

`MarketGuarantee` bounds the errors of the forecasts. `ChangingSpeeds` applies this to steps
`1 / 8, 1 / 16, …`. `CalmThenChange` shows that the sharing is needed, and that no method avoids a
cost that grows with the logarithm of the length of a calm.
-/

namespace Rati.Values.TrackerMarket

open scoped BigOperators
open Rati.LogicalInduction.AdaptiveBanditOmniprediction Rati.LogicalInduction.BanditDefensiveLI
open Rati.LogicalInduction.PerformativeOmniprediction
open Rati.Values.RareQuestions Rati.Values.RunningAverage Rati.Values.DriftingValues

/-! ## §1. The market -/

section Market

variable {J : Type*} [Fintype J]

/-- What each tracker holds: its estimate and its wealth. -/
abbrev Holdings (J : Type*) := J → ℚ × ℚ

/-- The forecast of the market: the average of the estimates, weighted by wealth. -/
def price (s : Holdings J) : ℚ := (∑ j, (s j).2 * (s j).1) / ∑ j, (s j).2

/-- The bet of tracker `j` on the surprise `b - p`, where `p` is the forecast, as a share of its
wealth. The stake is proportional to its disagreement with the forecast. -/
def bet (g : ℚ) (s : Holdings J) (b : ℚ) (j : J) : ℚ :=
  ((s j).1 - price s) * (b - price s) / g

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

/-- **Safe Bets**: a tracker cannot lose more than a quarter of its wealth on one answer. -/
theorem bet_ge {s : Holdings J} (hs : Sound s) {g b : ℚ} (hg : 1 ≤ g) (hb : 0 ≤ b ∧ b ≤ 1)
    (j : J) : -(1 / 4) ≤ bet g s b j := by
  have hg0 : 0 < g := by linarith
  rw [bet, le_div_iff₀ hg0]
  rcases le_total 0 (((s j).1 - price s) * (b - price s)) with h | h
  · linarith
  · have h1 := loser_near hs hb j h
    rw [← abs_mul, abs_of_nonpos h] at h1
    nlinarith [sq_nonneg (|b - price s| - 1 / 2)]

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
  calc _ = ∑ j, ((s j).2 + (b - price s) / g * ((s j).2 * ((s j).1 - price s))) :=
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

section Sharing

/-- The share of wealth handed out again after asking number `n`. -/
def sharing (n : ℕ) : ℚ := 1 / (n + 2) ^ 2

theorem sharing_bounds (n : ℕ) : 0 ≤ sharing n ∧ sharing n < 1 := by
  refine ⟨by unfold sharing; positivity, ?_⟩
  rw [sharing, div_lt_one (by positivity)]
  have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Bits it takes to name the starting point `m`. -/
def dateBits (m : ℕ) : ℕ := Nat.clog 2 ((m + 1) * (m + 2))

theorem dateBits_ge (m : ℕ) : ((m : ℚ) + 1) * (m + 2) ≤ 2 ^ dateBits m := by
  exact_mod_cast Nat.le_pow_clog one_lt_two ((m + 1) * (m + 2))

theorem dateBits_sum_le (M : ℕ) : ∑ m ∈ Finset.range M, (1 / 2 : ℚ) ^ dateBits m ≤ 1 := by
  have h : ∀ M : ℕ, ∑ m ∈ Finset.range M, 1 / (((m : ℚ) + 1) * (m + 2)) = 1 - 1 / (M + 1) :=
    fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  calc _ ≤ ∑ m ∈ Finset.range M, 1 / (((m : ℚ) + 1) * (m + 2)) :=
        Finset.sum_le_sum fun m _ => by
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity) (dateBits_ge m)
    _ ≤ 1 := by
        rw [h]
        have : (0 : ℚ) ≤ 1 / (M + 1) := by positivity
        linarith

variable {J : Type*} [Fintype J] {ι : Type*} [DecidableEq ι]

/-- Wealth of a virtual tracker that follows `j` and starts betting at asking number `m`. -/
def purse (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ) (i : ι)
    (j : J) (m : ℕ) : (t : ℕ) → (Fin t → Bool) → ℚ
  | 0, _ => (1 / 2) ^ bits j / ((m + 1) * (m + 2))
  | t + 1, h =>
    let s := market q gain step bits sharing t (Fin.init h) i
    purse q gain step bits i j m t (Fin.init h) *
      if i = q t (Fin.init h) ∧ m ≤ asked (one q) i t (Fin.init h) then
        1 + bet (gain i) s (boolToRat (h (Fin.last t))) j else 1

theorem purse_snoc (q : (t : ℕ) → (Fin t → Bool) → ι) (gain : ι → ℚ) (step : J → ℚ) (bits : J → ℕ)
    (i : ι) (j : J) (m t : ℕ) (h₀ : Fin t → Bool) (b : Bool) :
    purse q gain step bits i j m (t + 1) (Fin.snoc h₀ b) = purse q gain step bits i j m t h₀ *
      if i = q t h₀ ∧ m ≤ asked (one q) i t h₀ then
        1 + bet (gain i) (market q gain step bits sharing t h₀ i) (boolToRat b) j else 1 := by
  conv_lhs => unfold purse
  simp only [Fin.init_snoc, Fin.snoc_last]

variable [Nonempty J]

theorem purse_pos (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) (i : ι) (j : J) (m t : ℕ) (h : Fin t → Bool) :
    0 < purse q gain step bits i j m t h := by
  induction t with
  | zero =>
    simp only [purse]
    positivity
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    rw [purse_snoc]
    refine mul_pos (ih h₀) ?_
    split_ifs
    · linarith [bet_ge (market_sound q hg step bits sharing_bounds t h₀ i) (hg i)
        (boolToRat_in_unit b) j]
    · exact one_pos

/-- **The Virtual Trackers Fit into the Real Ones**: after `n` askings tracker `j` holds at least
the wealth of each virtual tracker that follows it, times `(n + 2) / (n + 1)`. -/
theorem purse_le_wealth (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) (bits : J → ℕ) (i : ι) (j : J) (m t : ℕ) (h : Fin t → Bool) :
    let n := asked (one q) i t h
    let w := (market q gain step bits sharing t h i j).2
    (1 / 2) ^ bits j / ((n : ℚ) + 1) ^ 2 ≤ w ∧
      (n < m → purse q gain step bits i j m t h = (1 / 2) ^ bits j / ((m + 1) * (m + 2))) ∧
        (m ≤ n → ((n : ℚ) + 2) / (n + 1) * purse q gain step bits i j m t h ≤ w) := by
  induction t with
  | zero =>
    refine ⟨by simp [asked, market], fun _ => rfl, fun hm => ?_⟩
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    simp only [asked, market, purse]
    norm_num
    linarith
  | succ t ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    intro n w
    obtain ⟨hfloor, hbefore, hafter⟩ := ih h₀
    by_cases hq : i = q t h₀
    · set n₀ := asked (one q) i t h₀ with hn₀
      have hn : n = n₀ + 1 := by
        simp only [n]
        rw [asked_snoc, ite_eq_left (Finset.mem_singleton.mpr hq)]
      set s := market q gain step bits sharing t h₀ i with hs
      have hsound : Sound s := market_sound q hg step bits sharing_bounds t h₀ i
      set π : ℚ := (1 / 2) ^ bits j with hπ
      have hπ0 : 0 < π := by positivity
      have hz : 0 < 1 + bet (gain i) s (boolToRat b) j := by
        linarith [bet_ge hsound (hg i) (boolToRat_in_unit b) j]
      have hw : w = (1 - sharing n₀) * ((s j).2 * (1 + bet (gain i) s (boolToRat b) j)) +
          sharing n₀ * π := by
        simp only [w]
        rw [market_snoc, ite_eq_left hq]
        rfl
      have hkeep : 0 < 1 - sharing n₀ := by linarith [(sharing_bounds n₀).2]
      have hwin : 0 < (s j).2 * (1 + bet (gain i) s (boolToRat b) j) := mul_pos (hsound j).2 hz
      have hfloor' : π / ((n : ℚ) + 1) ^ 2 ≤ w := by
        rw [hw, hn, sharing]
        push_cast
        have h1 : π / ((n₀ : ℚ) + 1 + 1) ^ 2 = 1 / ((n₀ : ℚ) + 2) ^ 2 * π := by
          rw [show (n₀ : ℚ) + 1 + 1 = n₀ + 2 by ring]
          ring
        rw [h1]
        have := mul_nonneg hkeep.le hwin.le
        rw [sharing] at this
        linarith
      refine ⟨hfloor', fun hlt => ?_, fun hle => ?_⟩
      · rw [purse_snoc, ite_eq_right (by omega), mul_one]
        exact hbefore (by omega)
      · rcases Nat.lt_or_ge n₀ m with hm | hm
        · -- The virtual tracker starts with the next asking.
          obtain rfl : m = n := by omega
          have h1 : purse q gain step bits i j n (t + 1) (Fin.snoc h₀ b) =
              π / (((n : ℚ) + 1) * (n + 2)) := by
            rw [purse_snoc, ite_eq_right (by omega), mul_one]
            exact hbefore hm
          rw [h1]
          refine le_trans (le_of_eq ?_) hfloor'
          field_simp
        · have h1 := hafter hm
          rw [purse_snoc, ite_eq_left ⟨hq, hm⟩, hw, hn]
          set P := purse q gain step bits i j m t h₀
          have h2 : (((n₀ + 1 : ℕ) : ℚ) + 2) / ((n₀ + 1 : ℕ) + 1) =
              (1 - sharing n₀) * (((n₀ : ℚ) + 2) / (n₀ + 1)) := by
            rw [sharing]
            push_cast
            field_simp
            ring
          have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hz.le) hkeep.le
          have h4 : 0 ≤ sharing n₀ * π := mul_nonneg (sharing_bounds n₀).1 hπ0.le
          rw [h2]
          calc _ = (1 - sharing n₀) * (((n₀ : ℚ) + 2) / (n₀ + 1) * P *
                (1 + bet (gain i) s (boolToRat b) j)) := by ring
            _ ≤ (1 - sharing n₀) * ((s j).2 * (1 + bet (gain i) s (boolToRat b) j)) := h3
            _ ≤ _ := le_add_of_nonneg_right h4
    · have hne : i ∉ one q t h₀ := fun h => hq (Finset.mem_singleton.mp h)
      have hn : n = asked (one q) i t h₀ := by
        simp only [n]
        rw [asked_snoc, ite_eq_right hne, add_zero]
      have hw : w = (market q gain step bits sharing t h₀ i j).2 := by
        simp only [w]
        rw [market_snoc, ite_eq_right hq]
      rw [purse_snoc, ite_eq_right (fun h => hq h.1), mul_one, hn, hw]
      exact ⟨hfloor, hbefore, hafter⟩

theorem purse_le_one (q : (t : ℕ) → (Fin t → Bool) → ι) {gain : ι → ℚ} (hg : ∀ i, 1 ≤ gain i)
    (step : J → ℚ) {bits : J → ℕ} (hbits : ∑ j, (1 / 2 : ℚ) ^ bits j ≤ 1) (i : ι) (j : J)
    (m t : ℕ) (h : Fin t → Bool) : purse q gain step bits i j m t h ≤ 1 := by
  obtain ⟨-, hbefore, hafter⟩ := purse_le_wealth q hg step bits i j m t h
  rcases Nat.lt_or_ge (asked (one q) i t h) m with hm | hm
  · rw [hbefore hm]
    have h1 : (1 / 2 : ℚ) ^ bits j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [div_le_one (by positivity)]
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    nlinarith
  · set n := asked (one q) i t h
    have hP := purse_pos q hg step bits i j m t h
    have h1 : 1 ≤ ((n : ℚ) + 2) / (n + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc _ ≤ ((n : ℚ) + 2) / (n + 1) * purse q gain step bits i j m t h :=
          le_mul_of_one_le_left hP.le h1
      _ ≤ _ := hafter hm
      _ ≤ _ := (wealth_le q hg step bits sharing_bounds t h i j).trans hbits

end Sharing

end Rati.Values.TrackerMarket
