/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Existence

/-!
# The silent alarm: every countable family of traders can be resisted, all of them cannot

An alarm may ring on any one day, or never. On day `n` the market prices "it rings today".
Then the day passes and the claim is settled.

* `insurer` is one causal trader. If today's insurance is cheap enough it buys a lot of it,
  otherwise it sells one unit. It exploits every market (`insurer_exploits`).
* Freezing what it does against one market gives a trader that ignores prices altogether, so
  it is continuous (`no_market_resists_all`). Yet every countable family of continuous traders
  is resisted by some market (`countable_resisted`).
* The mechanism is about rates. One trader forces the prices to have a finite total
  (`total_bounded`). For every unbounded weighting `q`, another forces the weighted total to be
  infinite (`weighted_unbounded`). Each countable list of weightings can be met, and no single
  sequence of prices meets them all.
-/

namespace Rati.LogicalInduction.SilentAlarm

open Rati.LogicalInduction Finset

/-- `some k` says that the alarm rings on day `k`, and `none` that it never rings. -/
abbrev World := Option ℕ

/-- The claim that the alarm rings on day `k`. -/
def rings (w : World) (k : ℕ) : ℚ := if w = some k then 1 else 0

/-- On day `n` the alarm is known to have been silent on all earlier days. -/
def silent : WorldStream World where
  atDay n := {w | ∀ k < n, w ≠ some k}
  anti _ _ h _ hw k hk := hw k (hk.trans_le h)

/-- Trade `q n` units of "rings today" on day `n`. -/
noncomputable def today (q : ℕ → ℚ) : Trader ℕ ℚ := fun n => Finsupp.single n (q n)

theorem profit_today (P : Market ℕ ℚ) (q : ℕ → ℚ) (w : World) (N : ℕ) :
    worldProfit P rings (today q) w N = ∑ n ∈ range (N + 1), q n * (rings w n - P n n) := by
  simp [worldProfit, dayProfit, today]

/-! ### The trader -/

/-- The number of purchases before day `n`. A purchase needs a price of at most `4 ^ (-c)`, where
`c` counts the earlier ones. -/
def bought (P : Market ℕ ℚ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if P n n ≤ (1 / 4) ^ bought P n then bought P n + 1 else bought P n

/-- Buy `2 ^ c` units when they are cheap enough, and otherwise sell one. -/
def units (P : Market ℕ ℚ) (n : ℕ) : ℚ :=
  if P n n ≤ (1 / 4) ^ bought P n then 2 ^ bought P n else -1

/-- The insurer as a strategy reading the market's prices. -/
noncomputable def insurer (P : Market ℕ ℚ) : Trader ℕ ℚ := today (units P)

theorem bought_causal {P Q : Market ℕ ℚ} {n : ℕ} (h : ∀ k < n, P k = Q k) :
    bought P n = bought Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bought, ih fun k hk => h k (hk.trans n.lt_succ_self), h n n.lt_succ_self]

theorem insurer_causal : IsCausal insurer := by
  intro P Q n h
  simp only [insurer, today, units, bought_causal fun k hk => h k hk.le, h n le_rfl]

/-- The cash account. Purchases cost less than two units in all, and each sale brings in at least
`e` when every sale is made at a price of at least `e`. -/
theorem cash (P : Market ℕ ℚ) {e : ℚ} (dear : ∀ n, (1 / 4) ^ bought P n < P n n → e ≤ P n n)
    (N : ℕ) : -2 + 2 * (1 / 2) ^ bought P N + ((N : ℚ) - bought P N) * e ≤
      ∑ n ∈ range N, units P n * -P n n := by
  induction N with
  | zero => simp [bought]
  | succ N ih =>
    rw [sum_range_succ]
    by_cases h : P N N ≤ (1 / 4) ^ bought P N
    · have u : units P N = 2 ^ bought P N := ite_eq_left_of_eq_true _ _ (eq_true h)
      have b : bought P (N + 1) = bought P N + 1 := ite_eq_left_of_eq_true _ _ (eq_true h)
      have r : (2 : ℚ) ^ bought P N * (1 / 4) ^ bought P N = (1 / 2) ^ bought P N := by
        rw [← mul_pow]; norm_num
      have := mul_le_mul_of_nonneg_left h (pow_nonneg zero_le_two (bought P N))
      rw [r] at this
      rw [u, b, pow_succ]
      push_cast
      linarith
    · have u : units P N = -1 := ite_eq_right_of_eq_false _ _ (eq_false h)
      have b : bought P (N + 1) = bought P N := ite_eq_right_of_eq_false _ _ (eq_false h)
      have := dear N (not_le.mp h)
      rw [u, b]
      push_cast
      linarith

theorem cash_ge (P : Market ℕ ℚ) (N : ℕ) : -2 ≤ ∑ n ∈ range N, units P n * -P n n := by
  have := cash P (e := 0) (fun n h => (lt_trans (by positivity) h).le) N
  have : (0 : ℚ) < (1 / 2) ^ bought P N := by positivity
  linarith

/-- At most one of the claims pays, so the payoffs lose at most one unit. -/
theorem payoff_ge {q : ℕ → ℚ} (hq : ∀ n, -1 ≤ q n) (w : World) (N : ℕ) :
    -1 ≤ ∑ n ∈ range N, q n * rings w n := by
  cases w with
  | none => simp [rings]
  | some k =>
    simp only [rings, Option.some.injEq, mul_ite, mul_one, mul_zero, sum_ite_eq]
    split
    · exact hq k
    · norm_num

theorem profit_split (P : Market ℕ ℚ) (q : ℕ → ℚ) (w : World) (N : ℕ) :
    worldProfit P rings (today q) w N =
      ∑ n ∈ range (N + 1), q n * rings w n + ∑ n ∈ range (N + 1), q n * -P n n := by
  rw [profit_today, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by ring

/-- **One causal trader exploits every market.** Nothing is assumed about the prices. -/
theorem insurer_exploits (P : Market ℕ ℚ) : ExploitsStream silent rings P (insurer P) := by
  refine ⟨⟨3, fun N w _ => ?_⟩, fun M => ?_⟩
  · rw [insurer, profit_split]
    have := payoff_ge (q := units P) (fun n => by
      unfold units; split
      · exact le_trans (by norm_num) (pow_nonneg zero_le_two _)
      · exact le_rfl) w (N + 1)
    linarith [cash_ge P (N + 1)]
  by_cases many : ∀ c, ∃ n, c ≤ bought P n
  · -- On the day of a huge purchase, the alarm might still ring.
    obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (M + 2) (one_lt_two (α := ℚ))
    obtain ⟨n, small, big⟩ : ∃ n, bought P n ≤ c ∧ c < bought P (n + 1) := by
      obtain ⟨m, hm⟩ := many (c + 1)
      induction m with
      | zero => simp [bought] at hm
      | succ m ih =>
        by_cases h : c + 1 ≤ bought P m
        · exact ih h
        · exact ⟨m, by omega, hm⟩
    have buy : P n n ≤ (1 / 4) ^ bought P n := by
      by_contra h
      simp only [bought, h, ite_false] at big
      omega
    have eq : bought P n = c := by
      simp only [bought, buy, ite_true] at big
      omega
    refine ⟨n, some n, fun k hk h => hk.ne (Option.some.inj h).symm, ?_⟩
    rw [insurer, profit_split]
    have pay : ∑ m ∈ range (n + 1), units P m * rings (some n) m = 2 ^ c := by
      rw [← eq, ← show units P n = 2 ^ bought P n from ite_eq_left_of_eq_true _ _ (eq_true buy)]
      simp [rings]
    rw [pay]
    linarith [cash_ge P (n + 1)]
  · -- Otherwise every sale is made above a fixed price, and almost every day has one.
    push Not at many
    obtain ⟨c, hc⟩ := many
    have pos : (0 : ℚ) < (1 / 4) ^ c := by positivity
    have gain := cash P (e := (1 / 4) ^ c) fun n h =>
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hc n).le).trans h.le
    obtain ⟨k, hk⟩ := Archimedean.arch (M + 3) pos
    refine ⟨k + c, none, fun _ _ h => Option.some_ne_none _ h.symm, ?_⟩
    rw [insurer, profit_split]
    have hb : (bought P (k + c + 1) : ℚ) ≤ c := by exact_mod_cast (hc _).le
    have : (k : ℚ) * (1 / 4) ^ c ≤
        (((k + c + 1 : ℕ) : ℚ) - bought P (k + c + 1)) * (1 / 4) ^ c := by
      apply mul_le_mul_of_nonneg_right _ pos.le
      push_cast
      linarith
    have : (0 : ℚ) < (1 / 2) ^ bought P (k + c + 1) := by positivity
    rw [nsmul_eq_mul] at hk
    simp only [rings, reduceCtorEq, ite_false, mul_zero, sum_const_zero]
    linarith [gain (k + c + 1)]

/-! ### No market for all, a market for each countable family -/

/-- A trader that ignores prices. -/
def blind (q : ℕ → ℚ) : ExprStrategy ℕ ℚ where
  day n := ⟨[(n, .const (q n))]⟩
  causal n := by simp [DayStrategy.rank, ExpressibleFeature.rank]

theorem blind_eq (q : ℕ → ℚ) (P : Market ℕ ℚ) : (blind q).toTrader P = today q := by
  funext n
  simp [ExprStrategy.toTrader, blind, DayStrategy.toPortfolio, ExpressibleFeature.eval, today]

/-- Every market is exploited by a trader that never looks at a price. -/
theorem no_market_resists_all (P : Market ℕ ℚ) :
    ∃ q : ℕ → ℚ, ExploitsStream silent rings P ((blind q).toTrader P) :=
  ⟨units P, by rw [blind_eq]; exact insurer_exploits P⟩

/-- Every countable family of continuous traders is resisted by some market. -/
theorem countable_resisted (S : ℕ → ExprStrategy ℕ ℚ) :
    ∃ P : Market ℕ ℚ, (∀ d k, 0 ≤ P d k ∧ P d k ≤ 1) ∧
      ∀ i, ¬ ExploitsStream silent rings P ((S i).toTrader P) := by
  obtain ⟨P, hP, h⟩ := Existence.lia_exists_boolean_worlds (W := silent) (eval := rings)
    (fun w _ k => by unfold rings; split <;> simp)
    ⟨Set.range S, S, fun _ h => h⟩
  exact ⟨P, hP, fun i => h _ ⟨S i, ⟨i, rfl⟩, rfl⟩⟩

/-! ### Two demands that no single price sequence meets

The traders here ignore prices, so both demands are already made within the continuous class. -/

/-- Selling one unit every day forces the prices of an alarm that stays silent to have a finite
total. -/
theorem total_bounded {P : Market ℕ ℚ} (pos : ∀ n, 0 ≤ P n n)
    (h : ¬ ExploitsStream silent rings P ((blind fun _ => -1).toTrader P)) :
    ∃ B, ∀ N, ∑ n ∈ range N, P n n ≤ B := by
  rw [blind_eq] at h
  by_contra! big
  refine h ⟨⟨1, fun N w _ => ?_⟩, fun M => ?_⟩
  · rw [profit_split]
    have := payoff_ge (q := fun _ => -1) (fun _ => le_rfl) w (N + 1)
    have : ∑ n ∈ range (N + 1), (-1 : ℚ) * -P n n = ∑ n ∈ range (N + 1), P n n :=
      sum_congr rfl fun n _ => by ring
    have := sum_nonneg fun n (_ : n ∈ range (N + 1)) => pos n
    linarith
  · obtain ⟨N, hN⟩ := big M
    refine ⟨N, none, fun _ _ h => Option.some_ne_none _ h.symm, ?_⟩
    rw [profit_split]
    have : ∑ n ∈ range (N + 1), (-1 : ℚ) * -P n n = ∑ n ∈ range (N + 1), P n n :=
      sum_congr rfl fun n _ => by ring
    rw [sum_range_succ (fun n => P n n)] at this
    simp only [rings, reduceCtorEq, ite_false, mul_zero, sum_const_zero]
    linarith [pos N]

/-- **No rate may be named in advance.** Buying on any schedule `q` with no upper bound forces
the prices weighted by `q` to have an infinite total. -/
theorem weighted_unbounded {P : Market ℕ ℚ} {q : ℕ → ℚ} (hq : ∀ n, 0 ≤ q n)
    (large : ∀ M, ∃ n, M < q n)
    (h : ¬ ExploitsStream silent rings P ((blind q).toTrader P)) :
    ∀ B, ∃ N, B < ∑ n ∈ range N, q n * P n n := by
  rw [blind_eq] at h
  by_contra! small
  obtain ⟨B, hB⟩ := small
  have cost (N) : -B ≤ ∑ n ∈ range N, q n * -P n n := by
    simp only [mul_neg, sum_neg_distrib]
    exact neg_le_neg (hB N)
  refine h ⟨⟨B, fun N w _ => ?_⟩, fun M => ?_⟩
  · rw [profit_split]
    have : 0 ≤ ∑ n ∈ range (N + 1), q n * rings w n :=
      sum_nonneg fun n _ => mul_nonneg (hq n) (by unfold rings; split <;> norm_num)
    linarith [cost (N + 1)]
  · obtain ⟨n, hn⟩ := large (M + B)
    refine ⟨n, some n, fun k hk h => hk.ne (Option.some.inj h).symm, ?_⟩
    rw [profit_split]
    have : ∑ m ∈ range (n + 1), q m * rings (some n) m = q n := by
      simp [rings]
    linarith [cost (n + 1)]

end Rati.LogicalInduction.SilentAlarm
