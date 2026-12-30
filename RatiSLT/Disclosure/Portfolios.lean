/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InductionSettlement
import Rati.LogicalInduction.Imprecise

/-!
# Bid and ask conditions for unlimited disclosure portfolios

Each claim is revealed true after its date. Until then every
assignment to the outstanding claims is possible. Traders may rebalance
a finite portfolio of arbitrary size and maturity each day.

For purchases the key resource is the sum of the largest ask discounts
available that day. For unrestricted short positions a second condition
is needed, a uniform late gap between outstanding bids and one. A
capital estimate gives sufficiency. The necessity witnesses are daily
purchases of prompt claims and sparse short sales at bids tending to one.
-/

noncomputable section
namespace Rati.SLT.Disclosure.Dated

open LogicalInduction LogicalInduction.Imprecise Filter

variable {Φ : Type*} (τ : Φ → ℕ) (M : BidAskMarket Φ ℝ) (T : Trader Φ ℝ)

/-- Arbitrary disclosure dates, with simultaneous disclosures allowed. -/
def live : WorldStream (Φ → Bool) where
  atDay n := {w | ∀ i, τ i < n → w i = true}
  anti _ _ h _ hw i hi := hw i (hi.trans_le h)

def yes : Φ → Bool := fun _ => true

def payoff (w : Φ → Bool) (i : Φ) : ℝ := if w i then 1 else 0

theorem plausible (n : ℕ) : yes ∈ (live τ).atDay n := fun _ _ => rfl

/-- Marked profit of the first n portfolios, before day n. -/
def value (n : ℕ) (w : Φ → Bool) := ∑ k ∈ Finset.range n, bidAskDayProfit M payoff T w k

theorem value_succ (n : ℕ) (w : Φ → Bool) :
    value M T (n + 1) w = value M T n w + bidAskDayProfit M payoff T w n :=
  Finset.sum_range_succ ..

/-- A live assignment in which exactly today's outstanding buys
fail. Today's shorts are marked at their least favorable payout. -/
def adverse (n : ℕ) (i : Φ) : Bool := decide (τ i < n ∨ T n i < 0)

theorem adverse_live (n : ℕ) : adverse τ T n ∈ (live τ).atDay n :=
  fun _ h => decide_eq_true (.inl h)

/-- Gross volume sold among outstanding claims. -/
def sold (n : ℕ) (i : Φ) (q : ℝ) := if n ≤ τ i ∧ q < 0 then -q else 0

def shorts (n : ℕ) := (T n).sum (sold τ n)

def totalShorts (n : ℕ) := ∑ k ∈ Finset.range n, shorts τ T k

theorem sold_nonneg (n : ℕ) (i : Φ) (q : ℝ) : 0 ≤ sold τ n i q := by
  unfold sold
  split_ifs with h
  · exact neg_nonneg.mpr h.2.le
  exact le_rfl

theorem shorts_nonneg (n : ℕ) : 0 ≤ shorts τ T n :=
  Finset.sum_nonneg fun _ _ => sold_nonneg ..

theorem totalShorts_mono : Monotone (totalShorts τ T) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun i _ _ => shorts_nonneg _ _ i

/-- Relative to the all-true path, the upside from marking any
remaining liabilities is at most the cumulative gross short volume. -/
theorem mark_le (n : ℕ) {w : Φ → Bool} (hw : w ∈ (live τ).atDay n) :
    value M T (n + 1) w ≤ value M T (n + 1) yes + totalShorts τ T (n + 1) := by
  rw [value, value, totalShorts, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [bidAskDayProfit, bidAskPortfolioProfit, shorts, Finsupp.sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases ht : τ i < k
  · simp [bidAskTerm, payoff, yes, hw i (ht.trans_le hk'), sold, ht.not_ge]
  have hi : k ≤ τ i := le_of_not_gt ht
  simp only [bidAskTerm, payoff, yes, ite_true, sold, hi, true_and]
  split_ifs <;> linarith

/-- Already resolved positions have no positive profit. Every open
ask discount is at most d and every open bid discount is at least c. -/
structure Band (n : ℕ) (d c : ℝ) : Prop where
  settled : ∀ i, τ i < n → M.bid n i ≤ 1 ∧ 1 ≤ M.ask n i
  pending : ∀ i, n ≤ τ i → M.bid n i ≤ 1 - c ∧ 1 - d ≤ M.ask n i

variable {τ M} {d c : ℝ} {n : ℕ}

/-- A new short costs at least c per share on the all-true path.
A new buy can earn at most d times its full mark difference. -/
theorem Band.term (h : Band τ M n d c) (i : Φ) :
    bidAskTerm M payoff yes n i (T n i) + c * sold τ n i (T n i) ≤
      d * (bidAskTerm M payoff yes n i (T n i) -
        bidAskTerm M payoff (adverse τ T n) n i (T n i)) := by
  rcases lt_or_ge (τ i) n with ht|ht
  · obtain ⟨hb, ha⟩ := h.settled i ht
    simp only [bidAskTerm, payoff, yes, adverse, ht, true_or, decide_true, ite_true, sold,
      ht.not_ge, false_and, ite_false, mul_zero, add_zero, sub_self]
    split_ifs with hq
    · exact mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr ha)
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hq) (sub_nonneg.mpr hb)
  obtain ⟨hb, ha⟩ := h.pending i ht
  rcases le_or_gt 0 (T n i) with hq|hq
  · simp [bidAskTerm, payoff, yes, adverse, ht.not_gt, sold, hq, hq.not_gt]
    nlinarith [mul_le_mul_of_nonneg_left ha hq]
  simp [bidAskTerm, payoff, yes, adverse, ht, sold, hq, hq.not_ge]
  nlinarith [mul_le_mul_of_nonpos_left hb hq.le]

theorem Band.day (h : Band τ M n d c) :
    bidAskDayProfit M payoff T yes n + c * shorts τ T n ≤
      d * (bidAskDayProfit M payoff T yes n - bidAskDayProfit M payoff T (adverse τ T n) n) := by
  simp only [bidAskDayProfit, bidAskPortfolioProfit, Finsupp.sum, shorts,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => h.term T i


variable {T} {D : Pay}

/-- A reserve account A bounds the total live mark advantage over
the realized path. Each increase must be charged against today's
profit, at rate c. -/
structure Reserve (τ : Φ → ℕ) (M : BidAskMarket Φ ℝ) (T : Trader Φ ℝ)
    (D A : Pay) (c : ℝ) : Prop where
  rate : c ∈ Set.Ioc (0 : ℝ) 1
  nonneg : ∀ n, 0 ≤ A n
  mono : Monotone A
  bound : ∀ n, ∀ w ∈ (live τ).atDay n,
    value M T (n + 1) w ≤ value M T (n + 1) yes + A (n + 1)
  charge : ∀ᶠ n in atTop,
    bidAskDayProfit M payoff T yes n + c * (A (n + 1) - A n) ≤
      D n * (bidAskDayProfit M payoff T yes n - bidAskDayProfit M payoff T (adverse τ T n) n)

namespace Reserve

variable {A : Pay} (h : Reserve τ M T D A c) {B : ℝ}
  (hf : ∀ n, ∀ w ∈ (live τ).atDay n, -B ≤ value M T (n + 1) w)

include h hf

theorem capital (n : ℕ) :
    value M T (n + 1) yes + A (n + 1) + B ≤
      (value M T (n + 1) yes + B + c * A (n + 1)) / c := by
  rw [le_div_iff₀ h.rate.1]
  have hp := mul_le_of_le_one_right
    (show 0 ≤ value M T (n + 1) yes + B by linarith [hf n yes (plausible τ n)]) h.rate.2
  linarith

/-- The loss floor applied to the adverse assignment limits the size
of today's purchases, even if earlier positions are being unwound. -/
theorem purchases {n : ℕ} (hn : 0 < n) :
    bidAskDayProfit M payoff T yes n - bidAskDayProfit M payoff T (adverse τ T n) n ≤
      (value M T (n + 1) yes + B + c * A (n + 1)) / c := by
  have hw := adverse_live τ T n
  have hp : value M T n (adverse τ T n) ≤ value M T n yes + A n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact h.bound m _ ((live τ).anti (Nat.le_succ m) hw)
  refine le_trans ?_ (h.capital hf n)
  rw [value_succ]
  have hh := hf n _ hw
  rw [value_succ] at hh
  linarith [h.mono (Nat.le_succ n)]

/-- With summable purchase discounts a funded portfolio has a
uniform upper bound across every live world. The proof controls
capital plus the reserve, including unlimited gross short volume
when a positive bid gap pays for it. -/
theorem bounded (hd : ∀ n, 0 ≤ D n) (hs : Summable D) :
    ∃ K : ℝ, ∀ n, ∀ w ∈ (live τ).atDay n, value M T (n + 1) w ≤ K := by
  let f := fun n => value M T n yes + B + c * A n
  have he : ∀ᶠ n in atTop, 0 ≤ f (n + 1) ∧ f (n + 1) ≤ f n + f (n + 1) * (D n / c) := by
    filter_upwards [h.charge, eventually_gt_atTop 0] with n hn hp
    have hn' := hn.trans (mul_le_mul_of_nonneg_left (h.purchases hf hp) (hd n))
    have hh : bidAskDayProfit M payoff T yes n + c * (A (n + 1) - A n) ≤
        f (n + 1) * (D n / c) := hn'.trans_eq (by unfold f; ring)
    constructor
    · unfold f
      exact add_nonneg (by linarith [hf n _ (plausible τ n)]) (mul_nonneg h.rate.1.le
        (h.nonneg _))
    unfold f at *
    linarith [value_succ M T n yes]
  obtain ⟨K, hk⟩ := growth_bound (fun n => div_nonneg (hd n) h.rate.1.le) (hs.div_const c) he
  refine ⟨K / c - B, fun n w hw => ?_⟩
  rw [le_sub_iff_add_le]
  exact (add_le_add_left (h.bound n w hw) B).trans ((h.capital hf n).trans
    (div_le_div_of_nonneg_right (hk _) h.rate.1.le))

omit hf in
theorem safe (hd : ∀ n, 0 ≤ D n) (hs : Summable D) :
    ¬ ExploitsBidAsk (live τ) payoff M T := by
  rintro ⟨⟨B, hb⟩, hu⟩
  obtain ⟨K, hk⟩ := h.bounded hb hd hs
  obtain ⟨n, w, hw, hi⟩ := hu K
  exact hi.not_ge (hk n w hw)

end Reserve

/-- A positive bid gap ultimately pays for all short sales. Nothing
else is required of a trader, even the size of each finite support
can grow arbitrarily. -/
theorem unrestricted (hd : ∀ n, 0 ≤ D n) (hs : Summable D) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hb : ∀ᶠ n in atTop, Band τ M n (D n) c) :
    IsBidAskLogicalInductor (live τ) payoff Set.univ M := by
  intro T _
  apply Reserve.safe (A := totalShorts τ T) (c := c) _ hd hs
  refine ⟨hc, fun n => Finset.sum_nonneg fun _ _ => shorts_nonneg .., totalShorts_mono ..,
    fun n _ hw => mark_le _ _ _ _ hw, ?_⟩
  filter_upwards [hb] with n hn
  rw [totalShorts, Finset.sum_range_succ, ← totalShorts, add_sub_cancel_left]
  exact hn.day T


/-- The mark from all *net* short positions still outstanding.
In particular a buy-back cancels the original sale. Prices cancel
when comparing the same book in two different worlds. -/
def adjustment (T : Trader Φ ℝ) (n : ℕ) (w : Φ → Bool) :=
  ∑ k ∈ Finset.range n, (T k).sum fun i q => q * (payoff w i - 1)

theorem value_eq (M : BidAskMarket Φ ℝ) (T : Trader Φ ℝ) (n : ℕ) (w : Φ → Bool) :
    value M T n w = value M T n yes + adjustment T n w := by
  rw [value, value, adjustment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [bidAskDayProfit, bidAskPortfolioProfit, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [bidAskTerm, payoff, yes, ite_true]
  split_ifs <;> ring

/-- Prices and transaction costs play no role in this eligibility
condition. Any portfolios with uniformly bounded outstanding short
exposure are allowed, regardless of the number of rebalances. -/
def limited (τ : Φ → ℕ) : Set (Trader Φ ℝ) :=
  {T | ∃ A : ℝ, 0 ≤ A ∧ ∀ n, ∀ w ∈ (live τ).atDay n, adjustment T (n + 1) w ≤ A}

theorem of_limited (hd : ∀ n, 0 ≤ D n) (hs : Summable D)
    (hb : ∀ᶠ n in atTop, Band τ M n (D n) 0) :
    IsBidAskLogicalInductor (live τ) payoff (limited τ) M := by
  rintro T ⟨A, ha, he⟩
  apply Reserve.safe (A := fun _ => A) (c := 1) _ hd hs
  refine ⟨⟨one_pos, le_rfl⟩, fun _ => ha, monotone_const, fun n w hw => ?_, ?_⟩
  · rw [value_eq M T _ w]
    exact add_le_add le_rfl (he n w hw)
  filter_upwards [hb] with n hn
  simpa only [sub_self, mul_zero, zero_mul] using hn.day T

/-- Buy one newly maturing claim on each date. -/
def prompt (p : ℕ → Φ) : Trader Φ ℝ := fun n => Finsupp.single (p n) 1

theorem prompt_limited (τ : Φ → ℕ) (p : ℕ → Φ) : prompt p ∈ limited τ := by
  refine ⟨0, le_rfl, fun _ w _ => Finset.sum_nonpos fun i _ => ?_⟩
  simp [prompt, Finsupp.sum_single_index, payoff]
  split <;> norm_num

variable {p : ℕ → Φ}

theorem prompt_profit (hp : ∀ n, τ (p n) = n) (M : BidAskMarket Φ ℝ)
    {n : ℕ} {w : Φ → Bool} (hw : w ∈ (live τ).atDay n) :
    bidAskWorldProfit M payoff (prompt p) w n =
      (∑ k ∈ Finset.range (n + 1), (1 - M.ask k (p k))) + (payoff w (p n) - 1) := by
  have h : ∑ k ∈ Finset.range n, bidAskDayProfit M payoff (prompt p) w k =
      ∑ k ∈ Finset.range n, (1 - M.ask k (p k)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have he := hw (p k) (by rwa [hp, ← Finset.mem_range])
    simp [bidAskDayProfit, prompt, bidAskTerm, payoff, he]
  rw [bidAskWorldProfit, Finset.sum_range_succ, h, Finset.sum_range_succ]
  simp only [bidAskDayProfit, prompt, bidAskPortfolioProfit_single, bidAskTerm,
    zero_le_one, ite_true, one_mul]
  ring

theorem prompt_exploits (hp : ∀ n, τ (p n) = n) (hd : ∀ n, 0 ≤ D n)
    (ha : ∀ n, M.ask n (p n) ≤ 1 - D n) (hs : ¬ Summable D) :
    ExploitsBidAsk (live τ) payoff M (prompt p) := by
  have hl (n) : ∑ k ∈ Finset.range (n + 1), D k ≤
      ∑ k ∈ Finset.range (n + 1), (1 - M.ask k (p k)) :=
    Finset.sum_le_sum fun k _ => by linarith [ha k]
  constructor
  · refine ⟨1, fun n w hw => ?_⟩
    rw [prompt_profit hp M hw]
    have hp' : 0 ≤ payoff w (p n) := by unfold payoff; split <;> norm_num
    linarith [(Finset.sum_nonneg (s := Finset.range (n + 1)) fun i _ => hd i).trans (hl n)]
  intro K
  obtain ⟨n, hn⟩ := (((not_summable_iff_tendsto_nat_atTop_of_nonneg hd).mp hs
    ).eventually_gt_atTop K).exists
  refine ⟨n, yes, plausible τ n, ?_⟩
  rw [prompt_profit hp M (plausible τ n)]
  simp only [payoff, yes, ite_true, sub_self, add_zero]
  exact (hn.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_succ _)) (fun i _ _ => hd i))).trans_le (hl n)


/-- An eventual uniform gap for every outstanding bid. This includes
all future maturities, even when infinitely many claims are listed. -/
def Gap (τ : Φ → ℕ) (M : BidAskMarket Φ ℝ) :=
  ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, n ≤ τ i → M.bid n i ≤ 1 - c

/-- A seller can demand any sequence of positive error tolerances
on a strictly increasing sequence of trading days. -/
theorem sparse {e : Pay} (he : ∀ k, 0 < e k) (h : ¬Gap τ M) :
    ∃ (t : ℕ → ℕ) (p : ℕ → Φ), StrictMono t ∧
      ∀ k, t k ≤ τ (p k) ∧ 1 - e k < M.bid (t k) (p k) := by
  have hx (k N : ℕ) : ∃ n ≥ N, ∃ i, n ≤ τ i ∧ 1 - e k < M.bid n i := by
    by_contra! hn
    exact h ⟨e k, he k, eventually_atTop.mpr ⟨N, hn⟩⟩
  choose d hd hp using hx
  let t : ℕ → ℕ := Nat.rec (d 0 0) fun k n => d (k + 1) (n + 1)
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun k => hd (k + 1) (t k + 1)
  have h' (k : ℕ) : ∃ i, t k ≤ τ i ∧ 1 - e k < M.bid (t k) i := by
    cases k with
    | zero => exact hp _ _
    | succ k => exact hp _ _
  choose p hp' using h'
  exact ⟨t, p, ht, hp'⟩

/-- All sell-only orders, with arbitrary scale. -/
def sellers (Φ : Type*) : Set (Trader Φ ℝ) := {T | ∀ n i, T n i ≤ 0}

/-- A summable loss budget allows unbounded live profit if *any*
sequence of outstanding bids approaches one from below or exceeds it.
No computability of this particular sparse trader is asserted. -/
theorem short_exploits (h : ¬Gap τ M) :
    ∃ T ∈ sellers Φ, ExploitsBidAsk (live τ) payoff M T := by
  let a := fun k : ℕ => (1 / 2 : ℝ) ^ k
  let q := fun k : ℕ => (k : ℝ) + 1
  have ha (k) : 0 < a k := by unfold a; positivity
  have hq (k) : 0 < q k := by unfold q; positivity
  obtain ⟨t, p, ht, hp⟩ := sparse (fun k => div_pos (ha k) (hq k)) h
  let b := Function.extend t a (fun _ => 0)
  let T : Trader Φ ℝ := Function.extend t (fun k => Finsupp.single (p k) (-q k)) (fun _ => 0)
  have hT (k : ℕ) : T (t k) = Finsupp.single (p k) (-q k) :=
    ht.injective.extend_apply (fun j => Finsupp.single (p j) (-q j)) (fun _ => 0) k
  have hsell : T ∈ sellers Φ := by
    classical
    intro n i
    rcases Classical.em (n ∈ Set.range t) with ⟨k, rfl⟩|hn
    · rw [hT, Finsupp.single_apply]
      split
      · exact neg_nonpos.mpr (hq _).le
      exact le_rfl
    rw [show T n = 0 by exact Function.extend_apply' _ _ _ hn]
    exact le_rfl
  have hb (n) : 0 ≤ b n := by
    rcases Classical.em (n ∈ Set.range t) with ⟨k, rfl⟩|hn
    · rw [show b (t k) = a k by exact ht.injective.extend_apply ..]
      exact (ha k).le
    rw [show b n = 0 by exact Function.extend_apply' _ _ _ hn]
  have hs : Summable b := by
    refine (ht.injective.summable_iff fun n hn => Function.extend_apply' a (fun _ => 0) n hn).mp ?_
    have h' : b ∘ t = a := funext fun k => ht.injective.extend_apply a (fun _ => 0) k
    change Summable (b ∘ t)
    rw [h']
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hp' (k) : q k - a k ≤ q k * M.bid (t k) (p k) := by
    have hl := mul_lt_mul_of_pos_left (hp k).2 (hq k)
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (hq k).ne'] at hl
    exact hl.le
  have hd (n) (w : Φ → Bool) :
      -b n ≤ bidAskDayProfit M payoff T w n := by
    rcases Classical.em (n ∈ Set.range t) with ⟨k, rfl⟩|hn
    · rw [bidAskDayProfit, hT k,
        bidAskPortfolioProfit_single, bidAskTerm, ite_eq_right (neg_neg_of_pos (hq k)).not_ge,
        show b (t k) = a k by exact ht.injective.extend_apply ..]
      have hu : payoff w (p k) ≤ 1 := by unfold payoff; split <;> norm_num
      nlinarith [hp' k, mul_le_mul_of_nonneg_left hu (hq k).le]
    rw [bidAskDayProfit, show T n = 0 by exact Function.extend_apply' _ _ _ hn,
      bidAskPortfolioProfit_zero, show b n = 0 by exact Function.extend_apply' _ _ _ hn, neg_zero]
  have hl (N : ℕ) (w : Φ → Bool) : -(∑' n, b n) ≤ value M T N w := by
    refine (neg_le_neg (hs.sum_le_tsum (Finset.range N) fun n _ => hb n)).trans ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun n _ => hd n w
  refine ⟨T, hsell, ⟨_, fun n w _ => hl (n + 1) w⟩, fun K => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (K + ∑' n, b n)
  let w := fun i => decide (τ i < t k)
  have hw : w ∈ (live τ).atDay (t k) := fun _ hi => decide_eq_true hi
  refine ⟨t k, w, hw, ?_⟩
  have he : bidAskDayProfit M payoff T w (t k) = q k * M.bid (t k) (p k) := by
    rw [bidAskDayProfit, hT k,
      bidAskPortfolioProfit_single, bidAskTerm, ite_eq_right (neg_neg_of_pos (hq k)).not_ge]
    simp [payoff, w, (hp k).1.not_gt]
  change K < value M T (t k + 1) w
  rw [value_succ, he]
  have ha' : a k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h' := hp' k
  unfold q at *
  linarith [hl (t k) w]


/-- The daily discount is attained by a prompt claim. Other
maturities may have arbitrary, possibly time-varying spreads. -/
structure PromptBook (τ : Φ → ℕ) (M : BidAskMarket Φ ℝ) (D : Pay) : Prop where
  nonneg : ∀ n, 0 ≤ D n
  envelope : ∀ᶠ n in atTop, Band τ M n (D n) 0
  prompt : ∀ n, ∃ i, τ i = n ∧ M.ask n i ≤ 1 - D n

namespace PromptBook

variable (h : PromptBook τ M D)

include h

/-- One buy per day witnesses necessity already for the class with
uniformly bounded net short positions. -/
theorem limited_iff :
    IsBidAskLogicalInductor (live τ) payoff (limited τ) M ↔ Summable D := by
  refine ⟨fun hli => ?_, fun hs => of_limited h.nonneg hs h.envelope⟩
  choose p hp ha using h.prompt
  by_contra hs
  exact hli _ (prompt_limited τ p) (prompt_exploits hp h.nonneg ha hs)

/-- **Full portfolio criterion.** A summable ask discount and a
uniform late bid gap are jointly necessary and sufficient. -/
theorem all_iff : IsBidAskLogicalInductor (live τ) payoff Set.univ M ↔
    Summable D ∧ Gap τ M := by
  constructor
  · intro hs
    refine ⟨h.limited_iff.mp (fun T _ => hs T (Set.mem_univ _)), ?_⟩
    by_contra hg
    obtain ⟨T, _, ht⟩ := short_exploits hg
    exact hs T (Set.mem_univ _) ht
  rintro ⟨hs, c, hc, he⟩
  refine unrestricted h.nonneg hs (c := min c 1) ⟨lt_min hc one_pos, min_le_right ..⟩ ?_
  filter_upwards [h.envelope, he] with n hn hd
  exact ⟨hn.settled, fun i hi => ⟨(hd i hi).trans
    (sub_le_sub_left (min_le_left ..) _), (hn.pending i hi).2⟩⟩

end PromptBook

end Rati.SLT.Disclosure.Dated
