/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Disclosure.Portfolios

/-!
# Exact no-exploitation criterion for arbitrary disclosure windows

A discount offered on date n for a claim due on date t consumes
capital throughout [n,t]. The ask condition is existence of a
nonnegative summable charge on dates covering every late discount
over that interval. This accounts for arbitrary overlap and delays.

Necessity follows by concatenating funded finite purchase plans.
Sufficiency uses the charge remaining on *net* holdings to bound
capital. In particular with a positive bid gap the criterion covers
all rebalancing traders and every maturity, without a complexity bound.
-/

noncomputable section
namespace Rati.SLT.Disclosure.Dated

open LogicalInduction LogicalInduction.Imprecise Filter Finset Real

variable {Φ : Type*} (τ : Φ → ℕ) (M : BidAskMarket Φ ℝ)

/-- Once paid, a claim offers no positive gain on either side.
Only eventual settlement at fair prices is needed. -/
def Closed :=
  ∀ᶠ n in atTop, ∀ i, τ i < n → M.bid n i ≤ 1 ∧ 1 ≤ M.ask n i

/-- A date charge may be shared by all claims whose windows
contain that date. -/
def balance (e : Pay) (n : ℕ) (i : Φ) := ∑ k ∈ Ico n (τ i + 1), e k

def Covers (e : Pay) := ∀ᶠ n in atTop,
  ∀ i, n ≤ τ i → 1 - M.ask n i ≤ balance τ e n i

def Coverable := ∃ e : Pay, (∀ n, 0 ≤ e n) ∧ Summable e ∧ Covers τ M e

/-- All traders making purchases only, with no size or speed limit. -/
def buyers (Φ : Type*) : Set (Trader Φ ℝ) := {T | ∀ n i, 0 ≤ T n i}

variable {τ M} {e : Pay} {s t n : ℕ}

/-! ## Finite funded plans and the price of time -/

/-- Gains made on the half-open interval [s,t). -/
def gains (M : BidAskMarket Φ ℝ) (T : Trader Φ ℝ) (w : Φ → Bool) (s t : ℕ) :=
  ∑ n ∈ Ico s t, bidAskDayProfit M payoff T w n

theorem gains_eq (M : BidAskMarket Φ ℝ) (T : Trader Φ ℝ) (w : Φ → Bool) (h : s ≤ t) :
    gains M T w s t = value M T t w - value M T s w :=
  sum_Ico_eq_sub _ h

theorem gains_congr {T U : Trader Φ ℝ} (w : Φ → Bool)
    (h : ∀ i, s ≤ i → i < t → T i = U i) :
    gains M T w s t = gains M U w s t := by
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨ha, hb⟩ := mem_Ico.mp hi
  rw [bidAskDayProfit, bidAskDayProfit, h i ha hb]

/-- Earn at least z on all worlds still possible at the end of the
window. Throughout the plan, a single unit of initial capital suffices. -/
structure Plan (τ : Φ → ℕ) (M : BidAskMarket Φ ℝ) (s t : ℕ)
    (T : Trader Φ ℝ) (z : ℝ) : Prop where
  ordered : s ≤ t
  buys : T ∈ buyers Φ
  funded : ∀ n, s ≤ n → n < t → ∀ w ∈ (live τ).atDay n, -1 ≤ gains M T w s (n + 1)
  final : ∀ w ∈ (live τ).atDay t, z ≤ gains M T w s t

namespace Plan

theorem empty (h : s ≤ t) : Plan τ M s t 0 0 := by
  refine ⟨h, fun _ _ => le_rfl, fun n _ _ w _ => ?_, fun w _ => ?_⟩ <;>
    simp [gains, bidAskDayProfit]

variable {T : Trader Φ ℝ} {z : ℝ} (h : Plan τ M s t T z)

include h

/-- Extend the plan by one order or by waiting, then wait for that
order to settle. -/
theorem extend {u : ℕ} (ht : t < u) {P : Portfolio Φ ℝ} (hp : ∀ i, 0 ≤ P i)
    {x : ℝ} (hz : 0 ≤ z)
    (hf : ∀ w, -1 ≤ bidAskPortfolioProfit M payoff P w t)
    (hx : ∀ w ∈ (live τ).atDay u, x ≤ bidAskPortfolioProfit M payoff P w t) :
    ∃ U, Plan τ M s u U (z + x) := by
  let U := fun n => if n < t then T n else if n = t then P else 0
  have he {n} (hn : t < n) (w : Φ → Bool) :
      gains M U w s n = gains M T w s t + bidAskPortfolioProfit M payoff P w t := by
    have hl : gains M U w s t = gains M T w s t :=
      gains_congr w fun _ _ hi => ite_eq_left hi
    have hs : gains M U w s n = gains M U w s (t + 1) := by
      symm
      refine sum_subset (Ico_subset_Ico_right hn) fun k hk hk' => ?_
      have ht' : t < k := by
        simp only [mem_Ico] at hk hk'
        omega
      simp [bidAskDayProfit, U, ht'.not_gt, ht'.ne']
    rw [hs, ← hl, gains, sum_Ico_succ_top h.ordered, bidAskDayProfit]
    simp only [U, lt_self_iff_false, ite_false, ite_true, gains]
  refine ⟨U, h.ordered.trans ht.le, ?_, ?_, ?_⟩
  · intro n i
    unfold U
    split_ifs
    · exact h.buys n i
    · exact hp i
    exact le_rfl
  · intro n hn hu w hw
    rcases lt_or_ge n t with hl|hl
    · rw [gains_congr (U := T) w (fun i _ hi => ite_eq_left (by omega : i < t))]
      exact h.funded n hn hl w hw
    rw [he (Nat.lt_succ_of_le hl)]
    exact le_add_of_nonneg_of_le (hz.trans (h.final w ((live τ).anti hl hw))) (hf w)
  intro w hw
  rw [he ht]
  exact add_le_add (h.final w ((live τ).anti ht.le hw)) (hx w hw)

theorem wait (hz : 0 ≤ z) : ∃ U, Plan τ M s (t + 1) U z := by
  simpa only [add_zero] using h.extend (Nat.lt_succ_self t) (P := 0) (fun _ => le_rfl)
    (x := 0) hz (fun _ => by simp) (fun _ _ => by simp)

theorem buy (hz : 0 ≤ z) {i : Φ} (hi : t ≤ τ i) (ha : M.ask t i ≤ 1) :
    ∃ U, Plan τ M s (τ i + 1) U (z + (1 - M.ask t i)) := by
  classical
  refine h.extend (Nat.lt_succ_of_le hi) (P := Finsupp.single i 1) (fun j => ?_) hz ?_ ?_
  · rw [Finsupp.single_apply]
    split <;> norm_num
  · intro w
    simp only [bidAskPortfolioProfit_single, bidAskTerm, zero_le_one, ite_true, one_mul]
    have he : 0 ≤ payoff w i := by unfold payoff; split <;> norm_num
    linarith
  intro w hw
  simp [bidAskTerm, payoff, hw i (Nat.lt_succ_self _)]

end Plan


/-- Glue funded orders on consecutive disjoint time intervals. The
same unit of initial capital can be used again after every interval. -/
theorem concatenate (a : ℕ → ℕ) (h0 : a 0 = 0) (ha : StrictMono a)
    (U : ℕ → Trader Φ ℝ) (hp : ∀ k, Plan τ M (a k) (a (k + 1)) (U k) 1) :
    ∃ T ∈ buyers Φ, ExploitsBidAsk (live τ) payoff M T := by
  have loc (n : ℕ) : ∃ k, a k ≤ n ∧ n < a (k + 1) := by
    have he : ∃ k, n < a (k + 1) := ⟨n, Nat.lt_of_succ_le (ha.id_le (n + 1))⟩
    refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
    generalize hk : Nat.find he = k
    cases k with
    | zero => simp [h0]
    | succ k => exact le_of_not_gt (Nat.find_min he (by omega : k < Nat.find he))
  choose j hj hj' using loc
  have hid {n k} (hl : a k ≤ n) (hu : n < a (k + 1)) : j n = k := by
    have h1 := ha.lt_iff_lt.mp ((hj n).trans_lt hu)
    have h2 := ha.lt_iff_lt.mp (hl.trans_lt (hj' n))
    omega
  let T := fun n => U (j n) n
  have hg (k m : ℕ) (h : m ≤ a (k + 1)) (w : Φ → Bool) :
      gains M T w (a k) m = gains M (U k) w (a k) m :=
    gains_congr w fun _ hl hu => by unfold T; rw [hid hl (hu.trans_le h)]
  have hv (k : ℕ) : ∀ w ∈ (live τ).atDay (a k), (k : ℝ) ≤ value M T (a k) w := by
    induction k with
    | zero => intro w _; simp [h0, value]
    | succ k ih =>
      intro w hw
      have he := (hp k).ordered
      have h := (hp k).final w hw
      rw [← hg k _ le_rfl, gains_eq _ _ _ he] at h
      rw [Nat.cast_succ]
      linarith [ih w ((live τ).anti he hw)]
  refine ⟨T, fun n i => (hp (j n)).buys n i, ⟨1, ?_⟩, fun K => ?_⟩
  · intro n w hw
    have h := (hp (j n)).funded n (hj n) (hj' n) w hw
    rw [← hg (j n) _ (hj' n), gains_eq _ _ _ (Nat.le_succ_of_le (hj n))] at h
    change -1 ≤ value M T (n + 1) w
    linarith [hv (j n) w ((live τ).anti (hj n) hw), Nat.cast_nonneg (α := ℝ) (j n)]
  obtain ⟨k, hk⟩ := exists_nat_gt K
  have hs : 0 < a (k + 1) := Nat.zero_lt_of_lt (ha (Nat.lt_succ_self _))
  refine ⟨a (k + 1) - 1, yes, plausible τ _, ?_⟩
  change K < value M T (a (k + 1) - 1 + 1) yes
  rw [Nat.sub_add_cancel hs]
  exact hk.trans_le ((Nat.cast_le.mpr (Nat.le_succ k)).trans (hv (k + 1) _ (plausible τ _)))

theorem bounded_plans (hli : IsBidAskLogicalInductor (live τ) payoff (buyers Φ) M) :
    ∃ s : ℕ, ∃ C : ℝ, ∀ t T z, Plan τ M s t T z → z ≤ C := by
  by_contra! h
  have hx (s : ℕ) : ∃ t T, s < t ∧ Plan τ M s t T 1 := by
    obtain ⟨t, T, z, hp, hz⟩ := h s 1
    refine ⟨t, T, hp.ordered.lt_of_ne ?_, hp.ordered, hp.buys, hp.funded,
      fun w hw => hz.le.trans (hp.final w hw)⟩
    rintro rfl
    have he := hp.final yes (plausible τ _)
    simp [gains] at he
    linarith
  choose f U hf hu using hx
  let a : ℕ → ℕ := Nat.rec 0 fun _ t => f t
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun k => hf (a k)
  obtain ⟨T, hT, ht⟩ := concatenate a rfl ha (fun k => U (a k)) (fun k => hu (a k))
  exact hli T hT ht

/-- Values of funded purchase plans started at s. Before the
start date define the value to be zero. -/
def returns (τ : Φ → ℕ) (M : BidAskMarket Φ ℝ) (s t : ℕ) :=
  {z : ℝ | 0 ≤ z ∧ ∃ T, Plan τ M s t T z} ∪ {0}

theorem returns_nonempty (τ : Φ → ℕ) (M : BidAskMarket Φ ℝ) (s t : ℕ) :
    (returns τ M s t).Nonempty := ⟨0, .inr rfl⟩

theorem returns_mono (τ : Φ → ℕ) (M : BidAskMarket Φ ℝ) (s : ℕ) :
    Monotone (returns τ M s) := by
  refine monotone_nat_of_le_succ fun t z hz => ?_
  rcases hz with ⟨hz, T, hT⟩|he
  · exact .inl ⟨hz, hT.wait hz⟩
  exact .inr he

/-- The optimal guaranteed gain of finite unit-capital plans is
a potential. Its increments cover every discount over its lifetime. -/
theorem coverable_of_buyers (hli : IsBidAskLogicalInductor (live τ) payoff (buyers Φ) M) :
    Coverable τ M := by
  obtain ⟨s, C, hc⟩ := bounded_plans hli
  let F := returns τ M s
  have hb (n) : ∀ x ∈ F n, x ≤ max C 0 := by
    rintro x (⟨_, T, hT⟩|rfl)
    · exact (hc n T _ hT).trans (le_max_left ..)
    exact le_max_right ..
  have hn (n) : (F n).Nonempty := returns_nonempty ..
  have hF (n) : BddAbove (F n) := ⟨_, hb n⟩
  let V := fun n => sSup (F n)
  have hm : Monotone V := fun _ n h =>
    csSup_le (hn _) fun _ hx => le_csSup (hF n) (returns_mono τ M s h hx)
  let e := fun n => V (n + 1) - V n
  have he (n) : 0 ≤ e n := sub_nonneg.mpr (hm (Nat.le_succ _))
  refine ⟨e, he, summable_of_sum_range_le he (c := max C 0 - V 0) ?_, ?_⟩
  · intro n
    rw [show ∑ i ∈ range n, e i = _ from sum_range_sub V n]
    exact sub_le_sub (csSup_le (hn n) (hb n)) le_rfl
  filter_upwards [eventually_ge_atTop s] with n hn' i hi
  rcases le_total 1 (M.ask n i) with ha|ha
  · exact (sub_nonpos.mpr ha).trans (sum_nonneg fun k _ => he k)
  rw [balance, sum_Ico_eq_sub _ (Nat.le_succ_of_le hi)]
  unfold e
  rw [sum_range_sub, sum_range_sub, sub_sub_sub_cancel_right, le_sub_comm]
  refine csSup_le (hn _) fun x hx => ?_
  have hex : 0 ≤ x ∧ ∃ T, Plan τ M s n T x := by
    rcases hx with h|rfl
    · exact h
    exact ⟨le_rfl, _, Plan.empty hn'⟩
  obtain ⟨hx', T, ht⟩ := hex
  rw [le_sub_iff_add_le]
  exact le_csSup (hF _) (.inl ⟨add_nonneg hx' (sub_nonneg.mpr ha), ht.buy hx' hi ha⟩)


/-! ## The remaining balance on a rebalanced portfolio -/

variable (τ M) (T : Trader Φ ℝ) (e : Pay)

def held (n : ℕ) : Portfolio Φ ℝ := ∑ k ∈ range n, T k

def charge (n : ℕ) (P : Portfolio Φ ℝ) := P.sum fun i q => q * balance τ e n i

theorem charge_add (n : ℕ) (P Q : Portfolio Φ ℝ) :
    charge τ e n (P + Q) = charge τ e n P + charge τ e n Q :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)

theorem value_diff (n : ℕ) (w : Φ → Bool) :
    value M T n yes - value M T n w = (held T n).sum fun i q => q * (1 - payoff w i) := by
  have hs := value_eq M T n w
  rw [hs, ← sub_sub, sub_self, zero_sub, adjustment, held]
  let L := Finsupp.linearCombination ℝ (fun i => 1 - payoff w i)
  have he (P : Portfolio Φ ℝ) : P.sum (fun i q => q * (1 - payoff w i)) = L P :=
    (Finsupp.linearCombination_apply ℝ P).symm
  rw [he, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← he, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem balance_step (i : Φ) (n : ℕ) :
    balance τ e n i = balance τ e (n + 1) i +
      e n * (1 - payoff (fun j => decide (τ j < n)) i) := by
  rcases lt_or_ge (τ i) n with h|h
  · simp [balance, Ico_eq_empty_of_le (show τ i + 1 ≤ n + 1 by omega), payoff, h]
  rw [balance, balance, sum_Ico_eq_sub _ (by omega), sum_Ico_eq_sub _ (by omega),
    sum_range_succ e n]
  simp only [payoff, h.not_gt, decide_false, Bool.false_eq_true, ite_false]
  ring

/-- The entire day's change in remaining liability depends only on
a single admissible assignment, marking all open shares at zero. -/
theorem charge_step (n : ℕ) :
    charge τ e (n + 1) (held T (n + 1)) +
      e n * (value M T (n + 1) yes -
        value M T (n + 1) (fun i => decide (τ i < n))) =
    charge τ e n (held T n) + charge τ e n (T n) := by
  rw [← charge_add, ← show held T (n + 1) = held T n + T n from sum_range_succ T n,
    value_diff]
  simp only [charge, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [balance_step τ e i n]
  ring

theorem balance_closed {i : Φ} {n : ℕ} (h : τ i < n) : balance τ e n i = 0 := by
  simp [balance, Ico_eq_empty_of_le (show τ i + 1 ≤ n by omega)]

variable {τ M T e} {c B : ℝ}

theorem small_balance (τ : Φ → ℕ) (hs : Summable e) (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ i, balance τ e n i ≤ c := by
  obtain ⟨U, hu⟩ := summable_iff_vanishing_norm.mp hs c hc
  filter_upwards [eventually_gt_atTop (U.sup id)] with n hn i
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  exact (hu _ (Finset.disjoint_left.mpr fun k hk hk' =>
    (hn.trans_le (mem_Ico.mp hk).1).not_ge (Finset.le_sup (f := id) hk'))).le

/-- In a funded book the positive part of net open holdings is
bounded by capital. Test the assignment that fails just the net
long claims. -/
theorem charge_control (he : ∀ n, 0 ≤ e n) (hs : Summable e)
    (hf : ∀ n, ∀ w ∈ (live τ).atDay n, -B ≤ value M T (n + 1) w) :
    ∀ᶠ n in atTop, charge τ e (n + 1) (held T (n + 1)) ≤
      (value M T (n + 1) yes + B) / 2 := by
  have ht : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  filter_upwards [ht.eventually (small_balance τ hs (by norm_num : (0 : ℝ) < 1/2))]
    with n hn
  let w := fun i => decide (τ i < n ∨ held T (n + 1) i < 0)
  have hw : w ∈ (live τ).atDay n := fun _ h => decide_eq_true (.inl h)
  calc
    _ ≤ (value M T (n + 1) yes - value M T (n + 1) w) / 2 := by
      rw [value_diff, charge, Finsupp.sum, Finsupp.sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : τ i < n
      · simp [balance_closed τ e (i := i) (Nat.lt_succ_of_lt hi), payoff, w, hi]
      rcases lt_or_ge (held T (n + 1) i) 0 with hq|hq
      · simp only [payoff, w, hq, or_true, decide_true, ite_true, sub_self,
          mul_zero, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg hq.le (sum_nonneg fun k _ => he k)
      simp only [payoff, w, hi, hq.not_gt, or_self, decide_false, Bool.false_eq_true,
        ite_false, sub_zero, mul_one]
      exact (mul_le_mul_of_nonneg_left (hn i) hq).trans_eq (by ring)
    _ ≤ _ := by linarith [hf n w hw]


/-- Positive orders need an ask cover. Negative orders need a
bid reserve. A trader may use both sides on arbitrarily many claims. -/
structure Protected (τ : Φ → ℕ) (M : BidAskMarket Φ ℝ) (T : Trader Φ ℝ)
    (e : Pay) (c : ℝ) : Prop where
  charge_nonneg : ∀ n, 0 ≤ e n
  total : Summable e
  rate : c ∈ Set.Ioc (0 : ℝ) 1
  closed : Closed τ M
  buy : ∀ᶠ n in atTop, ∀ i, n ≤ τ i → 0 < T n i → 1 - M.ask n i ≤ balance τ e n i
  sell : ∀ᶠ n in atTop, ∀ i, n ≤ τ i → T n i < 0 → M.bid n i ≤ 1 - 2 * c

namespace Protected

variable (h : Protected τ M T e c)

include h

theorem day :
    ∀ᶠ n in atTop, bidAskDayProfit M payoff T yes n + c * shorts τ T n ≤ charge τ e n (T n) := by
  filter_upwards [h.buy, h.sell, h.closed, small_balance τ h.total h.rate.1] with n hl hu hc he
  simp only [bidAskDayProfit, bidAskPortfolioProfit, shorts, charge, Finsupp.sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [bidAskTerm, payoff, yes, ite_true]
  rcases lt_or_ge (τ i) n with hi|hi
  · obtain ⟨hb, ha⟩ := hc i hi
    rw [balance_closed τ e hi]
    simp only [sold, hi.not_ge, false_and, ite_false, mul_zero, add_zero]
    split_ifs with hq
    · exact mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr ha)
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hq) (sub_nonneg.mpr hb)
  rcases lt_trichotomy 0 (T n i) with hq|hq|hq
  · simp only [sold, hq.le, ite_true, hq.not_gt, and_false, ite_false, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (hl i hi hq) hq.le
  · simp [← hq, sold]
  simp only [sold, hq.not_ge, ite_false, hi, hq, and_self, ite_true]
  have ht : balance τ e n i ≤ 1 - M.bid n i - c := by linarith [hu i hi hq, he i]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonpos_left ht hq.le)

/-- Capital after booking the first n trades, including the reserve
for short volume and subtracting the unspent charge on net holdings. -/
def capital (τ : Φ → ℕ) (M : BidAskMarket Φ ℝ) (T : Trader Φ ℝ) (e : Pay) (c B : ℝ)
    (n : ℕ) :=
  value M T n yes + B + c * totalShorts τ T n - charge τ e n (held T n)

variable (hf : ∀ n, ∀ w ∈ (live τ).atDay n, -B ≤ value M T (n + 1) w)

include hf

theorem floor : ∀ᶠ n in atTop, (value M T (n + 1) yes + B) / 2 +
    c * totalShorts τ T (n + 1) ≤ capital τ M T e c B (n + 1) := by
  filter_upwards [charge_control h.charge_nonneg h.total hf] with n hn
  unfold capital
  linarith

theorem bounded : ∃ K : ℝ, ∀ n, capital τ M T e c B n ≤ K := by
  apply growth_bound (d := fun n => 2 * e n) (fun n => mul_nonneg (by norm_num)
    (h.charge_nonneg n)) (h.total.mul_left 2)
  filter_upwards [h.floor hf, h.day] with n hlo hd
  have hs : 0 ≤ totalShorts τ T (n + 1) := sum_nonneg fun _ _ => shorts_nonneg ..
  have hk := mul_nonneg h.rate.1.le hs
  have hp := hf n yes (plausible τ n)
  have hw : (fun i => decide (τ i < n)) ∈ (live τ).atDay n :=
    fun _ hi => decide_eq_true hi
  have hu : value M T (n + 1) yes - value M T (n + 1) (fun i => decide (τ i < n)) ≤
      2 * capital τ M T e c B (n + 1) := by linarith [hf n _ hw]
  constructor
  · linarith
  have hl := mul_le_mul_of_nonneg_left hu (h.charge_nonneg n)
  have he := charge_step τ M T e n
  have ht : totalShorts τ T (n + 1) = totalShorts τ T n + shorts τ T n := sum_range_succ ..
  unfold capital at *
  rw [ht] at hl ⊢
  linarith only [hd, hl, he, value_succ M T n yes]

omit hf in
theorem safe : ¬ ExploitsBidAsk (live τ) payoff M T := by
  rintro ⟨⟨B, hb⟩, hu⟩
  obtain ⟨K, hk⟩ := h.bounded hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.floor hb)
  let f := fun n => value M T (n + 1) yes + totalShorts τ T (n + 1)
  obtain ⟨i, _, hi⟩ := (range (N + 1)).exists_max_image f (by simp)
  obtain ⟨n, w, hw, hn⟩ := hu (max (f i) (2 * K / c - B))
  have hl : max (f i) (2 * K / c - B) < f n := hn.trans_le (mark_le τ M T n hw)
  rcases lt_or_ge n N with he|he
  · exact (lt_of_le_of_lt (le_max_left ..) hl).not_ge (hi n (mem_range.mpr (by omega)))
  have hh := lt_of_le_of_lt (le_max_right ..) hl
  rw [sub_lt_iff_lt_add, div_lt_iff₀ h.rate.1] at hh
  have hp : 0 ≤ value M T (n + 1) yes + B := by
    linarith [show -B ≤ value M T (n + 1) yes from hb n yes (plausible τ n)]
  have hz : 0 ≤ totalShorts τ T (n + 1) := sum_nonneg fun _ _ => shorts_nonneg ..
  unfold f at hh
  linarith [mul_le_of_le_one_right hp h.rate.2, mul_nonneg h.rate.1.le hz,
    (hN n he).trans (hk _)]

end Protected


/-! ## Full characterization -/

/-- A price discrepancy on a settled claim allows a risk-free
order of any size. The trader uses no positions on the other days. -/
theorem closed_of_all (hli : IsBidAskLogicalInductor (live τ) payoff Set.univ M) :
    Closed τ M := by
  classical
  let ok := fun n => ∀ i, τ i < n → M.bid n i ≤ 1 ∧ 1 ≤ M.ask n i
  have hex (n : ℕ) : ∃ P : Portfolio Φ ℝ, ∀ w ∈ (live τ).atDay n,
      (if ok n then 0 else (n : ℝ)) ≤ bidAskPortfolioProfit M payoff P w n := by
    by_cases hn : ok n
    · exact ⟨0, fun w _ => by simp [hn]⟩
    have hh := hn
    unfold ok at hh
    push Not at hh
    obtain ⟨i, hi, hs⟩ := hh
    rw [ite_eq_right hn]
    by_cases hb : M.bid n i ≤ 1
    · have ha := sub_pos.mpr (hs hb)
      refine ⟨Finsupp.single i (n / (1 - M.ask n i)), fun w hw => ?_⟩
      rw [bidAskPortfolioProfit_single, bidAskTerm, ite_eq_left (by positivity),
        payoff, hw i hi, ite_eq_left rfl, div_mul_cancel₀ _ ha.ne']
    have ha := sub_pos.mpr (lt_of_not_ge hb)
    refine ⟨Finsupp.single i (-((n : ℝ) + 1) / (M.bid n i - 1)), fun w hw => ?_⟩
    rw [bidAskPortfolioProfit_single, bidAskTerm, ite_eq_right
      (div_neg_of_neg_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) ha).not_ge,
      payoff, hw i hi, ite_eq_left rfl, ← neg_sub (M.bid n i), mul_neg, div_mul_cancel₀ _ ha.ne']
    linarith
  choose T ht using hex
  have hp (n : ℕ) (w) (hw : w ∈ (live τ).atDay n) :
      0 ≤ value M T n w ∧
      (if ok n then 0 else (n : ℝ)) ≤ bidAskWorldProfit M payoff T w n := by
    have hh : 0 ≤ value M T n w := by
      refine sum_nonneg fun k hk => le_trans ?_ (ht k w ((live τ).anti
        (mem_range.mp hk).le hw))
      split <;> positivity
    refine ⟨hh, ?_⟩
    change _ ≤ value M T (n + 1) w
    rw [value_succ]
    exact le_add_of_nonneg_of_le hh (ht n w hw)
  by_contra hn
  refine hli T (Set.mem_univ _) ⟨⟨0, fun n w hw => ?_⟩, fun K => ?_⟩
  · refine le_trans ?_ (hp n w hw).2
    rw [neg_zero]
    split <;> positivity
  obtain ⟨k, hk⟩ := exists_nat_gt K
  obtain ⟨n, hnk, hn'⟩ := frequently_atTop.mp (show ∃ᶠ n in atTop, ¬ok n from
    not_eventually.mp hn) k
  refine ⟨n, yes, plausible τ n, lt_of_lt_of_le ?_ (hp n yes (plausible τ n)).2⟩
  rw [ite_eq_right hn']
  exact hk.trans_le (Nat.cast_le.mpr hnk)

theorem Gap.rate (h : Gap τ M) :
    ∃ c ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ n in atTop, ∀ i, n ≤ τ i → M.bid n i ≤ 1 - 2 * c := by
  obtain ⟨d, hd, hh⟩ := h
  refine ⟨min (d / 2) 1, ⟨lt_min (by positivity) one_pos, min_le_right ..⟩, ?_⟩
  filter_upwards [hh] with n hn i hi
  linarith [hn i hi, min_le_left (d / 2) (1 : ℝ)]

theorem buyers_iff (hc : Closed τ M) :
    IsBidAskLogicalInductor (live τ) payoff (buyers Φ) M ↔ Coverable τ M := by
  refine ⟨coverable_of_buyers, ?_⟩
  rintro ⟨e, he, hs, hb⟩ T hT
  apply Protected.safe (e := e) (c := 1)
  refine ⟨he, hs, ⟨one_pos, le_rfl⟩, hc, ?_, ?_⟩
  · filter_upwards [hb] with n hn i hi _
    exact hn i hi
  exact Eventually.of_forall fun n i _ h => (h.not_ge (hT n i)).elim

theorem sellers_iff (hc : Closed τ M) :
    IsBidAskLogicalInductor (live τ) payoff (sellers Φ) M ↔ Gap τ M := by
  constructor
  · intro h
    by_contra hg
    obtain ⟨T, ht, he⟩ := short_exploits hg
    exact h T ht he
  intro hg T hT
  obtain ⟨c, hp, he⟩ := hg.rate
  apply Protected.safe (e := fun _ => 0) (c := c)
  refine ⟨fun _ => le_rfl, summable_zero, hp, hc, ?_, ?_⟩
  · exact Eventually.of_forall fun n i _ h => (h.not_ge (hT n i)).elim
  filter_upwards [he] with n hn i hi _
  exact hn i hi

/-- **No assumptions on the term structure.** Arbitrary daily
portfolios are safe exactly under three conditions. Resolve old
claims without arbitrage, cover outstanding ask discounts by one
summable charge on dates, and keep a uniform late bid gap. -/
theorem all_iff :
    IsBidAskLogicalInductor (live τ) payoff Set.univ M ↔
      Closed τ M ∧ Coverable τ M ∧ Gap τ M := by
  constructor
  · intro h
    have hc := closed_of_all h
    exact ⟨hc, coverable_of_buyers fun T _ => h T (Set.mem_univ _),
      (sellers_iff hc).mp fun T _ => h T (Set.mem_univ _)⟩
  rintro ⟨hc, ⟨e, he, hs, hb⟩, hg⟩ T _
  obtain ⟨c, hp, hu⟩ := hg.rate
  apply Protected.safe (e := e) (c := c)
  exact ⟨he, hs, hp, hc, hb.mono fun _ hn i hi _ => hn i hi,
    hu.mono fun _ hn i hi _ => hn i hi⟩

/-- Despite free rebalancing, there is no exploit requiring a
combination of buying and selling once closed claims are priced fairly. -/
theorem sides_iff (hc : Closed τ M) :
    IsBidAskLogicalInductor (live τ) payoff Set.univ M ↔
      IsBidAskLogicalInductor (live τ) payoff (buyers Φ) M ∧
      IsBidAskLogicalInductor (live τ) payoff (sellers Φ) M := by
  rw [all_iff, buyers_iff hc, sellers_iff hc, and_iff_right hc]

end Rati.SLT.Disclosure.Dated
