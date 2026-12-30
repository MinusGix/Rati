/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Adaptive
import Rati.LogicalInduction.AdaptiveGrid
import Rati.LogicalInduction.GradedClaims

/-!
# One adaptive buyer outside every fixed countable class of static traders

Fix the buyer and the payoffs first. For any countable family of static
expression strategies, construct a market they cannot exploit. Each day
claim zero quotes the reciprocal of an index missing from tomorrow's
orders of the first few strategies. Tomorrow that claim is free and pays
one. The buyer reads the index from the exact rational quote.

The only other pricing error is on claim zero itself. Increasing the index
also makes this error cheap enough that each static trader has a summable
tail of profits. The construction makes no bound on the bit length of the
quotes or claim identifiers.
-/

namespace Rati.LogicalInduction.AdaptiveSeparation

open Adaptive GradedClaims

def worlds : WorldStream Unit := .const Set.univ

def payoff (_ : Unit) (φ : ℕ) : ℚ := if φ = 0 then 0 else 1

theorem payoff_unit (w : Unit) (φ : ℕ) : 0 ≤ payoff w φ ∧ payoff w φ ≤ 1 := by
  unfold payoff
  split <;> norm_num

/-- Do nothing on day zero. Thereafter read one quote from yesterday
and buy one share of the indicated claim. -/
def orders : (n : ℕ) → Transcript ℕ n
  | 0 => .emit ⟨[]⟩ le_rfl
  | n + 1 => .read ⟨n, Nat.lt_succ_self n⟩ 0 fun q =>
      .emit ⟨[(q.den, .const 1)]⟩ (Nat.zero_le _)

def buyer : Policy ℕ := .ofTranscript orders

variable (e : ℕ → ExprStrategy ℕ ℚ)

/-- Every static strategy up to index n can only trade these claims on day n. -/
def support (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).biUnion fun i => ((e i).day n).tradedClaims

/-- Encode tomorrow's free claim while limiting today's price distortion. -/
def code (n : ℕ) : ℕ := (support e (n + 1)).sup id + ticks e n + 1

theorem code_pos (n : ℕ) : 0 < code e n := Nat.succ_pos _

theorem fresh (n : ℕ) : code e n ∉ support e (n + 1) := by
  intro h
  have hle : code e n ≤ (support e (n + 1)).sup id := Finset.le_sup (f := id) h
  unfold code at hle
  omega

def prices (n φ : ℕ) : ℚ :=
  if φ = 0 then 1 / (code e n : ℚ)
  else if n ≠ 0 ∧ φ = code e (n - 1) then 0 else 1

theorem prices_unit (n φ : ℕ) : 0 ≤ prices e n φ ∧ prices e n φ ≤ 1 := by
  have pos : 0 < (code e n : ℚ) := Nat.cast_pos.mpr (code_pos e n)
  unfold prices
  split
  · exact ⟨by positivity, (div_le_one pos).mpr (by exact_mod_cast code_pos e n)⟩
  · split <;> norm_num

theorem signal (n : ℕ) : (prices e n 0).den = code e n := by
  simp [prices, one_div, (code_pos e n).ne']

theorem buyer_profit (n : ℕ) (w : Unit) :
    dayProfit (prices e) payoff (buyer.toTrader (prices e)) w (n + 1) = 1 := by
  change portfolioProfit (prices e) payoff
    ((⟨[((prices e n 0).den, .const 1)]⟩ : DayStrategy ℕ ℚ).toPortfolio (prices e)) w (n + 1) = 1
  rw [signal]
  simp [DayStrategy.toPortfolio, ExpressibleFeature.eval, portfolioProfit_single,
    payoff, prices, (code_pos e n).ne']

theorem buyer_exploits :
    ExploitsStream worlds payoff (prices e) (buyer.toTrader (prices e)) := by
  apply exploitsStream_of_nonneg_and_inf_gain (w := ()) (ε := 1)
    (Set.mem_iInter.mpr fun _ => Set.mem_univ _) zero_lt_one
  · rintro (_ | n) w _
    · change 0 ≤ portfolioProfit (prices e) payoff 0 w 0
      rw [portfolioProfit_zero]
    · rw [buyer_profit]
      exact zero_le_one
  · exact fun n => ⟨n + 1, Nat.le_succ _, (buyer_profit e n ()).ge⟩

private theorem correct {n φ : ℕ} (live : φ ∈ support e n) (nz : φ ≠ 0) (w : Unit) :
    payoff w φ = prices e n φ := by
  unfold payoff prices
  rw [ite_eq_right nz, ite_eq_right nz]
  have h : ¬ (n ≠ 0 ∧ φ = code e (n - 1)) := by
    rintro ⟨hn, rfl⟩
    apply fresh e (n - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [ite_eq_right h]

/-- Only the position on claim zero contributes once the trader is covered. -/
theorem static_day {i n : ℕ} (hi : i ≤ n) (w : Unit) :
    dayProfit (prices e) payoff ((e i).toTrader (prices e)) w n ≤ (1 / 2 : ℚ) ^ (n + 1) := by
  let s := (e i).day n
  let p := s.toPortfolio (prices e)
  have exactProfit :
      dayProfit (prices e) payoff ((e i).toTrader (prices e)) w n =
        -(p 0) * (1 / (code e n : ℚ)) := by
    change (∑ φ ∈ p.support, p φ * (payoff w φ - prices e n φ)) = _
    rw [Finset.sum_eq_single 0]
    · simp [payoff, prices]
    · intro φ h nz
      have live : φ ∈ support e n := Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), s.toPortfolio_support_subset _ h⟩
      rw [correct e live nz w, sub_self, mul_zero]
    · intro h
      have hz : p 0 = 0 := Classical.byContradiction fun hn => h (Finsupp.mem_support_iff.mpr hn)
      simp [hz]
  rw [exactProfit]
  apply le_trans _ (resolution e hi)
  have big : ticks e n ≤ code e n := by unfold code; omega
  refine mul_le_mul ?_ (one_div_le_one_div_of_le (ticks_pos e n) (Nat.cast_le.mpr big))
    (by positivity) s.l1Bound_nonneg
  exact (neg_le_abs _).trans (s.abs_toPortfolio_le_l1Bound (prices_unit e) 0)

/-- A finite prefix plus the geometric tail bounds cumulative profit. -/
theorem static_bound (i N : ℕ) (w : Unit) :
    worldProfit (prices e) payoff ((e i).toTrader (prices e)) w N ≤
      (∑ n ∈ Finset.range i, ((e i).day n).l1Bound) + 1 := by
  let early (n : ℕ) := if n < i then ((e i).day n).l1Bound else 0
  have day (n : ℕ) :
      dayProfit (prices e) payoff ((e i).toTrader (prices e)) w n ≤
        early n + (1 / 2 : ℚ) ^ (n + 1) := by
    unfold early
    split
    · exact ((e i).dayProfit_le_l1Bound _ _ _ _ (prices_unit e) (payoff_unit w)).trans
        (le_add_of_nonneg_right (by positivity))
    · next h => rw [zero_add]; exact static_day e (le_of_not_gt h) w
  unfold worldProfit
  refine (Finset.sum_le_sum (fun n _ => day n)).trans ?_
  unfold early
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Rati.Math.sum_half_pow_succ]
  refine add_le_add ?_ (sub_le_self _ (by positivity))
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun n h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
    (fun n _ _ => ((e i).day n).l1Bound_nonneg)

/-- The buyer, payoffs and world are fixed independently of E.
Only the separating market depends on the chosen static class. -/
theorem separation (E : EfficiencyClass ℕ ℚ) :
    ∃ P : Market ℕ ℚ, (∀ n φ, 0 ≤ P n φ ∧ P n φ ≤ 1) ∧
      IsLogicalInductorStream worlds payoff (E.toTraderClass P) P ∧
      ExploitsStream worlds payoff P (buyer.toTrader P) := by
  obtain ⟨enum, covers⟩ := E.countable_cover
  refine ⟨prices enum, prices_unit enum, ?_, buyer_exploits enum⟩
  rintro _ ⟨s, hs, rfl⟩ ex
  obtain ⟨i, rfl⟩ := covers s hs
  obtain ⟨N, w, _, gt⟩ := ex.2 ((∑ n ∈ Finset.range i, ((enum i).day n).l1Bound) + 1)
  exact gt.not_ge (static_bound enum i N w)

section Size

open AdaptiveGrid

/-- The M possible denominators are 1 through M. -/
def signals (M : ℕ) : Finset ℚ :=
  (Finset.Icc 1 M).image (fun i : ℕ => 1 / (i : ℚ))

def grid (M : ℕ) : Grid ℕ := fun _ _ => signals M

/-- Agreement at day one alone suffices for the lower bound. -/
def Simulates (M : ℕ) (s : ExprStrategy ℕ ℚ) : Prop :=
  ∀ P : Market ℕ ℚ, Fits (grid M) P → s.toTrader P 1 = buyer.toTrader P 1

/-- The static list has to name every possible claim, even though the
adaptive policy only ever reads a single quote and submits one order. -/
theorem orders_lower {M : ℕ} {s : ExprStrategy ℕ ℚ} (hs : Simulates M s) :
    M ≤ (s.day 1).orders.length := by
  have cover : Finset.Icc 1 M ⊆ (s.day 1).tradedClaims := by
    intro i hi
    let P : Market ℕ ℚ := fun _ _ => 1 / (i : ℚ)
    have fit : Fits (grid M) P := fun _ _ => Finset.mem_image.mpr ⟨i, hi, rfl⟩
    have nz := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1
    have holding : i ∈ (s.toTrader P 1).support := by
      rw [hs P fit, Finsupp.mem_support_iff]
      change (DayStrategy.toPortfolio (Φ := ℕ) (R := ℚ)
        ⟨[((P 0 0).den, .const 1)]⟩ P) i ≠ 0
      simp [P, one_div, nz, DayStrategy.toPortfolio, ExpressibleFeature.eval]
    exact (s.day 1).toPortfolio_support_subset P holding
  calc
    M = (Finset.Icc 1 M).card := by simp [Nat.card_Icc]
    _ ≤ (s.day 1).tradedClaims.card := Finset.card_le_card cover
    _ ≤ (s.day 1).orders.length := by
      simpa only [DayStrategy.tradedClaims, List.length_map] using
        List.toFinset_card_le ((s.day 1).orders.map Prod.fst)

/-- The compiler attains this bound. Taking M = 2^b - 1 yields an
exponential separation in the number of bits allowed for the denominator.
This counts orders, without charging for evaluating their coefficients. -/
theorem exact_size (M : ℕ) :
    Simulates M (compile (grid M) orders) ∧
    ((compile (grid M) orders).day 1).orders.length = M ∧
    ∀ s, Simulates M s → M ≤ (s.day 1).orders.length := by
  have sim : Simulates M (compile (grid M) orders) := by
    intro P hp
    exact congrFun (toTrader_eq (grid M) orders hp) 1
  refine ⟨sim, le_antisymm ?_ (orders_lower sim), fun _ h => orders_lower h⟩
  change (compileDay (grid M) (orders 1)).orders.length ≤ M
  rw [orders.eq_def]
  dsimp only
  rw [single_read_count _ _ _ _ (fun _ => rfl)]
  exact Finset.card_image_le.trans (by simp [Nat.card_Icc])

end Size

end Rati.LogicalInduction.AdaptiveSeparation
