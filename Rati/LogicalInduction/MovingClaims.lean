/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.GradedClaims

/-!
# Fresh queries as a test of trader coverage

A diagonal counterexample for the concrete core witness class, followed by
a continuous trader for a sequence of certified linear inequalities.
-/

namespace Rati.LogicalInduction.MovingClaims

open Complete

section Counterexample

def worlds : WorldStream Unit := WorldStream.const Set.univ
def truth (_ : Unit) (_ : ℕ) : ℚ := 1
def price : Market ℕ ℚ := fun n i => if i = n then 0 else 1

/-- Core strategies have fixed finite traded vocabulary, even those with memory. -/
theorem finite_vocabulary {Φ : Type*} [DecidableEq Φ] (c : CoreWitnessIdx Φ) :
    ∃ A : Finset Φ, ∀ n, (c.toStrategy.day n).tradedClaims ⊆ A := by
  cases c with
  | linearShort terms b ε t =>
    refine ⟨(terms.map Prod.fst).toFinset, fun n => ?_⟩
    by_cases h : t ≤ n <;>
      simp [CoreWitnessIdx.toStrategy, linearRampShortStrategy, h, DayStrategy.tradedClaims,
        Function.comp_def]
  | linearLong terms b ε t =>
    refine ⟨(terms.map Prod.fst).toFinset, fun n => ?_⟩
    by_cases h : t ≤ n <;>
      simp [CoreWitnessIdx.toStrategy, linearRampLongStrategy, linearRampShortStrategy,
        h, DayStrategy.tradedClaims, Function.comp_def]
  | ctsOsc φ a b =>
    exact ⟨{φ}, fun n => by simp [CoreWitnessIdx.toStrategy, ctsOscStrategy,
      DayStrategy.tradedClaims]⟩
  | nonDogBuy φ =>
    exact ⟨{φ}, fun n => by simp [CoreWitnessIdx.toStrategy, ctsNonDogBuyer,
      DayStrategy.tradedClaims]⟩
  | nonDogSell φ =>
    exact ⟨{φ}, fun n => by simp [CoreWitnessIdx.toStrategy, ctsNonDogSeller,
      DayStrategy.tradedClaims]⟩

/-- Only the finitely many days in A can yield profit. -/
theorem fixed_safe (T : Trader ℕ ℚ) (A : Finset ℕ) (h : ∀ n, (T n).support ⊆ A) :
    ¬ ExploitsStream worlds truth price T := by
  rintro ⟨_, hi⟩
  let f (n : ℕ) := dayProfit price truth T () n
  obtain ⟨N, ⟨⟩, _, big⟩ := hi (∑ n ∈ A, |f n|)
  apply big.not_ge
  change ∑ n ∈ Finset.range (N + 1), f n ≤ _
  have hz (n : ℕ) (hn : n ∉ A) : f n = 0 := by
    unfold f dayProfit portfolioProfit Finsupp.sum
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne : i ≠ n := by
      intro he
      exact hn (he ▸ h n hi)
    simp [truth, price, hne]
  calc
    _ = ∑ n ∈ (Finset.range (N + 1)).filter (· ∈ A), f n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn : n ∈ A
      · simp [hn]
      · simp [hn, hz n hn]
    _ ≤ ∑ n ∈ (Finset.range (N + 1)).filter (· ∈ A), |f n| :=
      Finset.sum_le_sum fun _ _ => le_abs_self _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hn => (Finset.mem_filter.mp hn).2) (fun _ _ _ => abs_nonneg _)

theorem core_safe :
    IsLogicalInductorStream worlds truth (completeEfficiencyClass.toTraderClass price) price := by
  rintro T ⟨S, ⟨c, rfl⟩, rfl⟩
  obtain ⟨A, hA⟩ := finite_vocabulary c
  exact fixed_safe _ A fun n =>
    Finset.Subset.trans ((c.toStrategy.day n).toPortfolio_support_subset price) (hA n)

def buyer : ExprStrategy ℕ ℚ where
  day n := ⟨[(n, .const 1)]⟩
  causal n := Nat.zero_le n

theorem daily_gain (n : ℕ) (w : Unit) :
    dayProfit price truth (buyer.toTrader price) w n = 1 := by
  simp [dayProfit, buyer, ExprStrategy.toTrader, DayStrategy.toPortfolio, ExpressibleFeature.eval,
    truth, price]

/-- All ten core properties hold even though the market is maximally wrong
on the query i = n every day. One expressible strategy earns a unit each day. -/
theorem fresh_query_separation :
    SatisfiesCompleteLIA worlds truth price ∧
    (∀ n, price n n = 0 ∧ truth () n = 1) ∧
    ExploitsStream worlds truth price (buyer.toTrader price) := by
  have h : () ∈ worlds.limit := by simp [worlds]
  refine ⟨satisfiesCompleteLIA_of_isLI ⟨(), h⟩ (by simp [truth]) ?_ core_safe,
    by simp [price, truth], ?_⟩
  · intro d φ
    unfold price
    split <;> norm_num
  · exact exploitsStream_of_nonneg_and_inf_gain h (ε := 1) zero_lt_one
      (fun n w _ => (daily_gain n w).symm ▸ zero_le_one)
      (fun N => ⟨N, le_rfl, (daily_gain N ()).ge⟩)

end Counterexample

section CertifiedInequalities

variable {Φ World : Type*}

/-- The terms, bound and leverage can all vary by day. -/
structure Test (Φ : Type*) where
  terms : List (Φ × ℚ)
  upper : ℚ
  weight : ℚ
  nonneg : 0 ≤ weight

namespace Test

def quote (t : Test Φ) (v : Φ → ℚ) : ℚ := (t.terms.map fun p => p.2 * v p.1).sum

def excess (t : Test Φ) (v : Φ → ℚ) : ℚ := max 0 (t.quote v - t.upper)

def loss (t : Test Φ) (v : Φ → ℚ) : ℚ := t.weight * (t.excess v) ^ 2

def holding (l : List (Φ × ℚ)) : DayStrategy Φ ℚ :=
  ⟨l.map fun p => (p.1, .const p.2)⟩

theorem holding_rank (l : List (Φ × ℚ)) : (holding l).rank = 0 := by
  induction l <;> simp_all [holding, DayStrategy.rank, ExpressibleFeature.rank]

theorem holding_profit (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World)
    (n : ℕ) (l : List (Φ × ℚ)) :
    portfolioProfit P eval ((holding l).toPortfolio P) w n =
      (l.map fun p => p.2 * eval w p.1).sum - (l.map fun p => p.2 * P n p.1).sum := by
  induction l with
  | nil => simp [holding, DayStrategy.toPortfolio]
  | cons a l ih =>
    simp only [holding, List.map_cons, DayStrategy.toPortfolio, List.foldr_cons, List.sum_cons,
      portfolioProfit_add, portfolioProfit_single, ExpressibleFeature.eval] at ih ⊢
    rw [ih]
    ring

def quoteFeat (t : Test Φ) (n : ℕ) : ExpressibleFeature Φ ℚ :=
  .sumList (t.terms.map fun p => .mul (.const p.2) (.price n p.1))

theorem eval_quoteFeat (t : Test Φ) (P : Market Φ ℚ) (n : ℕ) :
    (t.quoteFeat n).eval P = t.quote (P n) := by
  simp [quoteFeat, ExpressibleFeature.eval_sumList, quote, Function.comp_def,
    ExpressibleFeature.eval]

theorem rank_quoteFeat (t : Test Φ) (n : ℕ) : (t.quoteFeat n).rank ≤ n := by
  apply ExpressibleFeature.rank_sumList_le
  intro f hf
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  simp [ExpressibleFeature.rank]

/-- The negative gradient of half the weighted squared violation. -/
def stake (t : Test Φ) (n : ℕ) : ExpressibleFeature Φ ℚ :=
  .mul (.const (-t.weight)) (.max (.const 0) (.sub (t.quoteFeat n) (.const t.upper)))

def strategy (tests : ℕ → Test Φ) : ExprStrategy Φ ℚ where
  day n := (holding (tests n).terms).scale ((tests n).stake n)
  causal n := by
    apply DayStrategy.rank_scale_le
    · simp [stake, ExpressibleFeature.rank, rank_quoteFeat]
    · rw [holding_rank]; exact Nat.zero_le _

theorem profit (tests : ℕ → Test Φ) (P : Market Φ ℚ) (eval : World → Φ → ℚ)
    (n : ℕ) (w : World) :
    dayProfit P eval ((strategy tests).toTrader P) w n =
      (tests n).weight * (tests n).excess (P n) *
        ((tests n).quote (P n) - (tests n).quote (eval w)) := by
  unfold dayProfit ExprStrategy.toTrader strategy
  dsimp only
  rw [DayStrategy.toPortfolio_scale, portfolioProfit_smul, holding_profit]
  simp only [stake, ExpressibleFeature.eval, ExpressibleFeature.eval_sub, eval_quoteFeat,
    excess, quote]
  ring

theorem loss_le_profit_add (tests : ℕ → Test Φ) (P : Market Φ ℚ) (eval : World → Φ → ℚ)
    (n : ℕ) (w : World) {r : ℚ} (valid : (tests n).quote (eval w) ≤ (tests n).upper + r) :
    (tests n).loss (P n) ≤ dayProfit P eval ((strategy tests).toTrader P) w n +
      (tests n).weight * (tests n).excess (P n) * r := by
  rw [profit, loss, sq, ← mul_assoc, ← mul_add]
  by_cases h : (tests n).quote (P n) ≤ (tests n).upper
  · simp [excess, max_eq_left (sub_nonpos.mpr h)]
  · have he : 0 ≤ (tests n).quote (P n) - (tests n).upper := sub_nonneg.mpr (le_of_not_ge h)
    rw [excess, max_eq_right he]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (tests n).nonneg he)

/-- The shortfall against the loss bound can persist only on unresolved trades.
Exposure is computed from the price seen when the trade was made. -/
def exposure (tests : ℕ → Test Φ) (P : Market Φ ℚ) (reveal : ℕ → ℕ)
    (risk : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range (N + 1), (tests n).weight * (tests n).excess (P n) *
    (if reveal n ≤ N then 0 else risk n)

/-- Overlapping unsettled trades are allowed. A uniform bound on their combined
exposure suffices. Every day must have some plausible world, possibly a different one. -/
theorem delayed_bounded_loss {W : WorldStream World} (live : ∀ n, (W.atDay n).Nonempty)
    {eval : World → Φ → ℚ} {E : EfficiencyClass Φ ℚ} {P : Market Φ ℚ}
    (li : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (tests : ℕ → Test Φ) (reveal : ℕ → ℕ) (risk : ℕ → ℚ)
    (early : ∀ n, ∀ w ∈ W.atDay n, (tests n).quote (eval w) ≤ (tests n).upper + risk n)
    (valid : ∀ n, ∀ w ∈ W.atDay (reveal n), (tests n).quote (eval w) ≤ (tests n).upper)
    {B : ℚ} (budget : ∀ N, exposure tests P reveal risk N ≤ B)
    (admitted : strategy tests ∈ E.strategies) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N + 1), (tests n).loss (P n) ≤ C := by
  let T := (strategy tests).toTrader P
  have bound (N : ℕ) (w : World) (hw : w ∈ W.atDay N) :
      (∑ n ∈ Finset.range (N + 1), (tests n).loss (P n)) ≤ worldProfit P eval T w N + B := by
    refine le_trans ?_ (add_le_add_right (budget N) (worldProfit P eval T w N))
    unfold worldProfit exposure
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => loss_le_profit_add tests P eval n w ?_
    split
    · rename_i h
      rw [add_zero]
      exact valid n w (W.anti h hw)
    · exact early n w (W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hw)
  by_contra! big
  apply li T ⟨strategy tests, admitted, rfl⟩
  constructor
  · refine ⟨B, fun N w hw => ?_⟩
    have h : 0 ≤ worldProfit P eval T w N + B :=
      (Finset.sum_nonneg (fun n _ => mul_nonneg (tests n).nonneg (sq_nonneg _))).trans
        (bound N w hw)
    linarith
  · intro M
    obtain ⟨N, hN⟩ := big (M + B)
    obtain ⟨w, hw⟩ := live N
    exact ⟨N, w, hw, by linarith [bound N w hw]⟩

/-- One admitted continuous strategy per schedule bounds the *total* squared
violation on all prefixes. No effective value for C is asserted. -/
theorem bounded_loss {W : WorldStream World} (live : ∀ n, (W.atDay n).Nonempty)
    {eval : World → Φ → ℚ} {E : EfficiencyClass Φ ℚ} {P : Market Φ ℚ}
    (li : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (tests : ℕ → Test Φ)
    (valid : ∀ n, ∀ w ∈ W.atDay n, (tests n).quote (eval w) ≤ (tests n).upper)
    (admitted : strategy tests ∈ E.strategies) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N + 1), (tests n).loss (P n) ≤ C :=
  delayed_bounded_loss live li tests id (fun _ => 0)
    (by simpa using valid) valid (B := 0) (by simp [exposure]) admitted

end Test

end CertifiedInequalities

end Rati.LogicalInduction.MovingClaims

/-!
# One market for all the tests

A pool is fixed independently of the resulting market. Validity may be checked
afterward. In the delayed theorem the exposure bound is evaluated on that same market.
-/

namespace Rati.LogicalInduction.MovingClaims

open Complete GradedClaims

variable {Φ World : Type*}

/-- Extend an arbitrary existing strategy class by a countable family of tests. -/
def withTests (E : EfficiencyClass Φ ℚ) (pool : ℕ → ℕ → Test Φ) : EfficiencyClass Φ ℚ where
  strategies := E.strategies ∪ Set.range (fun k => Test.strategy (pool k))
  countable_cover := by
    obtain ⟨enum, covers⟩ := E.countable_cover
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ ⊕ ℕ)
    refine ⟨fun n => Sum.elim enum (fun k => Test.strategy (pool k)) (f n), ?_⟩
    rintro S (h | ⟨k, rfl⟩)
    · obtain ⟨k, rfl⟩ := covers S h
      obtain ⟨n, hn⟩ := hf (.inl k)
      exact ⟨n, by simp [hn]⟩
    · obtain ⟨n, hn⟩ := hf (.inr k)
      exact ⟨n, by simp [hn]⟩

/-- A single rational market has all ten core properties and bounded cumulative loss
on every valid schedule in the pool, even with infinite-range payoffs. -/
theorem joint_market [Countable Φ] {W : WorldStream World} (survives : W.limit.Nonempty)
    {eval : World → Φ → ℚ} (unit : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (pool : ℕ → ℕ → Test Φ) :
    ∃ P : Market Φ ℚ,
      IsLogicalInductorStream W eval ((withTests completeEfficiencyClass pool).toTraderClass P) P ∧
      SatisfiesCompleteLIA W eval P ∧
      ∀ k, (∀ n, ∀ w ∈ W.atDay n, (pool k n).quote (eval w) ≤ (pool k n).upper) →
        ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N + 1), (pool k n).loss (P n) ≤ C := by
  obtain ⟨P, hp, li⟩ := lia_exists_bounded unit (withTests completeEfficiencyClass pool)
  refine ⟨P, li, satisfiesCompleteLIA_of_isLI survives unit hp ?_, ?_⟩
  · rintro T ⟨S, hs, rfl⟩
    exact li _ ⟨S, Or.inl hs, rfl⟩
  · intro k valid
    exact Test.bounded_loss (fun n => survives.mono (W.limit_subset n)) li (pool k)
      valid (Or.inr ⟨k, rfl⟩)

end Rati.LogicalInduction.MovingClaims
