/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDictionary
import Rati.LogicalInduction.UniversalReinvestment

/-!
# Exact transfer of capital bounds through a fixed portfolio dictionary

A reduced price path with a wealth bound prices constant portfolios
exactly. Extend it at each date while respecting all representations.
Every full-language unit-risk position has a payoff floor. Finite
upside therefore gives finite spread, so a dictionary portfolio and
cash reproduce the position. The same representation holds tomorrow,
since the evidence shrinks. Cash cancels both in the overnight price
change and in the terminal payoff.

Conversely, a dictionary trader can always trade the underlying shares
directly. These transfers preserve the exact budget and starting date
over any ordered field, with no restriction on either language's size.
-/

namespace Rati.LogicalInduction.Universal.Dictionary

variable {Φ World ι R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {books : ι → Portfolio Φ R}
  {P : Market Φ R} {Z : Market ι R} {m n i : ℕ} {K a : R}
  {q : Portfolio Φ R} {u : Portfolio ι R}

/-- Full quotes price every representation valid on the same date. -/
def Extends (W : WorldStream World) (eval : World → Φ → R) (books : ι → Portfolio Φ R)
    (m : ℕ) (Z : Market ι R) (P : Market Φ R) : Prop :=
  ∀ i ≥ m, ∀ q u a, Rep (W.atDay i) eval books q u a → value (P i) q = a + value (Z i) u

theorem extends_of_wealth (live : ∀ i ≥ m, (W.atDay i).Nonempty)
    (cap : WealthAt W (payoff eval books) Z m K) : ∃ P, Extends W eval books m Z P := by
  have exists_price (i) (hi : m ≤ i) :
      ∃ p, ∀ q u a, Rep (W.atDay i) eval books q u a → value p q = a + value (Z i) u := by
    apply extend_price
    intro u a fixed
    have flat : Spread (W.atDay i) (payoff eval books) u 0 := by
      intro w hw v hv
      rw [fixed w hw, fixed v hv, sub_self]
    obtain ⟨w, hw⟩ := live i hi
    have eq := (one_day_of_wealth cap hi).abs_le_spread flat le_rfl w hw
    rwa [abs_nonpos_iff, sub_eq_zero, fixed w hw, eq_comm] at eq
  choose! P price using exists_price
  exact ⟨P, price⟩

section Algebra
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem Extends.agrees (prices : Extends W eval books m Z P) (hi : m ≤ i) (j : ι) :
    value (P i) (books j) = Z i j := by
  have same : Rep (W.atDay i) eval books (books j) (Finsupp.single j 1) 0 :=
    fun w _ => by simp [payoff]
  simpa using prices i hi _ _ _ same

theorem Extends.profit (prices : Extends W eval books m Z P) (hi : m ≤ i)
    (same : Rep (W.atDay i) eval books q u a) (w) (hw : w ∈ W.atDay i) :
    portfolioProfit P eval q w i = portfolioProfit Z (payoff eval books) u w i := by
  rw [profit_value, profit_value, prices i hi _ _ _ same, same w hw, add_sub_add_left_eq_sub]

theorem Extends.tick_eq (prices : Extends W eval books m Z P) (hi : m ≤ i)
    (same : Rep (W.atDay i) eval books q u a) : tick P i q = tick Z i u := by
  have next : Rep (W.atDay (i + 1)) eval books q u a :=
    fun w hw => same w (W.anti (Nat.le_succ i) hw)
  rw [tick, tick, prices _ (hi.trans (Nat.le_succ i)) _ _ _ next, prices i hi _ _ _ same,
    add_sub_add_left_eq_sub]

end Algebra

/-- Finite upside is needed only to represent positions with a certified floor. -/
theorem rep_of_risk (span : Spans (W.atDay i) eval books)
    (finite : FiniteUpside (W.atDay i) eval Set.univ) (risk : UnitRisk W eval P i q) :
    ∃ u a, Rep (W.atDay i) eval books q u a := by
  let b := value (P i) q - 1
  have low (w) (hw : w ∈ W.atDay i) : b ≤ value (eval w) q := by
    have floor := risk w hw
    rw [profit_value] at floor
    unfold b
    linarith
  obtain ⟨B, high⟩ := finite q trivial b low
  exact span q |B - b| (abs_nonneg _) fun w hw v hv =>
    (sub_le_sub (high w hw) (low v hv)).trans (le_abs_self _)

/-- Replace each holding independently, with identical available cash
at every later trade and identical settlement on the tested date. -/
theorem Extends.growth (prices : Extends W eval books m Z P)
    (span : ∀ i ≥ m, Spans (W.atDay i) eval books)
    (finite : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (cap : GrowthAt W (payoff eval books) Z m K) : GrowthAt W eval P m K := by
  intro n hn T late risk up w hw
  have trades (i) : ∃ u, (i < m → u = 0) ∧ (i ≤ n →
      tick P i (T i) = tick Z i u ∧ ∀ y ∈ W.atDay i,
        portfolioProfit P eval (T i) y i = portfolioProfit Z (payoff eval books) u y i) := by
    rcases lt_or_ge i m with early | hi
    · exact ⟨0, fun _ => rfl, fun _ => by simp [late i early]⟩
    rcases le_or_gt i n with tested | after
    · obtain ⟨u, _, same⟩ := rep_of_risk (span i hi) (finite i hi) (risk i tested)
      exact ⟨u, fun h => (hi.not_gt h).elim, fun _ =>
        ⟨prices.tick_eq hi same, prices.profit hi same⟩⟩
    exact ⟨0, fun _ => rfl, fun h => (after.not_ge h).elim⟩
  choose U quiet matchTrade using trades
  have legal (i) (hi : i ≤ n) : UnitRisk W (payoff eval books) Z i (U i) := by
    intro y hy
    rw [← (matchTrade i hi).2 y hy]
    exact risk i hi y hy
  have rises (i) (hi : i < n) : 0 ≤ tick Z i (U i) :=
    (up i hi).trans_eq (matchTrade i hi.le).1
  have eq : capital P T n = capital Z U n := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [(matchTrade j (Finset.mem_range.mp hj).le).1]
  rw [eq, (matchTrade n le_rfl).2 w hw]
  exact cap n hn U quiet legal rises w hw

section Expansion
omit [LinearOrder R] [IsStrictOrderedRing R]

/-- Trade each entry's constituent shares on the same date. -/
noncomputable def expand (books : ι → Portfolio Φ R) (U : Trader ι R) : Trader Φ R :=
  fun j => Finsupp.linearCombination R books (U j)

/-- Expanding trades preserves cumulative profit in every world,
including worlds that have ceased to be possible. -/
theorem profit_expand (agree : ∀ i ≥ m, ∀ j, value (P i) (books j) = Z i j)
    {U : Trader ι R} (late : ∀ i < m, U i = 0) (w : World) (n : ℕ) :
    worldProfit P eval (expand books U) w n = worldProfit Z (payoff eval books) U w n := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_ge i m with early | hi
  · simp [dayProfit, expand, late i early]
  rw [dayProfit, dayProfit, profit_value, profit_value, expand,
    value_combination, value_combination, funext (agree i hi)]
  rfl

end Expansion

omit [IsStrictOrderedRing R] in
/-- Restriction needs no spanning or boundedness hypotheses. -/
theorem wealth_of_agreement (cap : WealthAt W eval P m K)
    (agree : ∀ i ≥ m, ∀ j, value (P i) (books j) = Z i j) :
    WealthAt W (payoff eval books) Z m K := by
  intro U late n risk w hw
  have quiet (i) (hi : i < m) : expand books U i = 0 := by simp [expand, late i hi]
  rw [← profit_expand agree late]
  refine cap _ quiet _ ?_ w hw
  intro j hj v hv
  rw [profit_expand agree late]
  exact risk j hj v hv

/-- The same starting date and wealth cap work on the full language
exactly when they work on the given dictionary price path. -/
theorem wealth_iff (live : ∀ i, (W.atDay i).Nonempty)
    (span : ∀ i ≥ m, Spans (W.atDay i) eval books)
    (finite : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ) (nn : 0 ≤ K) :
    WealthAt W (payoff eval books) Z m K ↔
      ∃ P, WealthAt W eval P m K ∧ ∀ i ≥ m, ∀ j, value (P i) (books j) = Z i j := by
  constructor
  · intro cap
    obtain ⟨P, prices⟩ := extends_of_wealth (fun i _ => live i) cap
    have growth := prices.growth span finite ((wealth_iff_growth nn).mp cap)
    exact ⟨P, (wealth_iff_growth nn).mpr growth, fun _ hi => prices.agrees hi⟩
  rintro ⟨P, cap, agree⟩
  exact wealth_of_agreement cap agree

end Rati.LogicalInduction.Universal.Dictionary
