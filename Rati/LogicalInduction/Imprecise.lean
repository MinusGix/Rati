/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Market

/-!
# Imprecise / Bid-Ask Logical Induction: Coherent Lower Previsions & Infra-Bayesianism

This module generalizes Logical Induction (`arXiv:1609.03543`) from sharp single-price markets
`P : Market Φ R` to **Bid-Ask Markets** `(bid, ask)` with `bid n φ ≤ ask n φ`, bridging directly
to **Walley's Coherent Lower/Upper Previsions** and **Kosoy's Infra-Bayesianism**—100% `ℝ`-free
over any Archimedean ordered field `R` (such as `ℚ`):

## Key Insights & Main Results

1. **Superlinear Profit Accounting (`BidAskMarket`, `bidAskPortfolioProfit`)**:
   * Buying `+q ≥ 0` shares pays `ask n φ`; selling `q < 0` shares receives `bid n φ`.
   * `bidAsk_eq_sharp`: When `bid = ask = P`, reduces identically to standard `portfolioProfit P`.
   * `bidAskPortfolioProfit_smul`: Positive homogeneity (`c ≥ 0`).
   * `bidAskPortfolioProfit_add_ge`: **Superadditivity** (netting opposing buy/sell orders saves
     the bid-ask spread `(ask - bid) ≥ 0`, earning at least as much as executing legs separately!).
2. **Coherent Lower/Upper Prevision Bounds & Provability Containment**:
   * `bidAsk_eventually_bid_le`: If `eval w φ ≤ u` on `W.atDay n`, then eventually
     `M.bid n φ < u + ε` (cannot persistently bid above the true supremum).
   * `bidAsk_eventually_ask_ge`: If `l ≤ eval w φ` on `W.atDay n`, then eventually
     `l - ε < M.ask n φ` (cannot persistently ask below the true infimum).
   * `bidAsk_provability_straddle`: When a claim `φ` settles to a sharp value `v` on `W.atDay n`,
     eventually `bid < v + ε` and `v - ε < ask`. A wide spread can persist indefinitely.
3. **Knightian Uncertainty / Credal Envelopes (`walley_envelope_isBidAskLI`)**:
   * For *any* nonempty credal set of worlds `W` (or shrinking `WorldStream`), the exact
     **Walley lower/upper prevision envelope** (`∀ w ∈ W, bid φ ≤ eval w φ ≤ ask φ`) is
     **unexploitable against `Set.univ` (ALL traders!)**—capturing pure Knightian ambiguity
     without forcing arbitrary sharp priors!
4. **Maximin Infra-LI-UDT (`bidAsk_maximin_selects_optimal`)**:
   * Under Bid-Ask Logical Induction, a **Maximin** decision-maker compares lower previsions
     `bid_a` (`ask_a` upper bounds, `bid_a` worst-case guarantees): if action `a*` has guaranteed
     worst-case payoff strictly exceeding the upper-bound payoff of suboptimal actions `b ≠ a*`,
     Maximin strictly selects `a*` even under Knightian ambiguity about suboptimal actions!
-/

namespace Rati.LogicalInduction.Imprecise

open Rati.LogicalInduction

/-! ### §1 Bid-Ask Markets & Superlinear Profit Accounting -/

section BidAskCore

variable {Φ World R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A **Bid-Ask Market** (imprecise pricing process): buying shares costs `ask`, selling shares
receives `bid`, with non-negative spread `bid n φ ≤ ask n φ`. -/
structure BidAskMarket (Φ R : Type*) [LE R] where
  /-- Bid price (lower prevision): price received when selling. -/
  bid : Market Φ R
  /-- Ask price (upper prevision): price paid when buying. -/
  ask : Market Φ R
  /-- Non-negative bid-ask spread (`bid ≤ ask`). -/
  bid_le_ask : ∀ n φ, bid n φ ≤ ask n φ

/-- Embed any sharp `Market Φ R` as a zero-spread `BidAskMarket Φ R`. -/
def BidAskMarket.ofSharp (P : Market Φ R) : BidAskMarket Φ R where
  bid := P
  ask := P
  bid_le_ask _ _ := le_rfl

/-- Single-claim bid-ask profit for `q` shares of `φ` on day `n` in world `w`:
`q * (eval w φ - ask n φ)` if `0 ≤ q` (buying), `q * (eval w φ - bid n φ)` if `q < 0` (selling). -/
def bidAskTerm (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (w : World) (n : ℕ) (φ : Φ) (q : R) : R :=
  if 0 ≤ q then q * (eval w φ - M.ask n φ) else q * (eval w φ - M.bid n φ)

/-- Net profit of portfolio `port` in bid-ask market `M` on day `n` in world `w`. -/
def bidAskPortfolioProfit (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (port : Portfolio Φ R) (w : World) (n : ℕ) : R :=
  port.sum (bidAskTerm M eval w n)

/-- Single-day profit of trader `T` in bid-ask market `M`. -/
def bidAskDayProfit (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (T : Trader Φ R) (w : World) (n : ℕ) : R :=
  bidAskPortfolioProfit M eval (T n) w n

/-- Cumulative profit of trader `T` through day `N` (inclusive) in bid-ask market `M`. -/
def bidAskWorldProfit (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (T : Trader Φ R) (w : World) (N : ℕ) : R :=
  ∑ n ∈ Finset.range (N + 1), bidAskDayProfit M eval T w n

omit [IsStrictOrderedRing R] in
@[simp]
theorem bidAskTerm_zero (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (w : World) (n : ℕ) (φ : Φ) :
    bidAskTerm M eval w n φ 0 = 0 := by
  simp [bidAskTerm]

omit [IsStrictOrderedRing R] in
@[simp]
theorem bidAskPortfolioProfit_zero (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (w : World) (n : ℕ) :
    bidAskPortfolioProfit M eval 0 w n = 0 := by
  simp [bidAskPortfolioProfit]

omit [IsStrictOrderedRing R] in
@[simp]
theorem bidAskPortfolioProfit_single (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (φ : Φ) (q : R) (w : World) (n : ℕ) :
    bidAskPortfolioProfit M eval (Finsupp.single φ q) w n = bidAskTerm M eval w n φ q := by
  simp [bidAskPortfolioProfit, Finsupp.sum_single_index]

omit [IsStrictOrderedRing R] in
/-- **Sharp-Market Reduction**: Zero-spread bid-ask markets recover `portfolioProfit`! -/
theorem bidAskPortfolioProfit_ofSharp (P : Market Φ R) (eval : World → Φ → R)
    (port : Portfolio Φ R) (w : World) (n : ℕ) :
    bidAskPortfolioProfit (BidAskMarket.ofSharp P) eval port w n =
      portfolioProfit P eval port w n := by
  unfold bidAskPortfolioProfit portfolioProfit Finsupp.sum
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp [bidAskTerm, BidAskMarket.ofSharp]

/-- **Positive Homogeneity**: Scaling any portfolio by `c ≥ 0` scales bid-ask profit by `c`. -/
theorem bidAskTerm_smul (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (w : World) (n : ℕ) (φ : Φ) {c : R} (hc : 0 ≤ c) (q : R) :
    bidAskTerm M eval w n φ (c * q) = c * bidAskTerm M eval w n φ q := by
  unfold bidAskTerm
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · by_cases hq : 0 ≤ q
    · have hcq : 0 ≤ c * q := mul_nonneg hc hq
      simp only [hq, hcq, ↓reduceIte]; ring
    · have hcq : ¬ 0 ≤ c * q := not_le.mpr (mul_neg_of_pos_of_neg hc_pos (not_le.mp hq))
      simp only [hq, hcq, ↓reduceIte]; ring

theorem bidAskPortfolioProfit_smul (M : BidAskMarket Φ R) (eval : World → Φ → R)
    {c : R} (hc : 0 ≤ c) (port : Portfolio Φ R) (w : World) (n : ℕ) :
    bidAskPortfolioProfit M eval (c • port) w n =
      c * bidAskPortfolioProfit M eval port w n := by
  unfold bidAskPortfolioProfit
  rw [Finsupp.sum_smul_index' (fun φ => bidAskTerm_zero M eval w n φ)]
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact bidAskTerm_smul M eval w n φ hc (port φ)

/-- **Pointwise Superadditivity**: Netting two orders `q₁ + q₂` on the same claim earns at least
the sum of executing them separately (saving spread `(ask - bid) ≥ 0` on cancelled shares!). -/
theorem bidAskTerm_add_ge (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (w : World) (n : ℕ) (φ : Φ) (q₁ q₂ : R) :
    bidAskTerm M eval w n φ q₁ + bidAskTerm M eval w n φ q₂ ≤
      bidAskTerm M eval w n φ (q₁ + q₂) := by
  have hsp : 0 ≤ M.ask n φ - M.bid n φ := sub_nonneg.mpr (M.bid_le_ask n φ)
  unfold bidAskTerm
  by_cases h1 : 0 ≤ q₁ <;> by_cases h2 : 0 ≤ q₂ <;> by_cases h12 : 0 ≤ q₁ + q₂
  · simp only [h1, h2, h12, ↓reduceIte]; linarith
  · linarith
  · simp only [h1, h2, h12, ↓reduceIte]
    have hq2 : q₂ < 0 := not_le.mp h2
    have hmul : 0 ≤ (-q₂) * (M.ask n φ - M.bid n φ) := mul_nonneg (by linarith) hsp
    linarith
  · simp only [h1, h2, h12, ↓reduceIte]
    have hmul : 0 ≤ q₁ * (M.ask n φ - M.bid n φ) := mul_nonneg h1 hsp
    linarith
  · simp only [h1, h2, h12, ↓reduceIte]
    have hq1 : q₁ < 0 := not_le.mp h1
    have hmul : 0 ≤ (-q₁) * (M.ask n φ - M.bid n φ) := mul_nonneg (by linarith) hsp
    linarith
  · simp only [h1, h2, h12, ↓reduceIte]
    have hmul : 0 ≤ q₂ * (M.ask n φ - M.bid n φ) := mul_nonneg h2 hsp
    linarith
  · linarith
  · simp only [h1, h2, h12, ↓reduceIte]; linarith

/-- **Portfolio Superadditivity**: `bidAskPortfolioProfit` is superadditive in portfolios! -/
theorem bidAskPortfolioProfit_add_ge (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (p₁ p₂ : Portfolio Φ R) (w : World) (n : ℕ) :
    bidAskPortfolioProfit M eval p₁ w n + bidAskPortfolioProfit M eval p₂ w n ≤
      bidAskPortfolioProfit M eval (p₁ + p₂) w n := by
  classical
  let s : Finset Φ := p₁.support ∪ p₂.support
  have h1 : bidAskPortfolioProfit M eval p₁ w n = ∑ φ ∈ s, bidAskTerm M eval w n φ (p₁ φ) := by
    unfold bidAskPortfolioProfit Finsupp.sum
    refine Finset.sum_subset Finset.subset_union_left fun φ _ hφ => ?_
    simp [Finsupp.notMem_support_iff.mp hφ]
  have h2 : bidAskPortfolioProfit M eval p₂ w n = ∑ φ ∈ s, bidAskTerm M eval w n φ (p₂ φ) := by
    unfold bidAskPortfolioProfit Finsupp.sum
    refine Finset.sum_subset Finset.subset_union_right fun φ _ hφ => ?_
    simp [Finsupp.notMem_support_iff.mp hφ]
  have h12 : bidAskPortfolioProfit M eval (p₁ + p₂) w n =
      ∑ φ ∈ s, bidAskTerm M eval w n φ (p₁ φ + p₂ φ) := by
    unfold bidAskPortfolioProfit Finsupp.sum
    refine Finset.sum_subset Finsupp.support_add fun φ _ hφ => ?_
    have hz : (p₁ + p₂) φ = 0 := Finsupp.notMem_support_iff.mp hφ
    rw [Finsupp.add_apply] at hz
    simp [hz]
  rw [h1, h2, h12, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun φ _ => bidAskTerm_add_ge M eval w n φ (p₁ φ) (p₂ φ)

/-- **Bid-Ask Exploitation**: Trader `T` exploits bid-ask market `M` relative to `W` if its
cumulative bid-ask wealth is bounded below on `W.atDay N` and unbounded above. -/
def ExploitsBidAsk (W : WorldStream World) (eval : World → Φ → R)
    (M : BidAskMarket Φ R) (T : Trader Φ R) : Prop :=
  (∃ B : R, ∀ N, ∀ w ∈ W.atDay N, -B ≤ bidAskWorldProfit M eval T w N) ∧
  (∀ K : R, ∃ N, ∃ w ∈ W.atDay N, K < bidAskWorldProfit M eval T w N)

/-- **Imprecise / Bid-Ask Logical Inductor Criterion**: No trader `T ∈ 𝒯` exploits `M`. -/
def IsBidAskLogicalInductor (W : WorldStream World) (eval : World → Φ → R)
    (𝒯 : Set (Trader Φ R)) (M : BidAskMarket Φ R) : Prop :=
  ∀ T ∈ 𝒯, ¬ ExploitsBidAsk W eval M T

omit [IsStrictOrderedRing R] in
/-- Zero-spread Bid-Ask Logical Inductors coincide identically with standard Logical Inductors! -/
theorem isBidAskLogicalInductor_ofSharp_iff (W : WorldStream World) (eval : World → Φ → R)
    (𝒯 : Set (Trader Φ R)) (P : Market Φ R) :
    IsBidAskLogicalInductor W eval 𝒯 (BidAskMarket.ofSharp P) ↔
      IsLogicalInductorStream W eval 𝒯 P := by
  have hwp : ∀ T w N,
      bidAskWorldProfit (BidAskMarket.ofSharp P) eval T w N = worldProfit P eval T w N := by
    intro T w N
    unfold bidAskWorldProfit worldProfit
    refine Finset.sum_congr rfl fun n _ => ?_
    exact bidAskPortfolioProfit_ofSharp P eval (T n) w n
  simp [IsBidAskLogicalInductor, IsLogicalInductorStream, ExploitsBidAsk, ExploitsStream,
    BoundedBelowStream, UnboundedAboveStream, hwp]

end BidAskCore

/-! ### §2 Coherent Lower/Upper Prevision Bounds & Provability Spread Collapse -/

section BidAskCoherence

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- **Bid-Ask Exploitation from Non-Negative Day Profits & Infinitely Many `≥ ε` Gains**. -/
theorem exploitsBidAsk_of_nonneg_and_inf_gain
    {W : WorldStream World} {eval : World → Φ → R} {M : BidAskMarket Φ R} {T : Trader Φ R}
    {w₀ : World} (hw₀ : w₀ ∈ W.limit) {ε : R} (hε : 0 < ε)
    (hnonneg : ∀ n, ∀ w ∈ W.atDay n, 0 ≤ bidAskDayProfit M eval T w n)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, ε ≤ bidAskDayProfit M eval T w₀ n) :
    ExploitsBidAsk W eval M T := by
  constructor
  · refine ⟨0, fun N w hw => ?_⟩
    rw [neg_zero]
    unfold bidAskWorldProfit
    exact Finset.sum_nonneg fun n hn =>
      hnonneg n w (W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hw)
  · intro K
    obtain ⟨m, hm⟩ := Archimedean.arch K hε
    have hcount : ∀ k : ℕ, ∃ N : ℕ, (k : R) * ε ≤ bidAskWorldProfit M eval T w₀ N := by
      intro k
      induction k with
      | zero =>
        refine ⟨0, ?_⟩
        rw [Nat.cast_zero, zero_mul]
        unfold bidAskWorldProfit
        exact Finset.sum_nonneg fun n hn =>
          hnonneg n w₀ (W.limit_subset n hw₀)
      | succ k ih =>
        rcases ih with ⟨N, hN⟩
        obtain ⟨n, hn, hgain⟩ := hinf (N + 1)
        refine ⟨n, ?_⟩
        have hsub : Finset.range (N + 1) ⊆ Finset.range n :=
          Finset.range_mono hn
        have hsum_le : bidAskWorldProfit M eval T w₀ N ≤
            ∑ i ∈ Finset.range n, bidAskDayProfit M eval T w₀ i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun i _ _ => hnonneg i w₀ (W.limit_subset i hw₀))
        have hsucc : bidAskWorldProfit M eval T w₀ n =
            (∑ i ∈ Finset.range n, bidAskDayProfit M eval T w₀ i) +
              bidAskDayProfit M eval T w₀ n :=
          Finset.sum_range_succ _ n
        push_cast
        linarith
    obtain ⟨N, hN⟩ := hcount (m + 1)
    refine ⟨N, w₀, W.limit_subset N hw₀, ?_⟩
    have hm' : K ≤ (m : R) * ε := by simpa [nsmul_eq_mul] using hm
    push_cast at hN
    linarith

/-- **Upper Prevision / Bid Coherence**:
If `eval w φ ≤ u` for all `w ∈ W.atDay n` (for `n ≥ t`), then a Bid-Ask Logical Inductor
cannot persistently bid above `u + ε`: eventually `M.bid n φ < u + ε`! -/
theorem bidAsk_eventually_bid_le
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (φ : Φ) (u : R) (t : ℕ)
    (hworld : ∀ n ≥ t, ∀ w ∈ W.atDay n, eval w φ ≤ u)
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader t
      (scaledTrader (fun n => ctsIndGt (ε / 2) (M.bid n φ) (u + ε / 2))
        (Finsupp.single φ (-1))) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, M.bid n φ < u + ε := by
  by_contra hnot
  push Not at hnot
  rcases hW with ⟨w₀, hw₀⟩
  let δ : R := ε / 2
  have hδ : 0 < δ := div_pos hε (by norm_num)
  let T : Trader Φ R :=
    shiftTrader t (scaledTrader (fun n => ctsIndGt δ (M.bid n φ) (u + δ))
      (Finsupp.single φ (-1)))
  apply hLI T hmem
  refine exploitsBidAsk_of_nonneg_and_inf_gain hw₀ hε ?_ ?_
  · intro n w hw
    unfold bidAskDayProfit T shiftTrader
    split_ifs with hnt
    · unfold scaledTrader
      have hwt_nn : 0 ≤ ctsIndGt δ (M.bid n φ) (u + δ) := ctsIndGt_nonneg ..
      rw [bidAskPortfolioProfit_smul M eval hwt_nn, bidAskPortfolioProfit_single]
      unfold bidAskTerm
      have hneg : ¬ (0 : R) ≤ -1 := by norm_num
      simp only [hneg, ↓reduceIte]
      by_cases hpos : 0 < ctsIndGt δ (M.bid n φ) (u + δ)
      · have hgt := lt_of_ctsIndGt_pos hδ hpos
        have hw' := hworld n hnt w hw
        exact mul_nonneg hwt_nn (by linarith)
      · have hz : ctsIndGt δ (M.bid n φ) (u + δ) = 0 := le_antisymm (not_lt.mp hpos) hwt_nn
        simp [hz]
    · simp
  · intro N
    obtain ⟨n, hn, hbid⟩ := hnot (max N t)
    have hnt : t ≤ n := le_trans (le_max_right N t) hn
    have hN : N ≤ n := le_trans (le_max_left N t) hn
    refine ⟨n, hN, ?_⟩
    unfold bidAskDayProfit T shiftTrader scaledTrader
    simp only [hnt, ↓reduceIte]
    have hge : u + δ + δ ≤ M.bid n φ := by dsimp [δ]; linarith
    rw [ctsIndGt_eq_one_of_ge hδ hge, one_smul, bidAskPortfolioProfit_single]
    unfold bidAskTerm
    have hneg : ¬ (0 : R) ≤ -1 := by norm_num
    simp only [hneg, ↓reduceIte]
    linarith [hworld n hnt w₀ (W.limit_subset n hw₀)]

/-- **Lower Prevision / Ask Coherence**:
If `l ≤ eval w φ` for all `w ∈ W.atDay n` (for `n ≥ t`), then a Bid-Ask Logical Inductor
cannot persistently ask below `l - ε`: eventually `l - ε < M.ask n φ`! -/
theorem bidAsk_eventually_ask_ge
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (φ : Φ) (l : R) (t : ℕ)
    (hworld : ∀ n ≥ t, ∀ w ∈ W.atDay n, l ≤ eval w φ)
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader t
      (scaledTrader (fun n => ctsIndLt (ε / 2) (M.ask n φ) (l - ε / 2))
        (Finsupp.single φ 1)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, l - ε < M.ask n φ := by
  by_contra hnot
  push Not at hnot
  rcases hW with ⟨w₀, hw₀⟩
  let δ : R := ε / 2
  have hδ : 0 < δ := div_pos hε (by norm_num)
  let T : Trader Φ R :=
    shiftTrader t (scaledTrader (fun n => ctsIndLt δ (M.ask n φ) (l - δ))
      (Finsupp.single φ 1))
  apply hLI T hmem
  refine exploitsBidAsk_of_nonneg_and_inf_gain hw₀ hε ?_ ?_
  · intro n w hw
    unfold bidAskDayProfit T shiftTrader
    split_ifs with hnt
    · unfold scaledTrader
      have hwt_nn : 0 ≤ ctsIndLt δ (M.ask n φ) (l - δ) := ctsIndGt_nonneg ..
      rw [bidAskPortfolioProfit_smul M eval hwt_nn, bidAskPortfolioProfit_single]
      unfold bidAskTerm
      have hpos1 : (0 : R) ≤ 1 := zero_le_one
      simp only [hpos1, ↓reduceIte]
      by_cases hpos : 0 < ctsIndLt δ (M.ask n φ) (l - δ)
      · have hlt := lt_of_ctsIndGt_pos hδ (by simpa [ctsIndLt] using hpos)
        have hw' := hworld n hnt w hw
        exact mul_nonneg hwt_nn (by linarith)
      · have hz : ctsIndLt δ (M.ask n φ) (l - δ) = 0 := le_antisymm (not_lt.mp hpos) hwt_nn
        simp [hz]
    · simp
  · intro N
    obtain ⟨n, hn, hask⟩ := hnot (max N t)
    have hnt : t ≤ n := le_trans (le_max_right N t) hn
    have hN : N ≤ n := le_trans (le_max_left N t) hn
    refine ⟨n, hN, ?_⟩
    unfold bidAskDayProfit T shiftTrader scaledTrader
    simp only [hnt, ↓reduceIte]
    have hge : M.ask n φ + δ ≤ l - δ := by dsimp [δ]; linarith
    have h1 : ctsIndLt δ (M.ask n φ) (l - δ) = 1 := by
      dsimp [ctsIndLt]
      exact ctsIndGt_eq_one_of_ge hδ hge
    rw [h1, one_smul, bidAskPortfolioProfit_single]
    unfold bidAskTerm
    have hpos1 : (0 : R) ≤ 1 := zero_le_one
    simp only [hpos1, ↓reduceIte]
    linarith [hworld n hnt w₀ (W.limit_subset n hw₀)]

/-- **Provability Containment**: If `eval w φ = v` on `W.atDay n` (for `n ≥ t`), then eventually
the bid-ask interval `[M.bid n φ, M.ask n φ]` straddles `v` within `ε`
(`M.bid n φ < v + ε` and `v - ε < M.ask n φ`, so the `ε`-fattened interval always contains `v`)! -/
theorem bidAsk_provability_straddle
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (φ : Φ) (v : R) (t : ℕ)
    (hworld : ∀ n ≥ t, ∀ w ∈ W.atDay n, eval w φ = v)
    {ε : R} (hε : 0 < ε)
    (hmem_bid : shiftTrader t
      (scaledTrader (fun n => ctsIndGt (ε / 2) (M.bid n φ) (v + ε / 2))
        (Finsupp.single φ (-1))) ∈ 𝒯)
    (hmem_ask : shiftTrader t
      (scaledTrader (fun n => ctsIndLt (ε / 2) (M.ask n φ) (v - ε / 2))
        (Finsupp.single φ 1)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, M.bid n φ < v + ε ∧ v - ε < M.ask n φ := by
  obtain ⟨N₁, hN₁⟩ := bidAsk_eventually_bid_le hW hLI φ v t
    (fun n hn w hw => (hworld n hn w hw).le) hε hmem_bid
  obtain ⟨N₂, hN₂⟩ := bidAsk_eventually_ask_ge hW hLI φ v t
    (fun n hn w hw => (hworld n hn w hw).ge) hε hmem_ask
  exact ⟨max N₁ N₂, fun n hn =>
    ⟨hN₁ n (le_trans (le_max_left N₁ N₂) hn), hN₂ n (le_trans (le_max_right N₁ N₂) hn)⟩⟩

omit [Archimedean R] in
/-- **Knightian / Walley Credal Envelope Theorem (`walley_envelope_isBidAskLI`)**:
Suppose a Bid-Ask Market `M` bounds `eval w φ` across all plausible worlds on day `n`, i.e.,
`M.bid n φ ≤ eval w φ ≤ M.ask n φ` for all `w ∈ W.atDay n` (for instance, the exact Walley
lower/upper prevision envelope `bid = inf_{w ∈ W_n} eval w φ`, `ask = sup_{w ∈ W_n} eval w φ`,
or the vacuous `[0, 1]` Knightian interval!).
Then **EVERY trade has non-positive profit (`≤ 0`) in EVERY plausible world**, so `M` is a
**Bid-Ask Logical Inductor against `Set.univ` (ALL traders!)**! -/
theorem walley_envelope_isBidAskLI
    {W : WorldStream World} {eval : World → Φ → R} {M : BidAskMarket Φ R}
    (henv : ∀ n, ∀ w ∈ W.atDay n, ∀ φ, M.bid n φ ≤ eval w φ ∧ eval w φ ≤ M.ask n φ) :
    IsBidAskLogicalInductor W eval Set.univ M := by
  intro T _ ⟨_, hhi⟩
  obtain ⟨N, w, hw, hgt⟩ := hhi 0
  have hle0 : bidAskWorldProfit M eval T w N ≤ 0 := by
    unfold bidAskWorldProfit
    refine Finset.sum_nonpos fun n hn => ?_
    have hwn : w ∈ W.atDay n := W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hw
    unfold bidAskDayProfit bidAskPortfolioProfit Finsupp.sum
    refine Finset.sum_nonpos fun φ _ => ?_
    unfold bidAskTerm
    have h := henv n w hwn φ
    split_ifs with hq
    · exact mul_nonpos_of_nonneg_of_nonpos hq (by linarith [h.2])
    · exact mul_nonpos_of_nonpos_of_nonneg (not_le.mp hq).le (by linarith [h.1])
  linarith

/-- **Maximin (Infra-Bayesian / Knightian) Decision Rule under Bid-Ask Logical Induction**:
Suppose an agent faces finite actions `A` with Bid-Ask counterfactual markets
`M : A → BidAskMarket Φ R` whose lower previsions `bid` and upper previsions `ask` satisfy:
* For the robust optimal action `a*`: `l_star ≤ eval w (util a*)` on `W.atDay n` (`n ≥ t`), AND
  its spread shrinks or its `bid` tracks `l_star` (`l_star - ε < (M a*).bid n (util a*)`), while
* For every suboptimal action `b ≠ a*`: `eval w (util b) ≤ u_b < l_star` on `W.atDay n` (even
  if `b` still has Knightian ambiguity `[0, u_b]`!).
Then **eventually `(M b).bid n (util b) < (M a*).bid n (util a*)` for every `b ≠ a*`** — so a
Maximin agent strictly selects `a*` without needing sharp priors on ambiguous suboptimal actions! -/
theorem bidAsk_maximin_selects_optimal {A : Type*} [Finite A]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} (M : A → BidAskMarket Φ R)
    (hLI : ∀ a, IsBidAskLogicalInductor W eval 𝒯 (M a))
    (util : A → Φ) (aStar : A) (lStar : R) (u : A → R) (t : ℕ)
    (hgap : ∀ b, b ≠ aStar → u b < lStar)
    (hStar_bid : ∀ ε, 0 < ε → ∃ N, ∀ n ≥ N, lStar - ε < (M aStar).bid n (util aStar))
    (hsub_world : ∀ b, b ≠ aStar → ∀ n ≥ t, ∀ w ∈ W.atDay n, eval w (util b) ≤ u b)
    (hmem_bid : ∀ b, b ≠ aStar → ∀ ε, 0 < ε →
      shiftTrader t
        (scaledTrader (fun n => ctsIndGt (ε / 2) ((M b).bid n (util b)) (u b + ε / 2))
          (Finsupp.single (util b) (-1))) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ b, b ≠ aStar →
      (M b).bid n (util b) < (M aStar).bid n (util aStar) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hpair : ∀ b : A, b ≠ aStar →
      ∃ N_b : ℕ, ∀ n ≥ N_b, (M b).bid n (util b) < (M aStar).bid n (util aStar) := by
    intro b hne
    let ε : R := (lStar - u b) / 2
    have hε : 0 < ε := div_pos (sub_pos.mpr (hgap b hne)) (by norm_num)
    obtain ⟨N₁, hN₁⟩ := hStar_bid ε hε
    obtain ⟨N₂, hN₂⟩ := bidAsk_eventually_bid_le hW (hLI b) (util b) (u b) t
      (hsub_world b hne) hε (hmem_bid b hne ε hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
    have h2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
    dsimp [ε] at h1 h2
    linarith
  have hall : ∀ s : Finset A,
      ∃ N : ℕ, ∀ n ≥ N, ∀ b ∈ s, b ≠ aStar →
        (M b).bid n (util b) < (M aStar).bid n (util aStar) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
    | insert b s hb ih =>
      obtain ⟨Ns, hNs⟩ := ih
      by_cases hba : b = aStar
      · refine ⟨Ns, fun n hn x hx hne => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact absurd hba hne
        · exact hNs n hn x hxs hne
      · obtain ⟨Nb, hNb⟩ := hpair b hba
        refine ⟨max Nb Ns, fun n hn x hx hne => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hNb n (le_trans (le_max_left Nb Ns) hn)
        · exact hNs n (le_trans (le_max_right Nb Ns) hn) x hxs hne
  obtain ⟨N, hN⟩ := hall Finset.univ
  exact ⟨N, fun n hn b hne => hN n hn b (Finset.mem_univ b) hne⟩

end BidAskCoherence

/-! ### §3 Multi-Agent Equilibrium Tiebreaking: Maximin vs. Optimism / Hurwicz -/

section EquilibriumTiebreaking

/-- Hurwicz criterion combining lower prevision `bid` and upper prevision `ask` with optimism
weight `α ∈ [0, 1]`: `α = 0` is Maximin (pessimism), `α = 1` is Maximax / UCB (optimism). -/
def hurwiczScore {Φ R : Type*} [CommRing R] [LE R] (M : BidAskMarket Φ R) (α : R)
    (n : ℕ) (φ : Φ) : R :=
  (1 - α) * M.bid n φ + α * M.ask n φ

/-- **Multi-Agent PD Tiebreaking Under Knightian Ambiguity (Maximin vs. Optimism / Hurwicz)**:
Consider a `(D, D)` status quo where defection's payoff is sharply known (`1/4` across all
plausible worlds) while cooperation is Knightian-ambiguous across `[0, 3/4]` (spanning both
opponent-defects `0` and twin-cooperates `3/4`).
1. The exact Walley envelope `M_ambig` (`bid D = ask D = 1/4`, `bid C = 0`, `ask C = 3/4`) is a
   **`Set.univ`-unexploitable Bid-Ask Logical Inductor**!
2. Under **Maximin (`α = 0`)**, the agent strictly locks into `.D` (`0 < 1/4`).
3. Under **Hurwicz optimism (`α > 1 / 3`, including pure Optimism / UCB `α = 1`)**, the agent
   **strictly prefers `.C` over `.D`** on every day `n`—destabilizing the `(D, D)` trap! -/
theorem bidAsk_pd_maximin_vs_hurwicz :
    ∃ (eval : Bool → Bool → ℚ) (M : BidAskMarket Bool ℚ),
      -- `false` = `.D` (sharp `1/4`), `true` = `.C` (ambiguous `0` vs `3/4` across `Bool` worlds)
      (∀ w, eval w false = 1 / 4) ∧
      eval false true = 0 ∧ eval true true = 3 / 4 ∧
      -- `M` is a Bid-Ask Logical Inductor against ALL traders (`Set.univ`)!
      IsBidAskLogicalInductor (WorldStream.const (Set.univ : Set Bool)) eval Set.univ M ∧
      -- Maximin (`α = 0`) locks into `.D` (`false`):
      (∀ n, hurwiczScore M 0 n true < hurwiczScore M 0 n false) ∧
      -- Hurwicz (`α > 1/3`, including Optimism `α = 1`) escapes `.D` and prefers `.C` (`true`)!
      (∀ (α : ℚ), (1 / 3 : ℚ) < α → ∀ n, hurwiczScore M α n false < hurwiczScore M α n true) := by
  let eval : Bool → Bool → ℚ := fun w a =>
    match a, w with
    | false, _ => 1 / 4
    | true, false => 0
    | true, true => 3 / 4
  let M : BidAskMarket Bool ℚ :=
    { bid := fun _ a => if a then 0 else 1 / 4
      ask := fun _ a => if a then 3 / 4 else 1 / 4
      bid_le_ask := fun _ a => by cases a <;> norm_num }
  refine ⟨eval, M, fun w => by cases w <;> rfl, rfl, rfl, ?_, ?_, ?_⟩
  · refine walley_envelope_isBidAskLI fun _ w _ a => ?_
    cases a <;> cases w <;> dsimp [M, eval] <;> constructor <;> norm_num
  · intro n
    dsimp [hurwiczScore, M]
    norm_num
  · intro α hα n
    dsimp [hurwiczScore, M]
    linarith

end EquilibriumTiebreaking

end Rati.LogicalInduction.Imprecise
