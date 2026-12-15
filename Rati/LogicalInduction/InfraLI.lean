/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Imprecise
import Rati.LogicalInduction.Existence
import Rati.LogicalInduction.Timely
import Rati.Cartesian.InfraBayesian

/-!
# Full Bid-Ask / Infra-Bayesian Logical Induction Suite (`Rati/LogicalInduction/InfraLI.lean`)

This module extends `Rati.LogicalInduction.Imprecise` into a complete, 100% `ℝ`-free
**Imprecise / Infra-Bayesian Logical Induction** theory over arbitrary Archimedean ordered fields
`R` (and constructively over `ℚ`), bridging directly to `Rati.LogicalInduction.Existence` and
`Rati.Cartesian.InfraBayesian`:

## Architecture & Main Results

1. **§1 Spread-Widening Monotonicity & Walley Coherent Prevision Laws**:
   * `BidAskMarket.Nested`: `[M₁.bid, M₁.ask] ⊆ [M₂.bid, M₂.ask]` implies
     `bidAskPortfolioProfit M₂ ≤ bidAskPortfolioProfit M₁`, so wider spreads preserve
     Bid-Ask Logical Induction (`isBidAskLI_of_nested`, `isBidAskLI_of_sharp_selector`).
   * Walley's coherence laws for any Bid-Ask Logical Inductor (using superadditivity so no
     distinctness assumption `φ ≠ ψ` is needed!):
     - Complement conjugacy (`bidAsk_eventually_complement_bounds`): `bid φ + bid ψ < 1 + ε` and
       `1 - ε < ask φ + ask ψ`.
     - Monotonicity (`bidAsk_eventually_mono`): `eval φ ≤ eval ψ ⟹ bid φ < ask ψ + ε`.
     - Additivity bounds (`bidAsk_eventually_add_bounds`):
       `bid φ + bid ψ < ask χ + ε` and `bid χ < ask φ + ask ψ + ε`.

2. **§2 Bid-Ask `Budgeter`, Superadditive `TradingFirm`, & `ℝ`-Free Existence over `ℚ`**:
   * `bidAskMarketMaker_not_exploits`, `IsBidAskBudgeted`,
     `budgeted_exploitsBidAsk_of_exploitsBidAsk`.
   * **`bidAskTradingFirm_dayProfit_ge` & `bidAskTradingFirm_dominance`**: Because
     `bidAskPortfolioProfit` is **superadditive** (`bidAskPortfolioProfit_add_ge`) and positively
     homogeneous (`bidAskPortfolioProfit_smul`), the finite-cut `tradingFirmTrader` dominates the
     weighted sum of budgeted bid-ask profits in the *exact* direction needed for both lower-bound
     control and upper-bound exploitation inheritance, yielding `bidAsk_lia_is_logical_inductor`!
   * **`exists_bidAsk_marketMaker_day`**: Direct Sperner fixed-point Bid-Ask `MarketMaker` over
     `ℚ` for any prescribed spread `s : Φ → ℚ` (`0 ≤ s φ`) and any Lipschitz portfolio map
     `F(bid, ask)` depending on *both* `bid` and `ask`.
   * **`bidAsk_lia_exists_with_spread` & `bidAsk_lia_nontrivial_spread_exists`**: End-to-end
     `ℝ`-free existence of `[0, 1]`-valued Bid-Ask Logical Inductors over `ℚ` with arbitrary
     prescribed spreads, plus a strict-generalization theorem exhibiting a persistent spread `≥ Δ`
     on undecided claims while collapsing to exact truth values on settled claims.

3. **§3 Conditional Lower/Upper Previsions: Ratio Coherence & Walley GBR vs. Kosoy `infraUpdate`**:
   * **`bidAsk_conditional_ratio_lower` & `bidAsk_conditional_ratio_upper`**: For Boolean event
     `E` and conjunction `φE = E · φ`, if `l ≤ φ ≤ u` given `E = 1`, eventually
     `l * bid E < ask φE + ε` and `bid φE < u * ask E + ε`.
   * **`walley_gbr_iff_credalBayes`**: Exact equivalence proving that for any crisp `InfraDist Θ`
     with positive lower event probability, Walley's Generalized Bayes Rule zero-crossing
     `0 ≤ Θ.eval (1_S · (f - μ))` coincides with `μ ≤ (Θ.credalBayesUpdate S hpos).eval f`.
   * **`walley_gbr_violates_dc_vs_infraUpdate`**: Exact dynamic-consistency separation proving
     Walley's GBR / credal Bayes updating can **reverse** strict preferences on `CoinWorld`,
     whereas Kosoy's `infraUpdate` preserves the exact ex-ante ranking!

4. **§4 Bid-Ask Preemptive Learning, Introspection, Liar Escape, Self-Trust, & Calibration**:
   * **Preemptive Learning (`bidAsk_preemptive_learning_lower`, `_upper`)**:
     Future bids `≥ b` pull up present asks (`a < M.ask n (φ n)`), and future asks `≤ a` pull
     down present bids (`M.bid n (φ n) < b`).
   * **Introspection & Knightian Liar (`bidAsk_introspection_ask_ge`, `bidAsk_introspection_bid_le`,
     `bidAsk_liar_straddle`, `bidAsk_knightian_liar_escape`)**: The `ε`-fattened interval
     `[bid - ε, ask + ε]` must straddle the Liar threshold `p`, yet a Knightian spread `[0, 1]`
     escapes the Liar without collapsing to a sharp point mass!
   * **Bid-Ask Self-Trust / Imprecise Martingale (`bidAsk_selfTrust_bid_le_ask`,
     `bidAsk_selfTrust_ask_ge_bid`, `bidAsk_anticipated_spread_shrinkage_allowed`)**:
     Eventually `M.bid n (futBid n) < M.ask n (X n) + ε` and
     `M.bid n (X n) < M.ask n (futAsk n) + ε`—forbidding expected interval escape while *allowing*
     expected ambiguity shrinkage (`[0, 1] ↦ [1/2, 1/2]`)!
   * **Bid-Ask Recurring Calibration (`bidAsk_recurring_unbiasedness_bid`,
     `bidAsk_recurring_unbiasedness_ask`, `bidAsk_recurring_calibration_interval`)**:
     On any divergent continuous-indicator subsequence where `bid ≥ a` and `ask ≤ b`, any limit
     `L` of the empirical truth frequency must satisfy `a ≤ L ≤ b`.

5. **§5 Bidirectional `InfraDist` ↔ `BidAskMarket` & Nirvana-UDT Bridge**:
   * `infraDist_prob_nested_fullIgnorance` & `bidAsk_tracks_infraDist_fullIgnorance`: Connects
     `InfraDist.toBidAskMarket` to `fullIgnorance` envelopes and Bid-Ask LIA convergence.
   * **`bidAsk_nirvana_maximin_selects_udt11`**: Combines `bidAsk_maximin_selects_optimal`
     (`Imprecise.lean`) with `nirvana_trick_exact_of_faithful` (`InfraBayesian.lean`)—a causal
     Bid-Ask Logical Inductor tracking `nirvanaFrame P M` under Maximin eventually strictly
     selects the exact acausal **UDT 1.1** optimal policy!
-/

namespace Rati.LogicalInduction.InfraLI

open scoped BigOperators
open Rati.LogicalInduction Rati.LogicalInduction.Imprecise Rati.LogicalInduction.Construction
  Rati.LogicalInduction.Existence Rati.Math Rati.Cartesian Rati.Cartesian.InfraBayesian

/-! ## §1 Spread-Widening Monotonicity & Walley Coherent Prevision Laws -/

section BidAskNestingAndCoherence

variable {Φ World R : Type*}

/-- Market `M₁` is **nested inside** `M₂` (`[M₁.bid, M₁.ask] ⊆ [M₂.bid, M₂.ask]`): `M₂` has at
least as wide a bid-ask spread as `M₁` on every day and claim. -/
def Nested [LE R] (M₁ M₂ : BidAskMarket Φ R) : Prop :=
  ∀ n φ, M₂.bid n φ ≤ M₁.bid n φ ∧ M₁.ask n φ ≤ M₂.ask n φ

section Monotonicity

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem bidAskTerm_le_of_nested {M₁ M₂ : BidAskMarket Φ R} (h : Nested M₁ M₂)
    (eval : World → Φ → R) (w : World) (n : ℕ) (φ : Φ) (q : R) :
    bidAskTerm M₂ eval w n φ q ≤ bidAskTerm M₁ eval w n φ q := by
  unfold bidAskTerm
  have hφ := h n φ
  split_ifs with hq
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left hφ.2 _) hq
  · have hq' : q ≤ 0 := (not_le.mp hq).le
    have hsub : eval w φ - M₁.bid n φ ≤ eval w φ - M₂.bid n φ := sub_le_sub_left hφ.1 _
    exact mul_le_mul_of_nonpos_left hsub hq'

theorem bidAskPortfolioProfit_le_of_nested {M₁ M₂ : BidAskMarket Φ R} (h : Nested M₁ M₂)
    (eval : World → Φ → R) (port : Portfolio Φ R) (w : World) (n : ℕ) :
    bidAskPortfolioProfit M₂ eval port w n ≤ bidAskPortfolioProfit M₁ eval port w n := by
  unfold bidAskPortfolioProfit Finsupp.sum
  exact Finset.sum_le_sum fun φ _ => bidAskTerm_le_of_nested h eval w n φ (port φ)

theorem bidAskWorldProfit_le_of_nested {M₁ M₂ : BidAskMarket Φ R} (h : Nested M₁ M₂)
    (eval : World → Φ → R) (T : Trader Φ R) (w : World) (N : ℕ) :
    bidAskWorldProfit M₂ eval T w N ≤ bidAskWorldProfit M₁ eval T w N := by
  unfold bidAskWorldProfit bidAskDayProfit
  exact Finset.sum_le_sum fun n _ => bidAskPortfolioProfit_le_of_nested h eval (T n) w n

/-- **Spread-Widening Monotonicity**: Widening the bid-ask spread can never create an
exploitation—if `M₁` is a Bid-Ask Logical Inductor against `𝒯` and `Nested M₁ M₂`, then `M₂` is
also a Bid-Ask Logical Inductor against `𝒯`! -/
theorem isBidAskLI_of_nested {W : WorldStream World} {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M₁ M₂ : BidAskMarket Φ R}
    (h : Nested M₁ M₂) (hLI : IsBidAskLogicalInductor W eval 𝒯 M₁) :
    IsBidAskLogicalInductor W eval 𝒯 M₂ := by
  intro T hT ⟨⟨B, hlo⟩, hhi⟩
  apply hLI T hT
  refine ⟨⟨B, fun N w hw => le_trans (hlo N w hw) (bidAskWorldProfit_le_of_nested h eval T w N)⟩,
    fun K => ?_⟩
  obtain ⟨N, w, hw, hgt⟩ := hhi K
  exact ⟨N, w, hw, lt_of_lt_of_le hgt (bidAskWorldProfit_le_of_nested h eval T w N)⟩

/-- **Sharp-Selector Implication**: If a sharp Logical Inductor `P` lies inside `[M.bid, M.ask]`
everywhere, then `M` is automatically a Bid-Ask Logical Inductor against the same trader class! -/
theorem isBidAskLI_of_sharp_selector {W : WorldStream World} {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {P : Market Φ R} {M : BidAskMarket Φ R}
    (hP : ∀ n φ, M.bid n φ ≤ P n φ ∧ P n φ ≤ M.ask n φ)
    (hLI : IsLogicalInductorStream W eval 𝒯 P) :
    IsBidAskLogicalInductor W eval 𝒯 M := by
  have h1 : IsBidAskLogicalInductor W eval 𝒯 (BidAskMarket.ofSharp P) :=
    (isBidAskLogicalInductor_ofSharp_iff W eval 𝒯 P).mpr hLI
  exact isBidAskLI_of_nested (M₁ := BidAskMarket.ofSharp P) hP h1

end Monotonicity

section WalleyCoherence

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- **Generic Bid-Ask Linear-Inequality Coherence Helper**:
If a fixed portfolio `port` has day-`n` bid-ask profit `≥ lhs n - rhs n` on every `w ∈ W.atDay n`
(`n ≥ t`), then a Bid-Ask Logical Inductor must eventually satisfy `lhs n < rhs n + ε`! -/
theorem bidAsk_eventually_lt_add_of_portfolio_ge
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (port : Portfolio Φ R) (lhs rhs : ℕ → R) (t : ℕ)
    (hprof : ∀ n ≥ t, ∀ w ∈ W.atDay n,
      lhs n - rhs n ≤ bidAskPortfolioProfit M eval port w n)
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader t
      (scaledTrader (fun n => ctsIndGt (ε / 2) (lhs n) (rhs n + ε / 2)) port) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, lhs n < rhs n + ε := by
  by_contra hnot
  push Not at hnot
  rcases hW with ⟨w₀, hw₀⟩
  let δ : R := ε / 2
  have hδ : 0 < δ := div_pos hε (by norm_num)
  let T : Trader Φ R :=
    shiftTrader t (scaledTrader (fun n => ctsIndGt δ (lhs n) (rhs n + δ)) port)
  apply hLI T hmem
  refine exploitsBidAsk_of_nonneg_and_inf_gain hw₀ hε ?_ ?_
  · intro n w hw
    unfold bidAskDayProfit T shiftTrader
    split_ifs with hnt
    · unfold scaledTrader
      have hwt_nn : 0 ≤ ctsIndGt δ (lhs n) (rhs n + δ) := ctsIndGt_nonneg ..
      rw [bidAskPortfolioProfit_smul M eval hwt_nn]
      by_cases hpos : 0 < ctsIndGt δ (lhs n) (rhs n + δ)
      · have hgt := lt_of_ctsIndGt_pos hδ hpos
        have hp := hprof n hnt w hw
        exact mul_nonneg hwt_nn (by linarith)
      · have hz : ctsIndGt δ (lhs n) (rhs n + δ) = 0 := le_antisymm (not_lt.mp hpos) hwt_nn
        simp [hz]
    · simp
  · intro N
    obtain ⟨n, hn, hge⟩ := hnot (max N t)
    have hnt : t ≤ n := le_trans (le_max_right N t) hn
    have hN : N ≤ n := le_trans (le_max_left N t) hn
    refine ⟨n, hN, ?_⟩
    unfold bidAskDayProfit T shiftTrader scaledTrader
    simp only [hnt, ↓reduceIte]
    have hge' : rhs n + δ + δ ≤ lhs n := by dsimp [δ]; linarith
    rw [ctsIndGt_eq_one_of_ge hδ hge', one_smul]
    linarith [hprof n hnt w₀ (W.limit_subset n hw₀)]

/-- **Walley Complement / Conjugacy Coherence (`bidAsk_eventually_complement_bounds`)**:
If `eval w φ + eval w ψ = 1` on `W.atDay n` (`n ≥ t`), then eventually:
1. `M.bid n φ + M.bid n ψ < 1 + ε` (no simultaneous over-bidding of `φ` and `¬φ`), and
2. `1 - ε < M.ask n φ + M.ask n ψ` (no simultaneous under-asking of `φ` and `¬φ`).
Notice that `bidAskPortfolioProfit_add_ge` handles even `φ = ψ` cleanly! -/
theorem bidAsk_eventually_complement_bounds
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (φ ψ : Φ) (t : ℕ)
    (hcomp : ∀ n ≥ t, ∀ w ∈ W.atDay n, eval w φ + eval w ψ = 1)
    {ε : R} (hε : 0 < ε)
    (hmem_bid : shiftTrader t
      (scaledTrader (fun n => ctsIndGt (ε / 2) (M.bid n φ + M.bid n ψ) (1 + ε / 2))
        (Finsupp.single φ (-1) + Finsupp.single ψ (-1))) ∈ 𝒯)
    (hmem_ask : shiftTrader t
      (scaledTrader (fun n => ctsIndGt (ε / 2) 1 (M.ask n φ + M.ask n ψ + ε / 2))
        (Finsupp.single φ 1 + Finsupp.single ψ 1)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, M.bid n φ + M.bid n ψ < 1 + ε ∧ 1 - ε < M.ask n φ + M.ask n ψ := by
  have h1 : ∃ N₁, ∀ n ≥ N₁, M.bid n φ + M.bid n ψ < 1 + ε := by
    refine bidAsk_eventually_lt_add_of_portfolio_ge hW hLI
      (Finsupp.single φ (-1) + Finsupp.single ψ (-1))
      (fun n => M.bid n φ + M.bid n ψ) (fun _ => 1) t ?_ hε hmem_bid
    intro n hn w hw
    have hadd := bidAskPortfolioProfit_add_ge M eval
      (Finsupp.single φ (-1)) (Finsupp.single ψ (-1)) w n
    simp only [bidAskPortfolioProfit_single, bidAskTerm] at hadd
    have hneg : ¬ (0 : R) ≤ -1 := by norm_num
    simp only [hneg, ↓reduceIte] at hadd
    linarith [hcomp n hn w hw]
  have h2 : ∃ N₂, ∀ n ≥ N₂, 1 < M.ask n φ + M.ask n ψ + ε := by
    refine bidAsk_eventually_lt_add_of_portfolio_ge hW hLI
      (Finsupp.single φ 1 + Finsupp.single ψ 1)
      (fun _ => 1) (fun n => M.ask n φ + M.ask n ψ) t ?_ hε hmem_ask
    intro n hn w hw
    have hadd := bidAskPortfolioProfit_add_ge M eval
      (Finsupp.single φ 1) (Finsupp.single ψ 1) w n
    simp only [bidAskPortfolioProfit_single, bidAskTerm, zero_le_one, ↓reduceIte] at hadd
    linarith [hcomp n hn w hw]
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  refine ⟨max N₁ N₂, fun n hn => ⟨hN₁ n (le_trans (le_max_left _ _) hn), ?_⟩⟩
  linarith [hN₂ n (le_trans (le_max_right _ _) hn)]

/-- **Walley Monotonicity / Entailment Coherence (`bidAsk_eventually_mono`)**:
If `eval w φ ≤ eval w ψ` on `W.atDay n` (`n ≥ t`), then eventually `M.bid n φ < M.ask n ψ + ε`! -/
theorem bidAsk_eventually_mono
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (φ ψ : Φ) (t : ℕ)
    (hmono : ∀ n ≥ t, ∀ w ∈ W.atDay n, eval w φ ≤ eval w ψ)
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader t
      (scaledTrader (fun n => ctsIndGt (ε / 2) (M.bid n φ) (M.ask n ψ + ε / 2))
        (Finsupp.single φ (-1) + Finsupp.single ψ 1)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, M.bid n φ < M.ask n ψ + ε := by
  refine bidAsk_eventually_lt_add_of_portfolio_ge hW hLI
    (Finsupp.single φ (-1) + Finsupp.single ψ 1)
    (fun n => M.bid n φ) (fun n => M.ask n ψ) t ?_ hε hmem
  intro n hn w hw
  have hadd := bidAskPortfolioProfit_add_ge M eval
    (Finsupp.single φ (-1)) (Finsupp.single ψ 1) w n
  simp only [bidAskPortfolioProfit_single, bidAskTerm, zero_le_one, ↓reduceIte] at hadd
  have hneg : ¬ (0 : R) ≤ -1 := by norm_num
  simp only [hneg, ↓reduceIte] at hadd
  linarith [hmono n hn w hw]

/-- **Walley Superadditivity / Subadditivity Coherence (`bidAsk_eventually_add_bounds`)**:
If `eval w χ = eval w φ + eval w ψ` on `W.atDay n` (`n ≥ t`), then eventually:
1. `M.bid n φ + M.bid n ψ < M.ask n χ + ε`, and
2. `M.bid n χ < M.ask n φ + M.ask n ψ + ε`. -/
theorem bidAsk_eventually_add_bounds
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (φ ψ χ : Φ) (t : ℕ)
    (hsum : ∀ n ≥ t, ∀ w ∈ W.atDay n, eval w χ = eval w φ + eval w ψ)
    {ε : R} (hε : 0 < ε)
    (hmem₁ : shiftTrader t
      (scaledTrader (fun n => ctsIndGt (ε / 2) (M.bid n φ + M.bid n ψ) (M.ask n χ + ε / 2))
        (Finsupp.single φ (-1) + Finsupp.single ψ (-1) + Finsupp.single χ 1)) ∈ 𝒯)
    (hmem₂ : shiftTrader t
      (scaledTrader (fun n => ctsIndGt (ε / 2) (M.bid n χ) (M.ask n φ + M.ask n ψ + ε / 2))
        (Finsupp.single φ 1 + Finsupp.single ψ 1 + Finsupp.single χ (-1))) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N,
      M.bid n φ + M.bid n ψ < M.ask n χ + ε ∧
      M.bid n χ < M.ask n φ + M.ask n ψ + ε := by
  have h1 : ∃ N₁, ∀ n ≥ N₁, M.bid n φ + M.bid n ψ < M.ask n χ + ε := by
    refine bidAsk_eventually_lt_add_of_portfolio_ge hW hLI
      (Finsupp.single φ (-1) + Finsupp.single ψ (-1) + Finsupp.single χ 1)
      (fun n => M.bid n φ + M.bid n ψ) (fun n => M.ask n χ) t ?_ hε hmem₁
    intro n hn w hw
    have ha := bidAskPortfolioProfit_add_ge M eval
      (Finsupp.single φ (-1) + Finsupp.single ψ (-1)) (Finsupp.single χ 1) w n
    have hb := bidAskPortfolioProfit_add_ge M eval
      (Finsupp.single φ (-1)) (Finsupp.single ψ (-1)) w n
    simp only [bidAskPortfolioProfit_single, bidAskTerm, zero_le_one, ↓reduceIte] at ha hb
    have hneg : ¬ (0 : R) ≤ -1 := by norm_num
    simp only [hneg, ↓reduceIte] at hb
    linarith [hsum n hn w hw]
  have h2 : ∃ N₂, ∀ n ≥ N₂, M.bid n χ < M.ask n φ + M.ask n ψ + ε := by
    refine bidAsk_eventually_lt_add_of_portfolio_ge hW hLI
      (Finsupp.single φ 1 + Finsupp.single ψ 1 + Finsupp.single χ (-1))
      (fun n => M.bid n χ) (fun n => M.ask n φ + M.ask n ψ) t ?_ hε hmem₂
    intro n hn w hw
    have ha := bidAskPortfolioProfit_add_ge M eval
      (Finsupp.single φ 1 + Finsupp.single ψ 1) (Finsupp.single χ (-1)) w n
    have hb := bidAskPortfolioProfit_add_ge M eval
      (Finsupp.single φ 1) (Finsupp.single ψ 1) w n
    simp only [bidAskPortfolioProfit_single, bidAskTerm, zero_le_one, ↓reduceIte] at ha hb
    have hneg : ¬ (0 : R) ≤ -1 := by norm_num
    simp only [hneg, ↓reduceIte] at ha
    linarith [hsum n hn w hw]
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  exact ⟨max N₁ N₂, fun n hn =>
    ⟨hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)⟩⟩

end WalleyCoherence

end BidAskNestingAndCoherence

/-! ## §2 Bid-Ask `Budgeter`, Superadditive `TradingFirm`, & `ℝ`-Free Existence over `ℚ` -/

section BidAskConstruction

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Bid-Ask MarketMaker Inexploitability**: If on every day `n`, `M` guarantees
`bidAskDayProfit M eval T w n ≤ (1/2)^(n+1)` on `W.atDay n`, then `bidAskWorldProfit < 1`
forever, so `T` cannot exploit `M`! -/
theorem bidAskMarketMaker_profit_lt_one {W : WorldStream World} {eval : World → Φ → R}
    {M : BidAskMarket Φ R} {T : Trader Φ R}
    (hMM : ∀ n, ∀ w ∈ W.atDay n, bidAskDayProfit M eval T w n ≤ ((1 / 2 : R)) ^ (n + 1))
    (N : ℕ) {w : World} (hw : w ∈ W.atDay N) :
    bidAskWorldProfit M eval T w N < 1 := by
  have hsum : bidAskWorldProfit M eval T w N ≤
      ∑ n ∈ Finset.range (N + 1), ((1 / 2 : R)) ^ (n + 1) := by
    unfold bidAskWorldProfit
    refine Finset.sum_le_sum fun n hn => ?_
    exact hMM n w (W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hw)
  rw [sum_half_pow_succ] at hsum
  have hpow : (0 : R) < ((1 / 2 : R)) ^ (N + 1) := pow_pos (by norm_num) _
  linarith

theorem bidAskMarketMaker_not_exploits {W : WorldStream World} {eval : World → Φ → R}
    {M : BidAskMarket Φ R} {T : Trader Φ R}
    (hMM : ∀ n, ∀ w ∈ W.atDay n, bidAskDayProfit M eval T w n ≤ ((1 / 2 : R)) ^ (n + 1)) :
    ¬ ExploitsBidAsk W eval M T := by
  intro ⟨_, hhi⟩
  obtain ⟨N, w, hw, hgt⟩ := hhi 1
  exact not_lt_of_ge (bidAskMarketMaker_profit_lt_one hMM N hw).le hgt

/-- Linear domination preserves bid-ask exploitation. -/
theorem exploitsBidAsk_of_linear_dom {W : WorldStream World} {eval : World → Φ → R}
    {M : BidAskMarket Φ R} {T S : Trader Φ R} {c₁ c₂ : R} (hc₁ : 0 < c₁)
    (hdom : ∀ N, ∀ w ∈ W.atDay N,
      c₁ * bidAskWorldProfit M eval T w N - c₂ ≤ bidAskWorldProfit M eval S w N)
    (hT : ExploitsBidAsk W eval M T) :
    ExploitsBidAsk W eval M S := by
  rcases hT with ⟨⟨B, hB⟩, hhi⟩
  constructor
  · refine ⟨c₁ * B + c₂, fun N w hw => ?_⟩
    have h1 := hdom N w hw
    have h2 : c₁ * (-B) ≤ c₁ * bidAskWorldProfit M eval T w N :=
      mul_le_mul_of_nonneg_left (hB N w hw) hc₁.le
    linarith
  · intro K
    obtain ⟨N, w, hw, hgt⟩ := hhi ((K + c₂) / c₁)
    refine ⟨N, w, hw, ?_⟩
    have h1 := hdom N w hw
    have h2 : K + c₂ < c₁ * bidAskWorldProfit M eval T w N := by
      have h := (div_lt_iff₀ hc₁).mp hgt
      linarith
    linarith

/-- Shifting preserves bid-ask exploitation when early days are bounded above on `W.atDay 0`. -/
theorem shiftTrader_exploitsBidAsk {W : WorldStream World} {eval : World → Φ → R}
    {M : BidAskMarket Φ R} {T : Trader Φ R} (k : ℕ) {C : R} (hC0 : 0 ≤ C)
    (hearly : ∀ i < k, ∀ w ∈ W.atDay 0, bidAskDayProfit M eval T w i ≤ C)
    (hT : ExploitsBidAsk W eval M T) :
    ExploitsBidAsk W eval M (shiftTrader k T) := by
  refine exploitsBidAsk_of_linear_dom (c₁ := 1) (c₂ := (k : R) * C) zero_lt_one ?_ hT
  intro N w hw
  have hw0 : w ∈ W.atDay 0 := W.anti (Nat.zero_le N) hw
  by_cases hk : k ≤ N
  · have hsub : bidAskWorldProfit M eval (shiftTrader k T) w N =
        bidAskWorldProfit M eval T w N -
          ∑ i ∈ Finset.range k, bidAskDayProfit M eval T w i := by
      unfold bidAskWorldProfit
      have hsplit : ∑ i ∈ Finset.range (N + 1), bidAskDayProfit M eval T w i =
          (∑ i ∈ Finset.range k, bidAskDayProfit M eval T w i) +
          ∑ i ∈ Finset.Ico k (N + 1), bidAskDayProfit M eval T w i :=
        (Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hk)).symm
      have hshift : ∑ i ∈ Finset.range (N + 1), bidAskDayProfit M eval (shiftTrader k T) w i =
          ∑ i ∈ Finset.Ico k (N + 1), bidAskDayProfit M eval T w i := by
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hk)]
        have hz : ∑ i ∈ Finset.range k, bidAskDayProfit M eval (shiftTrader k T) w i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hlt : i < k := Finset.mem_range.mp hi
          simp [bidAskDayProfit, shiftTrader, not_le.mpr hlt]
        rw [hz, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hki : k ≤ i := (Finset.mem_Ico.mp hi).1
        simp [bidAskDayProfit, shiftTrader, hki]
      rw [hshift, hsplit]
      ring
    rw [one_mul, hsub]
    have hsum : ∑ i ∈ Finset.range k, bidAskDayProfit M eval T w i ≤ (k : R) * C := by
      calc ∑ i ∈ Finset.range k, bidAskDayProfit M eval T w i
          ≤ ∑ _i ∈ Finset.range k, C :=
            Finset.sum_le_sum fun i hi => hearly i (Finset.mem_range.mp hi) w hw0
        _ = (k : R) * C := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  · have hlt : N < k := not_le.mp hk
    have hzero : bidAskWorldProfit M eval (shiftTrader k T) w N = 0 := by
      unfold bidAskWorldProfit
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt : i < k := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hlt
      simp [bidAskDayProfit, shiftTrader, not_le.mpr hi_lt]
    have hsum : bidAskWorldProfit M eval T w N ≤ (k : R) * C := by
      calc bidAskWorldProfit M eval T w N
          ≤ ∑ _i ∈ Finset.range (N + 1), C :=
            Finset.sum_le_sum fun i hi =>
              hearly i (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hlt) w hw0
        _ = ((N + 1 : ℕ) : R) * C := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (k : R) * C := by
            refine mul_le_mul_of_nonneg_right ?_ hC0
            exact_mod_cast (Nat.succ_le_of_lt hlt)
    rw [hzero, one_mul]
    linarith

/-- **Bid-Ask Budgeted Trader Specification**: exact bid-ask analog of `IsBudgeted`. -/
structure IsBidAskBudgeted (W : WorldStream World) (eval : World → Φ → R)
    (M : BidAskMarket Φ R) (b : R) (T B : Trader Φ R) : Prop where
  eq_of_gt : ∀ n, (∀ m ≤ n, ∀ w ∈ W.atDay m, -b < bidAskWorldProfit M eval T w m) → B n = T n
  bounded_below : ∀ N, ∀ w ∈ W.atDay N, -b ≤ bidAskWorldProfit M eval B w N

/-- If `T` exploits bid-ask market `M`, then some integer budget `b + 1` leaves `B b` identical to
`T` on all days and therefore also exploiting `M`. -/
theorem budgeted_exploitsBidAsk_of_exploitsBidAsk [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R} {M : BidAskMarket Φ R}
    {T : Trader Φ R} (B : ℕ → Trader Φ R)
    (hB : ∀ b : ℕ, IsBidAskBudgeted W eval M ((b + 1 : ℕ) : R) T (B b))
    (hT : ExploitsBidAsk W eval M T) :
    ∃ b : ℕ, ExploitsBidAsk W eval M (B b) := by
  rcases hT with ⟨⟨bound, hbound⟩, hhi⟩
  obtain ⟨b, hb⟩ := exists_nat_gt bound
  refine ⟨b, ?_⟩
  have heq : ∀ n, B b n = T n := by
    intro n
    apply (hB b).eq_of_gt n
    intro m _ w hw
    have h1 := hbound m w hw
    have h2 : bound < ((b + 1 : ℕ) : R) := by push_cast; linarith
    linarith
  have hprof_eq : ∀ w N, bidAskWorldProfit M eval (B b) w N = bidAskWorldProfit M eval T w N := by
    intro w N
    unfold bidAskWorldProfit
    refine Finset.sum_congr rfl fun n _ => by simp [bidAskDayProfit, heq n]
  refine ⟨⟨((b + 1 : ℕ) : R), (hB b).bounded_below⟩, fun K => ?_⟩
  obtain ⟨N, w, hw, hgt⟩ := hhi K
  exact ⟨N, w, hw, by rwa [hprof_eq]⟩

/-- **Superadditive Bid-Ask `TradingFirm` Day-Profit Lower Bound**:
Because `bidAskPortfolioProfit` is **superadditive** (`bidAskPortfolioProfit_add_ge`) and
positively homogeneous (`bidAskPortfolioProfit_smul`), the finite-cut `tradingFirmTrader` earns
**at least** the weighted sum of individual budgeted bid-ask day profits! -/
theorem bidAskTradingFirm_dayProfit_ge {eval : World → Φ → R}
    {M : BidAskMarket Φ R} (S : ℕ → Trader Φ R) (B : ℕ → ℕ → Trader Φ R) (C : ℕ → ℕ)
    (hcut : ∀ n, ∀ k ≤ n, ∀ b, C n < b → B k b n = S k n)
    (N : ℕ) (Mcut : ℕ) (hM : ∀ n ≤ N, C n ≤ Mcut) (w : World) (n : ℕ) (hn : n ≤ N) :
    ∑ k ∈ Finset.range (n + 1),
        ((∑ b ∈ Finset.range (Mcut + 1),
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
              bidAskDayProfit M eval (B k b) w n) +
          ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (Mcut + 1) *
            bidAskDayProfit M eval (S k) w n) ≤
      bidAskDayProfit M eval (tradingFirmTrader S B C) w n := by
  have hdp_sum : ∀ (s : Finset ℕ) (f : ℕ → Portfolio Φ R),
      ∑ i ∈ s, bidAskPortfolioProfit M eval (f i) w n ≤
        bidAskPortfolioProfit M eval (∑ i ∈ s, f i) w n := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (add_le_add le_rfl ih) (bidAskPortfolioProfit_add_ge M eval _ _ w n)
  have hpow_nn : ∀ m : ℕ, (0 : R) ≤ ((1 / 2 : R)) ^ m := fun m => pow_nonneg (by norm_num) m
  have hCM : C n ≤ Mcut := hM n hn
  have htail_identity :
      ∑ b ∈ Finset.Ico (C n + 1) (Mcut + 1), ((1 / 2 : R)) ^ (b + 1) +
        ((1 / 2 : R)) ^ (Mcut + 1) = ((1 / 2 : R)) ^ (C n + 1) := by
    have hsplit : ∑ b ∈ Finset.range (C n + 1), ((1 / 2 : R)) ^ (b + 1) +
        ∑ b ∈ Finset.Ico (C n + 1) (Mcut + 1), ((1 / 2 : R)) ^ (b + 1) =
        ∑ b ∈ Finset.range (Mcut + 1), ((1 / 2 : R)) ^ (b + 1) :=
      Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hCM 1)
    rw [sum_half_pow_succ (C n), sum_half_pow_succ Mcut] at hsplit
    linarith
  have hstep1 :
      ∑ k ∈ Finset.range (n + 1),
        ((∑ b ∈ Finset.range (C n + 1),
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
              bidAskDayProfit M eval (B k b) w n) +
          ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (C n + 1) *
            bidAskDayProfit M eval (S k) w n) ≤
      bidAskDayProfit M eval (tradingFirmTrader S B C) w n := by
    unfold bidAskDayProfit tradingFirmTrader
    refine le_trans ?_ (hdp_sum (Finset.range (n + 1)) _)
    refine Finset.sum_le_sum fun k _ => ?_
    refine le_trans ?_ (bidAskPortfolioProfit_add_ge M eval _ _ w n)
    refine add_le_add ?_ ?_
    · refine le_trans ?_ (hdp_sum (Finset.range (C n + 1)) _)
      refine Finset.sum_le_sum fun b _ => ?_
      rw [bidAskPortfolioProfit_smul M eval (mul_nonneg (hpow_nn _) (hpow_nn _))]
    · rw [bidAskPortfolioProfit_smul M eval (mul_nonneg (hpow_nn _) (hpow_nn _))]
  refine le_trans ?_ hstep1
  refine Finset.sum_le_sum fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hsplitM :
      ∑ b ∈ Finset.range (Mcut + 1),
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
          bidAskDayProfit M eval (B k b) w n =
      (∑ b ∈ Finset.range (C n + 1),
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
          bidAskDayProfit M eval (B k b) w n) +
      ∑ b ∈ Finset.Ico (C n + 1) (Mcut + 1),
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
          bidAskDayProfit M eval (S k) w n := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hCM 1)]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hgt : C n < b := (Finset.mem_Ico.mp hb).1
    rw [show bidAskDayProfit M eval (B k b) w n = bidAskDayProfit M eval (S k) w n by
      simp [bidAskDayProfit, hcut n k hkn b hgt]]
  have hfactor :
      (∑ b ∈ Finset.Ico (C n + 1) (Mcut + 1),
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
          bidAskDayProfit M eval (S k) w n) +
      ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (Mcut + 1) *
        bidAskDayProfit M eval (S k) w n =
      ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (C n + 1) *
        bidAskDayProfit M eval (S k) w n := by
    calc _ = ((1 / 2 : R)) ^ (k + 1) * bidAskDayProfit M eval (S k) w n *
              (∑ b ∈ Finset.Ico (C n + 1) (Mcut + 1), ((1 / 2 : R)) ^ (b + 1) +
                ((1 / 2 : R)) ^ (Mcut + 1)) := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun b _ => by ring
            · ring
      _ = ((1 / 2 : R)) ^ (k + 1) * bidAskDayProfit M eval (S k) w n *
            ((1 / 2 : R)) ^ (C n + 1) := by rw [htail_identity]
      _ = _ := by ring
  linarith

/-- **Superadditive Bid-Ask `TradingFirm` Dominance (`bidAskTradingFirm_dominance`)**:
If ANY enumerated trader `enum k` exploits bid-ask market `M`, then the finite-cut
`tradingFirmTrader` ALSO exploits `M`—powered directly by portfolio superadditivity! -/
theorem bidAskTradingFirm_dominance [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R} {M : BidAskMarket Φ R}
    (enum : ℕ → Trader Φ R) (B : ℕ → ℕ → Trader Φ R) (C : ℕ → ℕ)
    (hB : ∀ k b : ℕ,
      IsBidAskBudgeted W eval M ((b + 1 : ℕ) : R) (shiftTrader k (enum k)) (B k b))
    (hBzero : ∀ k b n, n < k → B k b n = 0)
    (hcut : ∀ n, ∀ k ≤ n, ∀ b, C n < b → B k b n = shiftTrader k (enum k) n)
    (htail_nonneg : ∀ k N Mcut, (∀ n ≤ N, C n ≤ Mcut) → k ≤ N → ∀ w ∈ W.atDay N,
      -((Mcut + 2 : ℕ) : R) ≤ bidAskWorldProfit M eval (shiftTrader k (enum k)) w N)
    {k₀ : ℕ} {D₀ : R} (hD₀ : 0 ≤ D₀)
    (hearly : ∀ i < k₀, ∀ w ∈ W.atDay 0, bidAskDayProfit M eval (enum k₀) w i ≤ D₀)
    (hexp : ExploitsBidAsk W eval M (enum k₀)) :
    ExploitsBidAsk W eval M (tradingFirmTrader (fun k => shiftTrader k (enum k)) B C) := by
  let S : ℕ → Trader Φ R := fun k => shiftTrader k (enum k)
  let TF : Trader Φ R := tradingFirmTrader S B C
  have hSk₀ : ExploitsBidAsk W eval M (S k₀) :=
    shiftTrader_exploitsBidAsk k₀ hD₀ hearly hexp
  obtain ⟨b₀, hBb₀⟩ := budgeted_exploitsBidAsk_of_exploitsBidAsk (B k₀) (hB k₀) hSk₀
  let w₀ : R := ((1 / 2 : R)) ^ (k₀ + 1) * ((1 / 2 : R)) ^ (b₀ + 1)
  have hw₀_pos : 0 < w₀ := mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  refine exploitsBidAsk_of_linear_dom (c₁ := w₀) (c₂ := 16) hw₀_pos ?_ hBb₀
  intro N w hw
  let Mcut : ℕ := max b₀ ((Finset.range (N + 1)).sup C)
  have hM_le : ∀ n ≤ N, C n ≤ Mcut := fun n hn =>
    le_trans (Finset.le_sup (f := C) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
      (le_max_right _ _)
  have hb₀_le : b₀ ≤ Mcut := le_max_left _ _
  have hpow_nn : ∀ m : ℕ, (0 : R) ≤ ((1 / 2 : R)) ^ m := fun m => pow_nonneg (by norm_num) m
  have hstep1 :
      ∑ n ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range (n + 1),
          ((∑ b ∈ Finset.range (Mcut + 1),
              ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
                bidAskDayProfit M eval (B k b) w n) +
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (Mcut + 1) *
              bidAskDayProfit M eval (S k) w n) ≤
      bidAskWorldProfit M eval TF w N := by
    unfold bidAskWorldProfit
    refine Finset.sum_le_sum fun n hn => ?_
    exact bidAskTradingFirm_dayProfit_ge S B C hcut N Mcut hM_le w n
      (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  -- Extend inner `k` sum from `range (n + 1)` to `range (N + 1)` (extra terms `k > n` are `0`)
  have hstep2 :
      ∑ n ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range (n + 1),
          ((∑ b ∈ Finset.range (Mcut + 1),
              ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
                bidAskDayProfit M eval (B k b) w n) +
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (Mcut + 1) *
              bidAskDayProfit M eval (S k) w n) =
      ∑ k ∈ Finset.range (N + 1),
        ((∑ b ∈ Finset.range (Mcut + 1),
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
              bidAskWorldProfit M eval (B k b) w N) +
          ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (Mcut + 1) *
            bidAskWorldProfit M eval (S k) w N) := by
    have hext : ∀ n ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range (n + 1),
          ((∑ b ∈ Finset.range (Mcut + 1),
              ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
                bidAskDayProfit M eval (B k b) w n) +
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (Mcut + 1) *
              bidAskDayProfit M eval (S k) w n) =
        ∑ k ∈ Finset.range (N + 1),
          ((∑ b ∈ Finset.range (Mcut + 1),
              ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
                bidAskDayProfit M eval (B k b) w n) +
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (Mcut + 1) *
              bidAskDayProfit M eval (S k) w n) := by
      intro n hn
      refine Finset.sum_subset
        (Finset.range_mono (Nat.add_le_add_right (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) 1))
        fun k _ hk_not => ?_
      have hnk : n < k := by rw [Finset.mem_range] at hk_not; omega
      have hSz : bidAskDayProfit M eval (S k) w n = 0 := by
        simp [bidAskDayProfit, S, shiftTrader, not_le.mpr hnk]
      have hBz : ∀ b, bidAskDayProfit M eval (B k b) w n = 0 := fun b => by
        simp [bidAskDayProfit, hBzero k b n hnk]
      simp [hSz, hBz]
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]; rfl
    · rw [← Finset.mul_sum]; rfl
  -- Bound the tail term and every `(k, b)` term from below!
  have hsum_succ_lt : ∀ m : ℕ,
      ∑ b ∈ Finset.range (m + 1), ((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1) < 2 := by
    intro m
    rw [sum_succ_mul_half_pow_succ m]
    have hpos : (0 : R) < ((m + 3 : ℕ) : R) * ((1 / 2 : R)) ^ (m + 1) :=
      mul_pos (by positivity) (pow_pos (by norm_num) _)
    linarith
  have htail_bound :
      -((4 : R)) ≤ ∑ k ∈ Finset.range (N + 1),
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (Mcut + 1) *
          bidAskWorldProfit M eval (S k) w N := by
    have hMcut_bound : ((Mcut + 2 : ℕ) : R) * ((1 / 2 : R)) ^ (Mcut + 1) ≤ 4 := by
      have hle : ((Mcut + 2 : ℕ) : R) * ((1 / 2 : R)) ^ (Mcut + 2) ≤
          ∑ b ∈ Finset.range (Mcut + 2), ((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1) := by
        have hmem : Mcut + 1 ∈ Finset.range (Mcut + 2) :=
          Finset.mem_range.mpr (Nat.lt_succ_self _)
        have hterm := Finset.single_le_sum
          (f := fun b => ((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1))
          (fun b _ => mul_nonneg (Nat.cast_nonneg _) (hpow_nn _)) hmem
        simpa [Nat.add_assoc] using hterm
      have hlt2 : ((Mcut + 2 : ℕ) : R) * ((1 / 2 : R)) ^ (Mcut + 2) < 2 :=
        lt_of_le_of_lt hle (hsum_succ_lt (Mcut + 1))
      have hpow2 : ((1 / 2 : R)) ^ (Mcut + 2) = ((1 / 2 : R)) ^ (Mcut + 1) * (1 / 2 : R) :=
        pow_succ _ _
      rw [hpow2] at hlt2
      linarith
    have hterm_ge : ∀ k ∈ Finset.range (N + 1),
        -(((1 / 2 : R)) ^ (k + 1) * 4) ≤
          ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (Mcut + 1) *
            bidAskWorldProfit M eval (S k) w N := by
      intro k hk
      have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have h1 := htail_nonneg k N Mcut hM_le hkN w hw
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hpow_nn (k + 1)) (hpow_nn (Mcut + 1)))
      have h3 : ((1 / 2 : R)) ^ (k + 1) *
          (((Mcut + 2 : ℕ) : R) * ((1 / 2 : R)) ^ (Mcut + 1)) ≤
          ((1 / 2 : R)) ^ (k + 1) * 4 :=
        mul_le_mul_of_nonneg_left hMcut_bound (hpow_nn (k + 1))
      linarith
    have hsum_ge : -(∑ k ∈ Finset.range (N + 1), ((1 / 2 : R)) ^ (k + 1) * 4) ≤
        ∑ k ∈ Finset.range (N + 1),
          ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (Mcut + 1) *
            bidAskWorldProfit M eval (S k) w N := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hterm_ge
    have hsum_le4 : ∑ k ∈ Finset.range (N + 1), ((1 / 2 : R)) ^ (k + 1) * 4 ≤ 4 := by
      rw [← Finset.sum_mul, sum_half_pow_succ]
      have hpos : (0 : R) < ((1 / 2 : R)) ^ (N + 1) := pow_pos (by norm_num) _
      linarith
    linarith
  have hmain_ge : ∀ k ∈ Finset.range (N + 1), ∀ b ∈ Finset.range (Mcut + 1),
      -(((1 / 2 : R)) ^ (k + 1) * (((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1))) ≤
        ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
          bidAskWorldProfit M eval (B k b) w N := by
    intro k _ b _
    have hb := (hB k b).bounded_below N w hw
    have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg (hpow_nn (k + 1)) (hpow_nn (b + 1)))
    linarith
  have hall_bound :
      ∑ k ∈ Finset.range (N + 1),
        ∑ b ∈ Finset.range (Mcut + 1),
          ((1 / 2 : R)) ^ (k + 1) * (((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1)) ≤ 2 := by
    calc ∑ k ∈ Finset.range (N + 1),
          ∑ b ∈ Finset.range (Mcut + 1),
            ((1 / 2 : R)) ^ (k + 1) * (((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1))
        = (∑ k ∈ Finset.range (N + 1), ((1 / 2 : R)) ^ (k + 1)) *
          (∑ b ∈ Finset.range (Mcut + 1), ((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
      _ ≤ 1 * 2 := by
          refine mul_le_mul ?_ (le_of_lt (hsum_succ_lt Mcut))
            (Finset.sum_nonneg fun b _ => mul_nonneg (Nat.cast_nonneg _) (hpow_nn _)) zero_le_one
          rw [sum_half_pow_succ]
          have hpos : (0 : R) < ((1 / 2 : R)) ^ (N + 1) := pow_pos (by norm_num) _
          linarith
      _ = 2 := one_mul 2
  -- Extract the `(k₀, b₀)` term (if `k₀ ≤ N`; otherwise `B k₀ b₀` has `0` profit through day `N`)
  have hmain_dom :
      w₀ * bidAskWorldProfit M eval (B k₀ b₀) w N - 4 ≤
        ∑ k ∈ Finset.range (N + 1),
          ∑ b ∈ Finset.range (Mcut + 1),
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
              bidAskWorldProfit M eval (B k b) w N := by
    by_cases hk₀ : k₀ ≤ N
    · have hk₀_mem : k₀ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀)
      have hb₀_mem : b₀ ∈ Finset.range (Mcut + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hb₀_le)
      have hterm_ge : ∀ k ∈ Finset.range (N + 1), ∀ b ∈ Finset.range (Mcut + 1),
          (if k = k₀ ∧ b = b₀ then w₀ * bidAskWorldProfit M eval (B k₀ b₀) w N
           else -(((1 / 2 : R)) ^ (k + 1) * (((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1)))) ≤
          ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
            bidAskWorldProfit M eval (B k b) w N := by
        intro k hk b hb
        split_ifs with hkb
        · rcases hkb with ⟨rfl, rfl⟩; exact le_rfl
        · exact hmain_ge k hk b hb
      have hsum_le := Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun b hb =>
        hterm_ge k hk b hb
      have hsplit_ite :
          ∑ k ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (Mcut + 1),
            (if k = k₀ ∧ b = b₀ then w₀ * bidAskWorldProfit M eval (B k₀ b₀) w N
             else -(((1 / 2 : R)) ^ (k + 1) * (((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1)))) =
          w₀ * bidAskWorldProfit M eval (B k₀ b₀) w N -
            (∑ k ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (Mcut + 1),
              ((1 / 2 : R)) ^ (k + 1) * (((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1))) +
            ((1 / 2 : R)) ^ (k₀ + 1) * (((b₀ + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b₀ + 1)) := by
        have hinner : ∀ k ∈ Finset.range (N + 1),
            ∑ b ∈ Finset.range (Mcut + 1),
              (if k = k₀ ∧ b = b₀ then w₀ * bidAskWorldProfit M eval (B k₀ b₀) w N
               else -(((1 / 2 : R)) ^ (k + 1) * (((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1)))) =
            -(∑ b ∈ Finset.range (Mcut + 1),
                ((1 / 2 : R)) ^ (k + 1) * (((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1))) +
              if k = k₀ then
                w₀ * bidAskWorldProfit M eval (B k₀ b₀) w N +
                  ((1 / 2 : R)) ^ (k₀ + 1) * (((b₀ + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b₀ + 1))
              else 0 := by
          intro k _
          by_cases hkk : k = k₀
          · subst k
            simp only [↓reduceIte]
            rw [← Finset.add_sum_erase _ _ hb₀_mem, ← Finset.add_sum_erase _ _ hb₀_mem]
            simp only [and_self, true_and, ↓reduceIte]
            have herase :
                ∑ b ∈ (Finset.range (Mcut + 1)).erase b₀,
                  (if b = b₀ then w₀ * bidAskWorldProfit M eval (B k₀ b₀) w N
                   else -(((1 / 2 : R)) ^ (k₀ + 1) *
                     (((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1)))) =
                -(∑ b ∈ (Finset.range (Mcut + 1)).erase b₀,
                  ((1 / 2 : R)) ^ (k₀ + 1) * (((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1))) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun b hb => ?_
              have hne : b ≠ b₀ := Finset.ne_of_mem_erase hb
              simp [hne]
            rw [herase]; ring
          · simp only [hkk, ↓reduceIte, add_zero]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b _ => by simp
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.sum_ite_eq' _ k₀]
        simp only [hk₀_mem, ↓reduceIte]
        ring
      have hterm_nn : (0 : R) ≤
          ((1 / 2 : R)) ^ (k₀ + 1) * (((b₀ + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b₀ + 1)) :=
        mul_nonneg (hpow_nn _) (mul_nonneg (Nat.cast_nonneg _) (hpow_nn _))
      linarith
    · have hlt : N < k₀ := not_le.mp hk₀
      have hBz : bidAskWorldProfit M eval (B k₀ b₀) w N = 0 := by
        unfold bidAskWorldProfit
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_lt : i < k₀ := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hlt
        simp [bidAskDayProfit, hBzero k₀ b₀ i hi_lt]
      rw [hBz, mul_zero]
      have hsum_ge :
          -(∑ k ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (Mcut + 1),
              ((1 / 2 : R)) ^ (k + 1) * (((b + 1 : ℕ) : R) * ((1 / 2 : R)) ^ (b + 1))) ≤
          ∑ k ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (Mcut + 1),
            ((1 / 2 : R)) ^ (k + 1) * ((1 / 2 : R)) ^ (b + 1) *
              bidAskWorldProfit M eval (B k b) w N := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun b hb => hmain_ge k hk b hb
      linarith
  rw [hstep2, Finset.sum_add_distrib] at hstep1
  linarith

/-- **Bid-Ask LIA Main Theorem (`bidAsk_lia_is_logical_inductor`)**:
If bid-ask market `M` caps the day-`n` bid-ask profit of `tradingFirmTrader` at `≤ (1/2)^(n+1)`
on `W.atDay n`, then `M` is a **Bid-Ask Logical Inductor** against the entire trader class `𝒯`! -/
theorem bidAsk_lia_is_logical_inductor [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R} {𝒯 : Set (Trader Φ R)}
    {M : BidAskMarket Φ R}
    (enum : ℕ → Trader Φ R) (hcover : ∀ T ∈ 𝒯, ∃ k, enum k = T)
    (B : ℕ → ℕ → Trader Φ R) (C : ℕ → ℕ)
    (hB : ∀ k b : ℕ,
      IsBidAskBudgeted W eval M ((b + 1 : ℕ) : R) (shiftTrader k (enum k)) (B k b))
    (hBzero : ∀ k b n, n < k → B k b n = 0)
    (hcut : ∀ n, ∀ k ≤ n, ∀ b, C n < b → B k b n = shiftTrader k (enum k) n)
    (htail_nonneg : ∀ k N Mcut, (∀ n ≤ N, C n ≤ Mcut) → k ≤ N → ∀ w ∈ W.atDay N,
      -((Mcut + 2 : ℕ) : R) ≤ bidAskWorldProfit M eval (shiftTrader k (enum k)) w N)
    (hearly : ∀ k, ∃ D : R, 0 ≤ D ∧
      ∀ i < k, ∀ w ∈ W.atDay 0, bidAskDayProfit M eval (enum k) w i ≤ D)
    (hMM : ∀ n, ∀ w ∈ W.atDay n,
      bidAskDayProfit M eval (tradingFirmTrader (fun k => shiftTrader k (enum k)) B C) w n ≤
        ((1 / 2 : R)) ^ (n + 1)) :
    IsBidAskLogicalInductor W eval 𝒯 M := by
  intro T hT hexp
  obtain ⟨k₀, rfl⟩ := hcover T hT
  obtain ⟨D₀, hD₀, hD⟩ := hearly k₀
  have hTF := bidAskTradingFirm_dominance enum B C hB hBzero hcut htail_nonneg hD₀ hD hexp
  exact bidAskMarketMaker_not_exploits hMM hTF

end BidAskConstruction

section BidAskSpernerExistence

variable {Φ World : Type*}

/-- Construct a `[0, 1]`-clamped bid price from mid-price `m` and half-spread `s / 2`. -/
def bidOfMid (s m : Φ → ℚ) : Φ → ℚ := fun φ => max 0 (m φ - s φ / 2)

/-- Construct a `[0, 1]`-clamped ask price from mid-price `m` and half-spread `s / 2`. -/
def askOfMid (s m : Φ → ℚ) : Φ → ℚ := fun φ => min 1 (m φ + s φ / 2)

theorem bidOfMid_le_mid {s m : Φ → ℚ} (hs : ∀ φ, 0 ≤ s φ) (hm : ∀ φ, 0 ≤ m φ ∧ m φ ≤ 1) (φ : Φ) :
    0 ≤ bidOfMid s m φ ∧ bidOfMid s m φ ≤ m φ ∧ bidOfMid s m φ ≤ 1 := by
  unfold bidOfMid
  have h1 : 0 ≤ max (0 : ℚ) (m φ - s φ / 2) := le_max_left _ _
  have h2 : max (0 : ℚ) (m φ - s φ / 2) ≤ m φ := max_le (hm φ).1 (by linarith [hs φ])
  exact ⟨h1, h2, le_trans h2 (hm φ).2⟩

theorem mid_le_askOfMid {s m : Φ → ℚ} (hs : ∀ φ, 0 ≤ s φ) (hm : ∀ φ, 0 ≤ m φ ∧ m φ ≤ 1) (φ : Φ) :
    0 ≤ askOfMid s m φ ∧ m φ ≤ askOfMid s m φ ∧ askOfMid s m φ ≤ 1 := by
  unfold askOfMid
  have h1 : m φ ≤ min (1 : ℚ) (m φ + s φ / 2) := le_min (hm φ).2 (by linarith [hs φ])
  have h2 : min (1 : ℚ) (m φ + s φ / 2) ≤ 1 := min_le_left _ _
  exact ⟨le_trans (hm φ).1 h1, h1, h2⟩

theorem abs_bidOfMid_sub_le (s m₁ m₂ : Φ → ℚ) (φ : Φ) :
    |bidOfMid s m₁ φ - bidOfMid s m₂ φ| ≤ |m₁ φ - m₂ φ| := by
  unfold bidOfMid
  calc |max (0 : ℚ) (m₁ φ - s φ / 2) - max 0 (m₂ φ - s φ / 2)|
      ≤ max |(0 : ℚ) - 0| |(m₁ φ - s φ / 2) - (m₂ φ - s φ / 2)| :=
        abs_max_sub_max_le 0 _ 0 _
    _ = |m₁ φ - m₂ φ| := by
        have h : (m₁ φ - s φ / 2) - (m₂ φ - s φ / 2) = m₁ φ - m₂ φ := by ring
        rw [h, sub_self, abs_zero, max_eq_right (abs_nonneg (m₁ φ - m₂ φ))]

theorem abs_askOfMid_sub_le (s m₁ m₂ : Φ → ℚ) (φ : Φ) :
    |askOfMid s m₁ φ - askOfMid s m₂ φ| ≤ |m₁ φ - m₂ φ| := by
  unfold askOfMid
  calc |min (1 : ℚ) (m₁ φ + s φ / 2) - min 1 (m₂ φ + s φ / 2)|
      ≤ max |(1 : ℚ) - 1| |(m₁ φ + s φ / 2) - (m₂ φ + s φ / 2)| :=
        abs_min_sub_min_le 1 _ 1 _
    _ = |m₁ φ - m₂ φ| := by
        have h : (m₁ φ + s φ / 2) - (m₂ φ + s φ / 2) = m₁ φ - m₂ φ := by ring
        rw [h, sub_self, abs_zero, max_eq_right (abs_nonneg (m₁ φ - m₂ φ))]

/-- **Direct Sperner Bid-Ask `MarketMaker` Day Theorem (`exists_bidAsk_marketMaker_day`)**:
Given ANY prescribed non-negative spread target `s : Φ → ℚ` (`0 ≤ s φ`) and ANY portfolio map
`F(bid, ask)` supported on finite `S : Finset Φ` that is bounded and `L`-Lipschitz in BOTH
`bid` and `ask` on `[0, 1]`, there exists a `[0, 1]`-valued mid-price `m` inducing a
`[0, 1]`-valued `BidAskMarket` `M` (`bid = bidOfMid s m`, `ask = askOfMid s m`) with
`bidAskPortfolioProfit M eval (F (M.bid n) (M.ask n)) w n ≤ ε` across ALL `[0, 1]`-valued
worlds `w`! -/
theorem exists_bidAsk_marketMaker_day (eval : World → Φ → ℚ) (S : Finset Φ)
    (s : Φ → ℚ) (hs : ∀ φ, 0 ≤ s φ)
    (F : (Φ → ℚ) → (Φ → ℚ) → Portfolio Φ ℚ) (B L : ℚ) (hL_nn : 0 ≤ L)
    (hsupp : ∀ b a : Φ → ℚ, (∀ φ, 0 ≤ b φ ∧ b φ ≤ 1) → (∀ φ, 0 ≤ a φ ∧ a φ ≤ 1) →
      (F b a).support ⊆ S)
    (hB : ∀ b a : Φ → ℚ, (∀ φ, 0 ≤ b φ ∧ b φ ≤ 1) → (∀ φ, 0 ≤ a φ ∧ a φ ≤ 1) →
      ∀ φ ∈ S, |F b a φ| ≤ B)
    (hL : ∀ b₁ a₁ b₂ a₂ : Φ → ℚ,
      (∀ φ, 0 ≤ b₁ φ ∧ b₁ φ ≤ 1) → (∀ φ, 0 ≤ a₁ φ ∧ a₁ φ ≤ 1) →
      (∀ φ, 0 ≤ b₂ φ ∧ b₂ φ ≤ 1) → (∀ φ, 0 ≤ a₂ φ ∧ a₂ φ ≤ 1) →
      ∀ δ : ℚ, 0 ≤ δ →
      (∀ φ ∈ S, |b₁ φ - b₂ φ| ≤ δ) → (∀ φ ∈ S, |a₁ φ - a₂ φ| ≤ δ) →
      ∀ φ ∈ S, |F b₁ a₁ φ - F b₂ a₂ φ| ≤ L * δ)
    (ε : ℚ) (hε : 0 < ε) (n : ℕ) :
    ∃ M : BidAskMarket Φ ℚ,
      (∃ m : Φ → ℚ, (∀ φ, 0 ≤ m φ ∧ m φ ≤ 1) ∧
        (∀ d φ, M.bid d φ = bidOfMid s m φ ∧ M.ask d φ = askOfMid s m φ)) ∧
      (∀ d φ, 0 ≤ M.bid d φ ∧ M.ask d φ ≤ 1) ∧
      ∀ w : World, (∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) →
        bidAskPortfolioProfit M eval (F (M.bid n) (M.ask n)) w n ≤ ε := by
  let Fmid : (Φ → ℚ) → Portfolio Φ ℚ := fun m => F (bidOfMid s m) (askOfMid s m)
  have hmid_supp : ∀ m : Φ → ℚ, (∀ φ, 0 ≤ m φ ∧ m φ ≤ 1) → (Fmid m).support ⊆ S := fun m hm =>
    hsupp _ _ (fun φ => ⟨(bidOfMid_le_mid hs hm φ).1, (bidOfMid_le_mid hs hm φ).2.2⟩)
      (fun φ => ⟨(mid_le_askOfMid hs hm φ).1, (mid_le_askOfMid hs hm φ).2.2⟩)
  have hmid_B : ∀ m : Φ → ℚ, (∀ φ, 0 ≤ m φ ∧ m φ ≤ 1) → ∀ φ ∈ S, |Fmid m φ| ≤ B := fun m hm =>
    hB _ _ (fun φ => ⟨(bidOfMid_le_mid hs hm φ).1, (bidOfMid_le_mid hs hm φ).2.2⟩)
      (fun φ => ⟨(mid_le_askOfMid hs hm φ).1, (mid_le_askOfMid hs hm φ).2.2⟩)
  have hmid_L : ∀ m₁ m₂ : Φ → ℚ,
      (∀ φ, 0 ≤ m₁ φ ∧ m₁ φ ≤ 1) → (∀ φ, 0 ≤ m₂ φ ∧ m₂ φ ≤ 1) →
      ∀ δ : ℚ, 0 ≤ δ → (∀ φ ∈ S, |m₁ φ - m₂ φ| ≤ δ) →
      ∀ φ ∈ S, |Fmid m₁ φ - Fmid m₂ φ| ≤ L * δ := by
    intro m₁ m₂ hm₁ hm₂ δ hδ hclose φ hφ
    refine hL _ _ _ _
      (fun ψ => ⟨(bidOfMid_le_mid hs hm₁ ψ).1, (bidOfMid_le_mid hs hm₁ ψ).2.2⟩)
      (fun ψ => ⟨(mid_le_askOfMid hs hm₁ ψ).1, (mid_le_askOfMid hs hm₁ ψ).2.2⟩)
      (fun ψ => ⟨(bidOfMid_le_mid hs hm₂ ψ).1, (bidOfMid_le_mid hs hm₂ ψ).2.2⟩)
      (fun ψ => ⟨(mid_le_askOfMid hs hm₂ ψ).1, (mid_le_askOfMid hs hm₂ ψ).2.2⟩)
      δ hδ
      (fun ψ hψ => le_trans (abs_bidOfMid_sub_le s m₁ m₂ ψ) (hclose ψ hψ))
      (fun ψ hψ => le_trans (abs_askOfMid_sub_le s m₁ m₂ ψ) (hclose ψ hψ))
      φ hφ
  obtain ⟨m, hm, hprof⟩ :=
    exists_marketMaker_day eval S Fmid B L hL_nn hmid_supp hmid_B hmid_L ε hε n
  let M : BidAskMarket Φ ℚ :=
    { bid := fun _ => bidOfMid s m
      ask := fun _ => askOfMid s m
      bid_le_ask := fun _ φ =>
        le_trans (bidOfMid_le_mid hs hm φ).2.1 (mid_le_askOfMid hs hm φ).2.1 }
  refine ⟨M, ⟨m, hm, fun _ _ => ⟨rfl, rfl⟩⟩,
    fun _ φ => ⟨(bidOfMid_le_mid hs hm φ).1, (mid_le_askOfMid hs hm φ).2.2⟩, fun w hw => ?_⟩
  have hnest : Nested (BidAskMarket.ofSharp (fun _ => m)) M := fun _ φ =>
    ⟨(bidOfMid_le_mid hs hm φ).2.1, (mid_le_askOfMid hs hm φ).2.1⟩
  calc bidAskPortfolioProfit M eval (F (M.bid n) (M.ask n)) w n
      ≤ bidAskPortfolioProfit (BidAskMarket.ofSharp (fun _ => m)) eval (Fmid m) w n :=
        bidAskPortfolioProfit_le_of_nested hnest eval (Fmid m) w n
    _ = portfolioProfit (fun _ => m) eval (Fmid m) w n :=
        bidAskPortfolioProfit_ofSharp (fun _ => m) eval (Fmid m) w n
    _ ≤ ε := hprof w hw

/-- **Flagship `ℝ`-Free Bid-Ask `LIA` Existence with Prescribed Spreads over `ℚ`**:
For ANY `FiniteProjectionStream W eval` with `[0, 1]`-valued worlds, ANY `EfficiencyClass Φ ℚ`,
and ANY non-negative lower/upper spread schedules `δ_low, δ_high : ℕ → Φ → ℚ`, there exists a
`[0, 1]`-valued sharp center `P` and `[0, 1]`-valued `BidAskMarket` `M` (`bid = max 0 (P - δ_low)`,
`ask = min 1 (P + δ_high)`) such that `M` is a **Bid-Ask Logical Inductor** against
`E.toTraderClass P`! -/
theorem bidAsk_lia_exists_with_spread {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval)
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (E : EfficiencyClass Φ ℚ)
    (δ_low δ_high : ℕ → Φ → ℚ)
    (hlow : ∀ n φ, 0 ≤ δ_low n φ) (hhigh : ∀ n φ, 0 ≤ δ_high n φ) :
    ∃ (P : Market Φ ℚ) (M : BidAskMarket Φ ℚ),
      (∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) ∧
      (∀ d φ, M.bid d φ = max 0 (P d φ - δ_low d φ) ∧
              M.ask d φ = min 1 (P d φ + δ_high d φ)) ∧
      (∀ d φ, 0 ≤ M.bid d φ ∧ M.ask d φ ≤ 1) ∧
      IsBidAskLogicalInductor W eval (E.toTraderClass P) M := by
  obtain ⟨P, hP01, hLI⟩ := lia_exists_over_rat FP hW0 E
  let M : BidAskMarket Φ ℚ :=
    { bid := fun d φ => max 0 (P d φ - δ_low d φ)
      ask := fun d φ => min 1 (P d φ + δ_high d φ)
      bid_le_ask := fun d φ => by
        have hb : max (0 : ℚ) (P d φ - δ_low d φ) ≤ P d φ :=
          max_le (hP01 d φ).1 (by linarith [hlow d φ])
        have ha : P d φ ≤ min (1 : ℚ) (P d φ + δ_high d φ) :=
          le_min (hP01 d φ).2 (by linarith [hhigh d φ])
        exact le_trans hb ha }
  refine ⟨P, M, hP01, fun _ _ => ⟨rfl, rfl⟩,
    fun d φ => ⟨le_max_left _ _, min_le_left _ _⟩, ?_⟩
  refine isBidAskLI_of_sharp_selector (P := P) (fun d φ => ?_) hLI
  exact ⟨max_le (hP01 d φ).1 (by linarith [hlow d φ]),
    le_min (hP01 d φ).2 (by linarith [hhigh d φ])⟩

/-- **Strict Generalization / Non-Collapsing Spread Existence**:
On ANY finite-world `[0, 1]`-valued `WorldStream W`, the exact day-`n` Walley credal envelope
`bid n φ = min_{w ∈ W_n} eval w φ`, `ask n φ = max_{w ∈ W_n} eval w φ`:
1. Is a `[0, 1]`-valued **Bid-Ask Logical Inductor against `Set.univ`** (ALL traders!),
2. **Collapses sharply** (`bid n φ = ask n φ = v`) on every claim settled to `v` on `W.atDay n`, AND
3. **Preserves persistent spread** `ask n φ₀ - bid n φ₀ ≥ Δ` forever on any undecided claim `φ₀`
   whose plausible values span at least `Δ` in `W.limit`! -/
theorem bidAsk_lia_nontrivial_spread_exists [Finite World]
    {W : WorldStream World} (hne : ∀ n, (W.atDay n).Nonempty)
    {eval : World → Φ → ℚ}
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    ∃ M : BidAskMarket Φ ℚ,
      (∀ n φ, 0 ≤ M.bid n φ ∧ M.ask n φ ≤ 1) ∧
      IsBidAskLogicalInductor W eval Set.univ M ∧
      (∀ n φ v, (∀ w ∈ W.atDay n, eval w φ = v) → M.bid n φ = v ∧ M.ask n φ = v) ∧
      (∀ φ₀ w₀ w₁ Δ, w₀ ∈ W.limit → w₁ ∈ W.limit →
        Δ ≤ eval w₁ φ₀ - eval w₀ φ₀ → ∀ n, Δ ≤ M.ask n φ₀ - M.bid n φ₀) := by
  classical
  have : Fintype World := Fintype.ofFinite World
  let S (n : ℕ) : Finset World := Finset.univ.filter (fun w : World => w ∈ W.atDay n)
  have hSne : ∀ n, (S n).Nonempty := fun n => by
    obtain ⟨w, hw⟩ := hne n
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  let M : BidAskMarket Φ ℚ :=
    { bid := fun n φ => (S n).inf' (hSne n) (fun w => eval w φ)
      ask := fun n φ => (S n).sup' (hSne n) (fun w => eval w φ)
      bid_le_ask := fun n φ => by
        obtain ⟨w, hw⟩ := hSne n
        exact le_trans (Finset.inf'_le (fun u => eval u φ) hw)
          (Finset.le_sup' (fun u => eval u φ) hw) }
  have henv : ∀ n, ∀ w ∈ W.atDay n, ∀ φ, M.bid n φ ≤ eval w φ ∧ eval w φ ≤ M.ask n φ := by
    intro n w hw φ
    have hmem : w ∈ S n := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
    exact ⟨Finset.inf'_le (fun u => eval u φ) hmem, Finset.le_sup' (fun u => eval u φ) hmem⟩
  refine ⟨M, ?_, walley_envelope_isBidAskLI henv, ?_, ?_⟩
  · intro n φ
    constructor
    · rw [Finset.le_inf'_iff]
      intro w hw
      exact (hW0 w (W.anti (Nat.zero_le n) (Finset.mem_filter.mp hw).2) φ).1
    · rw [Finset.sup'_le_iff]
      intro w hw
      exact (hW0 w (W.anti (Nat.zero_le n) (Finset.mem_filter.mp hw).2) φ).2
  · intro n φ v hsettle
    obtain ⟨w, hw⟩ := hne n
    have hmem : w ∈ S n := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
    constructor
    · apply le_antisymm
      · rw [← hsettle w hw]; exact Finset.inf'_le (fun u => eval u φ) hmem
      · rw [Finset.le_inf'_iff]
        intro u hu; rw [hsettle u (Finset.mem_filter.mp hu).2]
    · apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro u hu; rw [hsettle u (Finset.mem_filter.mp hu).2]
      · rw [← hsettle w hw]; exact Finset.le_sup' (fun u => eval u φ) hmem
  · intro φ₀ w₀ w₁ Δ hw₀ hw₁ hgap n
    have h0 := (henv n w₀ (W.limit_subset n hw₀) φ₀).1
    have h1 := (henv n w₁ (W.limit_subset n hw₁) φ₀).2
    linarith

end BidAskSpernerExistence

/-! ## §3 Conditional Previsions: Ratio Coherence & Walley GBR vs. Kosoy `infraUpdate` -/

section ConditionalPrevisions

section RatioCoherence

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- **Bid-Ask Conditional Lower Ratio Coherence (`bidAsk_conditional_ratio_lower`)**:
For a Boolean event `E` (`eval w E ∈ {0, 1}`) and conjunction claim `φE` (`eval w φE = E · φ`),
if conditionally on `E = 1` we have `l ≤ eval w φ` (`0 ≤ l`), then any Bid-Ask Logical Inductor
must eventually satisfy `l * M.bid n E < M.ask n φE + ε`! -/
theorem bidAsk_conditional_ratio_lower
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (E φ φE : Φ) {l : R} (hl : 0 ≤ l) (t : ℕ)
    (hE : ∀ n ≥ t, ∀ w ∈ W.atDay n, eval w E = 0 ∨ eval w E = 1)
    (hconj : ∀ n ≥ t, ∀ w ∈ W.atDay n, eval w φE = eval w E * eval w φ)
    (hcond : ∀ n ≥ t, ∀ w ∈ W.atDay n, eval w E = 1 → l ≤ eval w φ)
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader t
      (scaledTrader (fun n => ctsIndGt (ε / 2) (l * M.bid n E) (M.ask n φE + ε / 2))
        (Finsupp.single φE 1 + Finsupp.single E (-l))) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, l * M.bid n E < M.ask n φE + ε := by
  refine bidAsk_eventually_lt_add_of_portfolio_ge hW hLI
    (Finsupp.single φE 1 + Finsupp.single E (-l))
    (fun n => l * M.bid n E) (fun n => M.ask n φE) t ?_ hε hmem
  intro n hn w hw
  have hadd := bidAskPortfolioProfit_add_ge M eval
    (Finsupp.single φE 1) (Finsupp.single E (-l)) w n
  simp only [bidAskPortfolioProfit_single] at hadd
  have hterm1 : bidAskTerm M eval w n φE 1 = eval w φE - M.ask n φE := by
    simp [bidAskTerm]
  have hterm2 : bidAskTerm M eval w n E (-l) = l * M.bid n E - l * eval w E := by
    unfold bidAskTerm
    rcases eq_or_lt_of_le hl with rfl | hl_pos
    · simp
    · have hneg : ¬ (0 : R) ≤ -l := by linarith
      simp only [hneg, ↓reduceIte]; ring
  rw [hterm1, hterm2] at hadd
  have hge0 : l * eval w E ≤ eval w φE := by
    rw [hconj n hn w hw]
    rcases hE n hn w hw with h0 | h1
    · simp [h0]
    · rw [h1, mul_one, one_mul]; exact hcond n hn w hw h1
  linarith

/-- **Bid-Ask Conditional Upper Ratio Coherence (`bidAsk_conditional_ratio_upper`)**:
For a Boolean event `E` and conjunction claim `φE` (`eval w φE = E · φ`), if conditionally on
`E = 1` we have `eval w φ ≤ u` (`0 ≤ u`), then any Bid-Ask Logical Inductor must eventually
satisfy `M.bid n φE < u * M.ask n E + ε`! -/
theorem bidAsk_conditional_ratio_upper
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (E φ φE : Φ) {u : R} (hu : 0 ≤ u) (t : ℕ)
    (hE : ∀ n ≥ t, ∀ w ∈ W.atDay n, eval w E = 0 ∨ eval w E = 1)
    (hconj : ∀ n ≥ t, ∀ w ∈ W.atDay n, eval w φE = eval w E * eval w φ)
    (hcond : ∀ n ≥ t, ∀ w ∈ W.atDay n, eval w E = 1 → eval w φ ≤ u)
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader t
      (scaledTrader (fun n => ctsIndGt (ε / 2) (M.bid n φE) (u * M.ask n E + ε / 2))
        (Finsupp.single E u + Finsupp.single φE (-1))) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, M.bid n φE < u * M.ask n E + ε := by
  refine bidAsk_eventually_lt_add_of_portfolio_ge hW hLI
    (Finsupp.single E u + Finsupp.single φE (-1))
    (fun n => M.bid n φE) (fun n => u * M.ask n E) t ?_ hε hmem
  intro n hn w hw
  have hadd := bidAskPortfolioProfit_add_ge M eval
    (Finsupp.single E u) (Finsupp.single φE (-1)) w n
  simp only [bidAskPortfolioProfit_single] at hadd
  have hterm1 : bidAskTerm M eval w n E u = u * (eval w E - M.ask n E) := by
    simp [bidAskTerm, hu]
  have hterm2 : bidAskTerm M eval w n φE (-1) = M.bid n φE - eval w φE := by
    unfold bidAskTerm
    have hneg : ¬ (0 : R) ≤ -1 := by norm_num
    simp only [hneg, ↓reduceIte]; ring
  rw [hterm1, hterm2] at hadd
  have hle0 : eval w φE ≤ u * eval w E := by
    rw [hconj n hn w hw]
    rcases hE n hn w hw with h0 | h1
    · simp [h0]
    · rw [h1, mul_one, one_mul]; exact hcond n hn w hw h1
  linarith

end RatioCoherence

section WalleyGBRVsInfraUpdate

variable {E : Type} [Fintype E]

/-- Walley's contingent gamble `1_S · (f - μ)`: pays `f e - μ` when `S e` holds and `0` outside. -/
def gbrGamble (S : E → Prop) [DecidablePred S] (f : E → ℚ) (μ : ℚ) : E → ℚ :=
  fun e => if S e then f e - μ else 0

/-- **Walley's Generalized Bayes Rule (GBR) Exact Characterization (`walley_gbr_iff_credalBayes`)**:
For ANY crisp `InfraDist Θ` (`∀ i, (Θ.val i).IsCrisp`) whose measures all assign positive mass to
event `S`, the Walley GBR acceptability criterion `0 ≤ Θ.eval (1_S · (f - μ))` holds **if and only
if** `μ ≤ (Θ.credalBayesUpdate S hpos).eval f`! -/
theorem walley_gbr_iff_credalBayes (Θ : InfraDist E)
    (hcrisp : ∀ i, (Θ.val i).IsCrisp)
    (S : E → Prop) [DecidablePred S]
    (hpos : ∀ i, 0 < ∑ e : E, if S e then (Θ.val i).m e else 0)
    (f : E → ℚ) (μ : ℚ) :
    0 ≤ Θ.eval (gbrGamble S f μ) ↔ μ ≤ (Θ.credalBayesUpdate S hpos).eval f := by
  unfold InfraDist.eval
  rw [le_finMin_iff, le_finMin_iff]
  refine forall_congr' fun i => ?_
  have hb : (Θ.val i).b = 0 := hcrisp i
  let massS : ℚ := ∑ e : E, if S e then (Θ.val i).m e else 0
  have hmass_pos : 0 < massS := hpos i
  have hmass_ne : massS ≠ 0 := ne_of_gt hmass_pos
  have hlhs : (Θ.val i).eval (gbrGamble S f μ) =
      (∑ e : E, if S e then (Θ.val i).m e * f e else 0) - μ * massS := by
    unfold AMeasure.eval gbrGamble
    rw [hb, add_zero]
    have hterm : ∀ e : E, (Θ.val i).m e * (if S e then f e - μ else 0) =
        (if S e then (Θ.val i).m e * f e else 0) -
          μ * (if S e then (Θ.val i).m e else 0) := by
      intro e; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have hrhs : ((Θ.credalBayesUpdate S hpos).val i).eval f =
      (∑ e : E, if S e then (Θ.val i).m e * f e else 0) / massS := by
    unfold InfraDist.credalBayesUpdate AMeasure.eval
    dsimp only
    rw [add_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [hlhs, hrhs]
  constructor
  · intro h
    rw [le_div_iff₀ hmass_pos]
    linarith
  · intro h
    have h1 := (le_div_iff₀ hmass_pos).mp h
    linarith

/-- **Walley GBR vs. Kosoy `infraUpdate` Dynamic-Consistency Separation**:
Even on a crisp 3-world probability `InfraDist` (`CoinWorld`), Walley's Generalized Bayes Rule
(`gbrGamble` zero-crossing, equivalent to `credalBayesUpdate`) **strictly reverses** ex-ante
preferences (`gbr_g < gbr_f` while `Θ.eval f < Θ.eval g`), whereas Kosoy's `infraUpdate` preserves
the **exact** ex-ante strict preference! -/
theorem walley_gbr_violates_dc_vs_infraUpdate :
    ∃ (Θ : InfraDist CoinWorld) (_hcrisp : ∀ i, (Θ.val i).IsCrisp)
      (_hpos : ∀ i, 0 < ∑ e : CoinWorld, if isHeads e then (Θ.val i).m e else 0)
      (f g : CoinWorld → ℚ),
      (∀ e, ¬ isHeads e → f e = 0 ∧ g e = 0) ∧
      -- Ex-ante preference: `g` strictly beats `f`
      Θ.eval f < Θ.eval g ∧
      -- Walley GBR conditional lower previsions REVERSE the preference!
      (∃ μ_f μ_g : ℚ,
        (∀ μ, 0 ≤ Θ.eval (gbrGamble isHeads f μ) ↔ μ ≤ μ_f) ∧
        (∀ μ, 0 ≤ Θ.eval (gbrGamble isHeads g μ) ↔ μ ≤ μ_g) ∧
        μ_g < μ_f) ∧
      -- Kosoy `infraUpdate` PRESERVES the exact ex-ante preference for every `Z > 0`!
      (∀ (Z : ℚ) (hZ : 0 < Z),
        (Θ.infraUpdate isHeads (fun _ => 0) Z hZ).eval f <
        (Θ.infraUpdate isHeads (fun _ => 0) Z hZ).eval g) := by
  have hcrisp : ∀ i : Bool, (coinCredal.val i).IsCrisp := fun i => (coinCredal_isProb i).2
  have hpos : ∀ i : Bool,
      0 < ∑ e : CoinWorld, if isHeads e then (coinCredal.val i).m e else 0 :=
    coinCredal_heads_pos
  obtain ⟨hA, hB, hcbA, hcbB, _, _⟩ := credal_bayes_reverses_preference
  have hAB : coinCredal.eval (betA 0) < coinCredal.eval (betB 0) := by linarith
  have hcb_rev :
      (coinCredal.credalBayesUpdate isHeads hpos).eval (betB 0) <
        (coinCredal.credalBayesUpdate isHeads hpos).eval (betA 0) := by linarith
  refine ⟨coinCredal, hcrisp, hpos, betA 0, betB 0, ?_, hAB, ?_, ?_⟩
  · intro e he
    cases e
    · exact absurd (by simp [isHeads]) he
    · exact absurd (by simp [isHeads]) he
    · exact ⟨rfl, rfl⟩
  · refine ⟨(coinCredal.credalBayesUpdate isHeads hpos).eval (betA 0),
      (coinCredal.credalBayesUpdate isHeads hpos).eval (betB 0),
      fun μ => walley_gbr_iff_credalBayes coinCredal hcrisp isHeads hpos (betA 0) μ,
      fun μ => walley_gbr_iff_credalBayes coinCredal hcrisp isHeads hpos (betB 0) μ,
      hcb_rev⟩
  · intro Z hZ
    exact ((coinCredal.infraUpdate_dynamic_consistency isHeads (fun _ => 0) (betA 0) (betB 0)
      (fun e he => by cases e <;> simp_all [isHeads, betA])
      (fun e he => by cases e <;> simp_all [isHeads, betB]) Z hZ).2).mp hAB

end WalleyGBRVsInfraUpdate

end ConditionalPrevisions

/-! ## §4 Bid-Ask Preemptive Learning, Introspection, Knightian Liar, Self-Trust, & Calibration -/

section BidAskProperties

variable {Φ World R : Type*}

/-! ### §4.1 Bid-Ask Preemptive Learning -/

section BidAskPreemptive

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- State of the bid-ask lower-preemptive trader:
* `none`: flat, waiting for a day `n` with `M.ask n (φ n) ≤ a` to buy `+1` share of `φ n`.
* `some k`: holding `+1` share of `φ k`, waiting for a day `m > k` with `b ≤ M.bid m (φ k)`. -/
def baPreemptStateLo (M : BidAskMarket Φ R) (φ : ℕ → Φ) (a b : R) : ℕ → Option ℕ
  | 0 => none
  | n + 1 =>
    match baPreemptStateLo M φ a b n with
    | none => if M.ask n (φ n) ≤ a then some n else none
    | some k => if b ≤ M.bid n (φ k) then none else some k

/-- Completed round-trips through day `N` for `baPreemptTraderLo`. -/
def baPreemptTripsLo (M : BidAskMarket Φ R) (φ : ℕ → Φ) (a b : R) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    baPreemptTripsLo M φ a b n +
      match baPreemptStateLo M φ a b (n + 1) with
      | some k => if b ≤ M.bid (n + 1) (φ k) then 1 else 0
      | none => 0

/-- Diagonal buy-at-ask / sell-at-bid trader for Bid-Ask Preemptive Learning (lower half). -/
noncomputable def baPreemptTraderLo (M : BidAskMarket Φ R) (φ : ℕ → Φ) (a b : R) : Trader Φ R :=
  fun n =>
    match baPreemptStateLo M φ a b n with
    | none => if M.ask n (φ n) ≤ a then Finsupp.single (φ n) 1 else 0
    | some k => if b ≤ M.bid n (φ k) then Finsupp.single (φ k) (-1) else 0

/-- Exact round-trip profit invariant for `baPreemptTraderLo`:
settled profit crosses the bid-ask spread in the favorable direction `M.bid m - M.ask n ≥ b - a`! -/
theorem baPreemptLo_invariant (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (a b : R) (w : World) (N : ℕ) :
    (baPreemptTripsLo M φ a b N : R) * (b - a) +
        (match baPreemptStateLo M φ a b (N + 1) with
          | some k => eval w (φ k) - a
          | none => 0) ≤
      bidAskWorldProfit M eval (baPreemptTraderLo M φ a b) w N := by
  induction N with
  | zero =>
    unfold bidAskWorldProfit
    rw [Finset.sum_range_one]
    simp only [baPreemptTripsLo, baPreemptStateLo, Nat.cast_zero, zero_mul, zero_add,
      bidAskDayProfit, baPreemptTraderLo]
    split_ifs with h
    · rw [bidAskPortfolioProfit_single]
      simp only [bidAskTerm, zero_le_one, ↓reduceIte, one_mul]
      linarith
    · simp
  | succ N ih =>
    unfold bidAskWorldProfit at ih ⊢
    rw [Finset.sum_range_succ]
    have htrips : (baPreemptTripsLo M φ a b (N + 1) : R) =
        (baPreemptTripsLo M φ a b N : R) +
          match baPreemptStateLo M φ a b (N + 1) with
          | some k => if b ≤ M.bid (N + 1) (φ k) then 1 else 0
          | none => 0 := by
      cases hst : baPreemptStateLo M φ a b (N + 1) <;> simp [baPreemptTripsLo, hst]
    have hnext : baPreemptStateLo M φ a b (N + 2) =
        match baPreemptStateLo M φ a b (N + 1) with
        | none => if M.ask (N + 1) (φ (N + 1)) ≤ a then some (N + 1) else none
        | some k => if b ≤ M.bid (N + 1) (φ k) then none else some k := rfl
    have hstep :
        (match baPreemptStateLo M φ a b (N + 1) with
          | some k => if b ≤ M.bid (N + 1) (φ k) then (1 : R) else 0
          | none => 0) * (b - a) +
        (match baPreemptStateLo M φ a b (N + 2) with
          | some k => eval w (φ k) - a
          | none => 0) -
        (match baPreemptStateLo M φ a b (N + 1) with
          | some k => eval w (φ k) - a
          | none => 0) ≤
        bidAskDayProfit M eval (baPreemptTraderLo M φ a b) w (N + 1) := by
      rw [hnext]
      unfold bidAskDayProfit baPreemptTraderLo
      cases hst : baPreemptStateLo M φ a b (N + 1) with
      | none =>
        by_cases hbuy : M.ask (N + 1) (φ (N + 1)) ≤ a
        · simp only [hbuy, ↓reduceIte, zero_mul, zero_add, sub_zero, bidAskPortfolioProfit_single,
            bidAskTerm, zero_le_one, one_mul]
          linarith
        · simp [hbuy]
      | some k =>
        by_cases hsell : b ≤ M.bid (N + 1) (φ k)
        · simp only [hsell, ↓reduceIte, one_mul, bidAskPortfolioProfit_single]
          unfold bidAskTerm
          have hneg : ¬ (0 : R) ≤ -1 := by norm_num
          simp only [hneg, ↓reduceIte]
          linarith
        · simp [hsell]
    rw [htrips]
    linarith

/-- State of the dual upper-preemptive trader: sells `-1` at `b ≤ M.bid n (φ n)`, buys back `+1`
at `M.ask m (φ k) ≤ a`. -/
def baPreemptStateHi (M : BidAskMarket Φ R) (φ : ℕ → Φ) (a b : R) : ℕ → Option ℕ
  | 0 => none
  | n + 1 =>
    match baPreemptStateHi M φ a b n with
    | none => if b ≤ M.bid n (φ n) then some n else none
    | some k => if M.ask n (φ k) ≤ a then none else some k

def baPreemptTripsHi (M : BidAskMarket Φ R) (φ : ℕ → Φ) (a b : R) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    baPreemptTripsHi M φ a b n +
      match baPreemptStateHi M φ a b (n + 1) with
      | some k => if M.ask (n + 1) (φ k) ≤ a then 1 else 0
      | none => 0

noncomputable def baPreemptTraderHi (M : BidAskMarket Φ R) (φ : ℕ → Φ) (a b : R) : Trader Φ R :=
  fun n =>
    match baPreemptStateHi M φ a b n with
    | none => if b ≤ M.bid n (φ n) then Finsupp.single (φ n) (-1) else 0
    | some k => if M.ask n (φ k) ≤ a then Finsupp.single (φ k) 1 else 0

theorem baPreemptHi_invariant (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (a b : R) (w : World) (N : ℕ) :
    (baPreemptTripsHi M φ a b N : R) * (b - a) +
        (match baPreemptStateHi M φ a b (N + 1) with
          | some k => b - eval w (φ k)
          | none => 0) ≤
      bidAskWorldProfit M eval (baPreemptTraderHi M φ a b) w N := by
  induction N with
  | zero =>
    unfold bidAskWorldProfit
    rw [Finset.sum_range_one]
    simp only [baPreemptTripsHi, baPreemptStateHi, Nat.cast_zero, zero_mul, zero_add,
      bidAskDayProfit, baPreemptTraderHi]
    split_ifs with h
    · rw [bidAskPortfolioProfit_single]
      unfold bidAskTerm
      have hneg : ¬ (0 : R) ≤ -1 := by norm_num
      simp only [hneg, ↓reduceIte]
      linarith
    · simp
  | succ N ih =>
    unfold bidAskWorldProfit at ih ⊢
    rw [Finset.sum_range_succ]
    have htrips : (baPreemptTripsHi M φ a b (N + 1) : R) =
        (baPreemptTripsHi M φ a b N : R) +
          match baPreemptStateHi M φ a b (N + 1) with
          | some k => if M.ask (N + 1) (φ k) ≤ a then 1 else 0
          | none => 0 := by
      cases hst : baPreemptStateHi M φ a b (N + 1) <;> simp [baPreemptTripsHi, hst]
    have hnext : baPreemptStateHi M φ a b (N + 2) =
        match baPreemptStateHi M φ a b (N + 1) with
        | none => if b ≤ M.bid (N + 1) (φ (N + 1)) then some (N + 1) else none
        | some k => if M.ask (N + 1) (φ k) ≤ a then none else some k := rfl
    have hstep :
        (match baPreemptStateHi M φ a b (N + 1) with
          | some k => if M.ask (N + 1) (φ k) ≤ a then (1 : R) else 0
          | none => 0) * (b - a) +
        (match baPreemptStateHi M φ a b (N + 2) with
          | some k => b - eval w (φ k)
          | none => 0) -
        (match baPreemptStateHi M φ a b (N + 1) with
          | some k => b - eval w (φ k)
          | none => 0) ≤
        bidAskDayProfit M eval (baPreemptTraderHi M φ a b) w (N + 1) := by
      rw [hnext]
      unfold bidAskDayProfit baPreemptTraderHi
      cases hst : baPreemptStateHi M φ a b (N + 1) with
      | none =>
        by_cases hsell : b ≤ M.bid (N + 1) (φ (N + 1))
        · simp only [hsell, ↓reduceIte, zero_mul, zero_add, sub_zero, bidAskPortfolioProfit_single]
          unfold bidAskTerm
          have hneg : ¬ (0 : R) ≤ -1 := by norm_num
          simp only [hneg, ↓reduceIte]
          linarith
        · simp [hsell]
      | some k =>
        by_cases hbuy : M.ask (N + 1) (φ k) ≤ a
        · simp only [hbuy, ↓reduceIte, one_mul, bidAskPortfolioProfit_single, bidAskTerm,
            zero_le_one]
          linarith
        · simp [hbuy]
    rw [htrips]
    linarith

/-- **Bid-Ask Preemptive Learning (Lower Half)**:
If every `φ n` eventually achieves a future **bid** `≥ b` (`∃ m > n, b ≤ M.bid m (φ n)`), then
for every `a < b`, eventually `a < M.ask n (φ n)` (future bids pull up present asks)! -/
theorem bidAsk_preemptive_learning_lower [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (φ : ℕ → Φ) {a b L : R} (hab : a < b)
    (hlo : ∀ k, ∀ w ∈ W.atDay 0, L ≤ eval w (φ k))
    (hfut : ∀ n, ∃ m > n, b ≤ M.bid m (φ n))
    (hmem : baPreemptTraderLo M φ a b ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, a < M.ask n (φ n) := by
  by_contra hnot
  push Not at hnot
  have hba : 0 < b - a := sub_pos.mpr hab
  have htrips_mono : ∀ m n, m ≤ n →
      baPreemptTripsLo M φ a b m ≤ baPreemptTripsLo M φ a b n := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step n _ ih => exact le_trans ih (Nat.le_add_right _ _)
  have hstep_trip : ∀ N : ℕ, ∃ N' > N,
      baPreemptTripsLo M φ a b N + 1 ≤ baPreemptTripsLo M φ a b N' := by
    intro N
    have hnone : ∃ n₀ ≥ N, baPreemptStateLo M φ a b n₀ = none := by
      cases hst : baPreemptStateLo M φ a b N with
      | none => exact ⟨N, le_rfl, hst⟩
      | some k =>
        have hno_close : ∀ n k, baPreemptStateLo M φ a b n = some k →
            ∀ j, k < j → j < n → ¬ b ≤ M.bid j (φ k) := by
          intro n
          induction n with
          | zero => intro k h; simp [baPreemptStateLo] at h
          | succ n ih =>
            intro k h j hkj hjn
            dsimp only [baPreemptStateLo] at h
            cases hst' : baPreemptStateLo M φ a b n with
            | none =>
              rw [hst'] at h
              by_cases hbuy : M.ask n (φ n) ≤ a
              · simp only [hbuy, ↓reduceIte] at h
                injection h with hk; omega
              · simp only [hbuy, ↓reduceIte] at h; cases h
            | some k' =>
              rw [hst'] at h
              by_cases hsell : b ≤ M.bid n (φ k')
              · simp only [hsell, ↓reduceIte] at h; cases h
              · simp only [hsell, ↓reduceIte] at h
                injection h with hk
                subst k'
                by_cases hjn' : j = n
                · subst hjn'; exact hsell
                · exact ih k hst' j hkj (by omega)
        obtain ⟨m, hkm, hbm⟩ := hfut k
        have hNm : N ≤ m := by
          by_contra hlt
          exact hno_close N k hst m hkm (not_le.mp hlt) hbm
        have hex : ∃ r, N ≤ r ∧ r ≤ m ∧ baPreemptStateLo M φ a b (r + 1) = none := by
          by_contra hno
          have hstay : ∀ d, d ≤ m - N → baPreemptStateLo M φ a b (N + d) = some k := by
            intro d
            induction d with
            | zero => intro _; simpa using hst
            | succ d ih =>
              intro hd
              have hprev := ih (by omega)
              rw [Nat.add_succ]
              dsimp only [baPreemptStateLo]
              rw [hprev]
              by_cases hs : b ≤ M.bid (N + d) (φ k)
              · exfalso
                refine hno ⟨N + d, by omega, by omega, ?_⟩
                dsimp only [baPreemptStateLo]
                rw [hprev]; simp only [hs, ↓reduceIte]
              · simp only [hs, ↓reduceIte]
          have hatm : baPreemptStateLo M φ a b m = some k := by
            have h := hstay (m - N) le_rfl
            rwa [Nat.add_sub_of_le hNm] at h
          refine hno ⟨m, hNm, le_rfl, ?_⟩
          dsimp only [baPreemptStateLo]
          rw [hatm]; simp only [hbm, ↓reduceIte]
        obtain ⟨r, hNr, _, hnone_r⟩ := hex
        exact ⟨r + 1, by omega, hnone_r⟩
    obtain ⟨n₀, hNn₀, hst₀⟩ := hnone
    obtain ⟨n₁, hn₀n₁, hbuy₁⟩ := hnot n₀
    have hex_buy : ∃ p, n₀ ≤ p ∧ p ≤ n₁ ∧
        baPreemptStateLo M φ a b p = none ∧ M.ask p (φ p) ≤ a := by
      by_contra hno
      have hstay : ∀ d, d ≤ n₁ - n₀ → baPreemptStateLo M φ a b (n₀ + d) = none := by
        intro d
        induction d with
        | zero => intro _; simpa using hst₀
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hnb : ¬ M.ask (n₀ + d) (φ (n₀ + d)) ≤ a := fun hbuy =>
            hno ⟨n₀ + d, by omega, by omega, hprev, hbuy⟩
          rw [Nat.add_succ]
          dsimp only [baPreemptStateLo]
          rw [hprev]; simp only [hnb, ↓reduceIte]
      have hat : baPreemptStateLo M φ a b n₁ = none := by
        have h := hstay (n₁ - n₀) le_rfl
        rwa [Nat.add_sub_of_le hn₀n₁] at h
      exact hno ⟨n₁, hn₀n₁, le_rfl, hat, hbuy₁⟩
    obtain ⟨p, hn₀p, _, hstp, hbuyp⟩ := hex_buy
    have hst_p1 : baPreemptStateLo M φ a b (p + 1) = some p := by
      dsimp only [baPreemptStateLo]
      rw [hstp]; simp only [hbuyp, ↓reduceIte]
    obtain ⟨m, hpm, hbm⟩ := hfut p
    have hex_sell : ∃ q, p + 1 ≤ q ∧ q ≤ m ∧
        baPreemptStateLo M φ a b q = some p ∧ b ≤ M.bid q (φ p) := by
      by_contra hno
      have hstay : ∀ d, d ≤ m - (p + 1) → baPreemptStateLo M φ a b (p + 1 + d) = some p := by
        intro d
        induction d with
        | zero => intro _; simpa using hst_p1
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hns : ¬ b ≤ M.bid (p + 1 + d) (φ p) := fun hsell =>
            hno ⟨p + 1 + d, by omega, by omega, hprev, hsell⟩
          rw [Nat.add_succ]
          dsimp only [baPreemptStateLo]
          rw [hprev]; simp only [hns, ↓reduceIte]
      have hatm : baPreemptStateLo M φ a b m = some p := by
        have h := hstay (m - (p + 1)) le_rfl
        rwa [Nat.add_sub_of_le (Nat.succ_le_of_lt hpm)] at h
      exact hno ⟨m, Nat.succ_le_of_lt hpm, le_rfl, hatm, hbm⟩
    obtain ⟨q, hpq, _, hstq, hsellq⟩ := hex_sell
    refine ⟨q, by omega, ?_⟩
    have hq_succ : q = (q - 1) + 1 := by omega
    have hN_le : N ≤ q - 1 := by omega
    have hmono := htrips_mono N (q - 1) hN_le
    have hinc : baPreemptTripsLo M φ a b q = baPreemptTripsLo M φ a b (q - 1) + 1 := by
      conv_lhs => rw [hq_succ]
      dsimp only [baPreemptTripsLo]
      rw [← hq_succ, hstq]; simp only [hsellq, ↓reduceIte]
    omega
  have htrips_unb : ∀ t : ℕ, ∃ N : ℕ, t ≤ baPreemptTripsLo M φ a b N := by
    intro t
    induction t with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ t ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨N', _, hN'⟩ := hstep_trip N
      exact ⟨N', by omega⟩
  apply hLI (baPreemptTraderLo M φ a b) hmem
  constructor
  · refine ⟨max 0 (a - L), fun N w hw => ?_⟩
    have hinv := baPreemptLo_invariant M eval φ a b w N
    have htrip_nn : (0 : R) ≤ (baPreemptTripsLo M φ a b N : R) * (b - a) :=
      mul_nonneg (Nat.cast_nonneg _) hba.le
    have hw0 : w ∈ W.atDay 0 := W.anti (Nat.zero_le N) hw
    cases hst : baPreemptStateLo M φ a b (N + 1) with
    | none =>
      rw [hst] at hinv
      linarith [le_max_left (0 : R) (a - L)]
    | some k =>
      rw [hst] at hinv
      have hk := hlo k w hw0
      linarith [le_max_right (0 : R) (a - L)]
  · rcases hW with ⟨w₀, hw₀⟩
    intro K
    obtain ⟨t, ht⟩ := Archimedean.arch (K + max 0 (a - L)) hba
    obtain ⟨N, hN⟩ := htrips_unb (t + 1)
    refine ⟨N, w₀, W.limit_subset N hw₀, ?_⟩
    have hinv := baPreemptLo_invariant M eval φ a b w₀ N
    have ht_le : ((t + 1 : ℕ) : R) * (b - a) ≤ (baPreemptTripsLo M φ a b N : R) * (b - a) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hba.le
    have hK : K + max 0 (a - L) ≤ (t : R) * (b - a) := by simpa [nsmul_eq_mul] using ht
    have hw0 : w₀ ∈ W.atDay 0 := W.limit_subset 0 hw₀
    push_cast at ht_le
    cases hst : baPreemptStateLo M φ a b (N + 1) with
    | none =>
      rw [hst] at hinv
      linarith [le_max_left (0 : R) (a - L)]
    | some k =>
      rw [hst] at hinv
      have hk := hlo k w₀ hw0
      linarith [le_max_right (0 : R) (a - L)]

/-- **Bid-Ask Preemptive Learning (Upper Half)**:
If every `φ n` eventually achieves a future **ask** `≤ a` (`∃ m > n, M.ask m (φ n) ≤ a`), then
for every `a < b`, eventually `M.bid n (φ n) < b` (future asks pull down present bids)! -/
theorem bidAsk_preemptive_learning_upper [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (φ : ℕ → Φ) {a b U : R} (hab : a < b)
    (hhi : ∀ k, ∀ w ∈ W.atDay 0, eval w (φ k) ≤ U)
    (hfut : ∀ n, ∃ m > n, M.ask m (φ n) ≤ a)
    (hmem : baPreemptTraderHi M φ a b ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, M.bid n (φ n) < b := by
  by_contra hnot
  push Not at hnot
  have hba : 0 < b - a := sub_pos.mpr hab
  have htrips_mono : ∀ m n, m ≤ n →
      baPreemptTripsHi M φ a b m ≤ baPreemptTripsHi M φ a b n := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step n _ ih => exact le_trans ih (Nat.le_add_right _ _)
  have hstep_trip : ∀ N : ℕ, ∃ N' > N,
      baPreemptTripsHi M φ a b N + 1 ≤ baPreemptTripsHi M φ a b N' := by
    intro N
    have hnone : ∃ n₀ ≥ N, baPreemptStateHi M φ a b n₀ = none := by
      cases hst : baPreemptStateHi M φ a b N with
      | none => exact ⟨N, le_rfl, hst⟩
      | some k =>
        have hno_close : ∀ n k, baPreemptStateHi M φ a b n = some k →
            ∀ j, k < j → j < n → ¬ M.ask j (φ k) ≤ a := by
          intro n
          induction n with
          | zero => intro k h; simp [baPreemptStateHi] at h
          | succ n ih =>
            intro k h j hkj hjn
            dsimp only [baPreemptStateHi] at h
            cases hst' : baPreemptStateHi M φ a b n with
            | none =>
              rw [hst'] at h
              by_cases hs : b ≤ M.bid n (φ n)
              · simp only [hs, ↓reduceIte] at h
                injection h with hk; omega
              · simp only [hs, ↓reduceIte] at h; cases h
            | some k' =>
              rw [hst'] at h
              by_cases hb : M.ask n (φ k') ≤ a
              · simp only [hb, ↓reduceIte] at h; cases h
              · simp only [hb, ↓reduceIte] at h
                injection h with hk
                subst k'
                by_cases hjn' : j = n
                · subst hjn'; exact hb
                · exact ih k hst' j hkj (by omega)
        obtain ⟨m, hkm, hbm⟩ := hfut k
        have hNm : N ≤ m := by
          by_contra hlt
          exact hno_close N k hst m hkm (not_le.mp hlt) hbm
        have hex : ∃ r, N ≤ r ∧ r ≤ m ∧ baPreemptStateHi M φ a b (r + 1) = none := by
          by_contra hno
          have hstay : ∀ d, d ≤ m - N → baPreemptStateHi M φ a b (N + d) = some k := by
            intro d
            induction d with
            | zero => intro _; simpa using hst
            | succ d ih =>
              intro hd
              have hprev := ih (by omega)
              rw [Nat.add_succ]
              dsimp only [baPreemptStateHi]
              rw [hprev]
              by_cases hs : M.ask (N + d) (φ k) ≤ a
              · exfalso
                refine hno ⟨N + d, by omega, by omega, ?_⟩
                dsimp only [baPreemptStateHi]
                rw [hprev]; simp only [hs, ↓reduceIte]
              · simp only [hs, ↓reduceIte]
          have hatm : baPreemptStateHi M φ a b m = some k := by
            have h := hstay (m - N) le_rfl
            rwa [Nat.add_sub_of_le hNm] at h
          refine hno ⟨m, hNm, le_rfl, ?_⟩
          dsimp only [baPreemptStateHi]
          rw [hatm]; simp only [hbm, ↓reduceIte]
        obtain ⟨r, hNr, _, hnone_r⟩ := hex
        exact ⟨r + 1, by omega, hnone_r⟩
    obtain ⟨n₀, hNn₀, hst₀⟩ := hnone
    obtain ⟨n₁, hn₀n₁, hsell₁⟩ := hnot n₀
    have hex_sell : ∃ p, n₀ ≤ p ∧ p ≤ n₁ ∧
        baPreemptStateHi M φ a b p = none ∧ b ≤ M.bid p (φ p) := by
      by_contra hno
      have hstay : ∀ d, d ≤ n₁ - n₀ → baPreemptStateHi M φ a b (n₀ + d) = none := by
        intro d
        induction d with
        | zero => intro _; simpa using hst₀
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hns : ¬ b ≤ M.bid (n₀ + d) (φ (n₀ + d)) := fun hsell =>
            hno ⟨n₀ + d, by omega, by omega, hprev, hsell⟩
          rw [Nat.add_succ]
          dsimp only [baPreemptStateHi]
          rw [hprev]; simp only [hns, ↓reduceIte]
      have hat : baPreemptStateHi M φ a b n₁ = none := by
        have h := hstay (n₁ - n₀) le_rfl
        rwa [Nat.add_sub_of_le hn₀n₁] at h
      exact hno ⟨n₁, hn₀n₁, le_rfl, hat, hsell₁⟩
    obtain ⟨p, hn₀p, _, hstp, hsellp⟩ := hex_sell
    have hst_p1 : baPreemptStateHi M φ a b (p + 1) = some p := by
      dsimp only [baPreemptStateHi]
      rw [hstp]; simp only [hsellp, ↓reduceIte]
    obtain ⟨m, hpm, hbm⟩ := hfut p
    have hex_buy : ∃ q, p + 1 ≤ q ∧ q ≤ m ∧
        baPreemptStateHi M φ a b q = some p ∧ M.ask q (φ p) ≤ a := by
      by_contra hno
      have hstay : ∀ d, d ≤ m - (p + 1) → baPreemptStateHi M φ a b (p + 1 + d) = some p := by
        intro d
        induction d with
        | zero => intro _; simpa using hst_p1
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hnb : ¬ M.ask (p + 1 + d) (φ p) ≤ a := fun hbuy =>
            hno ⟨p + 1 + d, by omega, by omega, hprev, hbuy⟩
          rw [Nat.add_succ]
          dsimp only [baPreemptStateHi]
          rw [hprev]; simp only [hnb, ↓reduceIte]
      have hatm : baPreemptStateHi M φ a b m = some p := by
        have h := hstay (m - (p + 1)) le_rfl
        rwa [Nat.add_sub_of_le (Nat.succ_le_of_lt hpm)] at h
      exact hno ⟨m, Nat.succ_le_of_lt hpm, le_rfl, hatm, hbm⟩
    obtain ⟨q, hpq, _, hstq, hbuyq⟩ := hex_buy
    refine ⟨q, by omega, ?_⟩
    have hq_succ : q = (q - 1) + 1 := by omega
    have hN_le : N ≤ q - 1 := by omega
    have hmono := htrips_mono N (q - 1) hN_le
    have hinc : baPreemptTripsHi M φ a b q = baPreemptTripsHi M φ a b (q - 1) + 1 := by
      conv_lhs => rw [hq_succ]
      dsimp only [baPreemptTripsHi]
      rw [← hq_succ, hstq]; simp only [hbuyq, ↓reduceIte]
    omega
  have htrips_unb : ∀ t : ℕ, ∃ N : ℕ, t ≤ baPreemptTripsHi M φ a b N := by
    intro t
    induction t with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ t ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨N', _, hN'⟩ := hstep_trip N
      exact ⟨N', by omega⟩
  apply hLI (baPreemptTraderHi M φ a b) hmem
  constructor
  · refine ⟨max 0 (U - b), fun N w hw => ?_⟩
    have hinv := baPreemptHi_invariant M eval φ a b w N
    have htrip_nn : (0 : R) ≤ (baPreemptTripsHi M φ a b N : R) * (b - a) :=
      mul_nonneg (Nat.cast_nonneg _) hba.le
    have hw0 : w ∈ W.atDay 0 := W.anti (Nat.zero_le N) hw
    cases hst : baPreemptStateHi M φ a b (N + 1) with
    | none =>
      rw [hst] at hinv
      linarith [le_max_left (0 : R) (U - b)]
    | some k =>
      rw [hst] at hinv
      have hk := hhi k w hw0
      linarith [le_max_right (0 : R) (U - b)]
  · rcases hW with ⟨w₀, hw₀⟩
    intro K
    obtain ⟨t, ht⟩ := Archimedean.arch (K + max 0 (U - b)) hba
    obtain ⟨N, hN⟩ := htrips_unb (t + 1)
    refine ⟨N, w₀, W.limit_subset N hw₀, ?_⟩
    have hinv := baPreemptHi_invariant M eval φ a b w₀ N
    have ht_le : ((t + 1 : ℕ) : R) * (b - a) ≤ (baPreemptTripsHi M φ a b N : R) * (b - a) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hba.le
    have hK : K + max 0 (U - b) ≤ (t : R) * (b - a) := by simpa [nsmul_eq_mul] using ht
    have hw0 : w₀ ∈ W.atDay 0 := W.limit_subset 0 hw₀
    push_cast at ht_le
    cases hst : baPreemptStateHi M φ a b (N + 1) with
    | none =>
      rw [hst] at hinv
      linarith [le_max_left (0 : R) (U - b)]
    | some k =>
      rw [hst] at hinv
      have hk := hhi k w₀ hw0
      linarith [le_max_right (0 : R) (U - b)]

end BidAskPreemptive

/-! ### §4.2 Bid-Ask Introspection & Knightian Liar Escape -/

section BidAskIntrospection

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- **Bid-Ask Introspection (Upper Prevision on True Self-Report)**:
If `φ n` reports a day-`n` predicate `cond n` about the market `M` (`cond n → eval w (φ n) = 1`
on `W.atDay n`), then whenever `cond n` holds, `M.ask n (φ n)` eventually exceeds `1 - ε`! -/
theorem bidAsk_introspection_ask_ge
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (φ : ℕ → Φ) (cond : ℕ → Prop) [DecidablePred cond]
    (htrue : ∀ n, cond n → ∀ w ∈ W.atDay n, eval w (φ n) = 1)
    {ε : R} (hε : 0 < ε)
    (hmem : (fun n => if cond n ∧ M.ask n (φ n) ≤ 1 - ε then Finsupp.single (φ n) 1 else 0) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, cond n → 1 - ε < M.ask n (φ n) := by
  by_contra hnot
  push Not at hnot
  rcases hW with ⟨w₀, hw₀⟩
  let T : Trader Φ R :=
    fun n => if cond n ∧ M.ask n (φ n) ≤ 1 - ε then Finsupp.single (φ n) 1 else 0
  apply hLI T hmem
  refine exploitsBidAsk_of_nonneg_and_inf_gain hw₀ hε ?_ ?_
  · intro n w hw
    unfold bidAskDayProfit T
    split_ifs with h
    · rw [bidAskPortfolioProfit_single]
      simp only [bidAskTerm, zero_le_one, ↓reduceIte, one_mul, htrue n h.1 w hw]
      linarith [h.2]
    · simp
  · intro N
    obtain ⟨n, hn, hc, hask⟩ := hnot N
    refine ⟨n, hn, ?_⟩
    unfold bidAskDayProfit T
    simp only [hc, hask, and_self, ↓reduceIte, bidAskPortfolioProfit_single]
    simp only [bidAskTerm, zero_le_one, ↓reduceIte, one_mul, htrue n hc w₀ (W.limit_subset n hw₀)]
    linarith

/-- **Bid-Ask Introspection (Lower Prevision on False Self-Report)**:
If `¬ cond n → eval w (φ n) = 0` on `W.atDay n`, then whenever `¬ cond n`, `M.bid n (φ n)`
eventually stays `< ε`! -/
theorem bidAsk_introspection_bid_le
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (φ : ℕ → Φ) (cond : ℕ → Prop) [DecidablePred cond]
    (hfalse : ∀ n, ¬ cond n → ∀ w ∈ W.atDay n, eval w (φ n) = 0)
    {ε : R} (hε : 0 < ε)
    (hmem : (fun n => if ¬ cond n ∧ ε ≤ M.bid n (φ n) then Finsupp.single (φ n) (-1) else 0) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ cond n → M.bid n (φ n) < ε := by
  by_contra hnot
  push Not at hnot
  rcases hW with ⟨w₀, hw₀⟩
  let T : Trader Φ R :=
    fun n => if ¬ cond n ∧ ε ≤ M.bid n (φ n) then Finsupp.single (φ n) (-1) else 0
  apply hLI T hmem
  refine exploitsBidAsk_of_nonneg_and_inf_gain hw₀ hε ?_ ?_
  · intro n w hw
    unfold bidAskDayProfit T
    split_ifs with h
    · rw [bidAskPortfolioProfit_single]
      unfold bidAskTerm
      have hneg : ¬ (0 : R) ≤ -1 := by norm_num
      simp only [hneg, ↓reduceIte, hfalse n h.1 w hw]
      linarith [h.2]
    · simp
  · intro N
    obtain ⟨n, hn, hnc, hbid⟩ := hnot N
    refine ⟨n, hn, ?_⟩
    unfold bidAskDayProfit T
    simp only [hnc, not_false_eq_true, hbid, and_self, ↓reduceIte, bidAskPortfolioProfit_single]
    unfold bidAskTerm
    have hneg : ¬ (0 : R) ≤ -1 := by norm_num
    simp only [hneg, ↓reduceIte, hfalse n hnc w₀ (W.limit_subset n hw₀)]
    linarith

/-- **Bid-Ask Liar Straddle (`bidAsk_liar_straddle`)**:
On a Bid-Ask Liar sequence `χ n` satisfying:
* `M.ask n (χ n) < p ⟹ eval w (χ n) = 1` (if the upper price is below `p`, the Liar is true), and
* `p < M.bid n (χ n) ⟹ eval w (χ n) = 0` (if the lower price is above `p`, the Liar is false),
any Bid-Ask Logical Inductor must eventually straddle `p` (`p ≤ M.ask n (χ n)` and
`M.bid n (χ n) ≤ p`)! -/
theorem bidAsk_liar_straddle
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (χ : ℕ → Φ) {p : R} (hp0 : 0 < p) (hp1 : p < 1)
    (hliar_true : ∀ n, M.ask n (χ n) < p → ∀ w ∈ W.atDay n, eval w (χ n) = 1)
    (hliar_false : ∀ n, p < M.bid n (χ n) → ∀ w ∈ W.atDay n, eval w (χ n) = 0)
    (hmem_buy : (fun n => if M.ask n (χ n) < p then Finsupp.single (χ n) 1 else 0) ∈ 𝒯)
    (hmem_sell : (fun n => if p < M.bid n (χ n) then Finsupp.single (χ n) (-1) else 0) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, M.bid n (χ n) ≤ p ∧ p ≤ M.ask n (χ n) := by
  have h1 : ∃ N₁, ∀ n ≥ N₁, p ≤ M.ask n (χ n) := by
    by_contra hnot
    push Not at hnot
    rcases hW with ⟨w₀, hw₀⟩
    let T : Trader Φ R := fun n => if M.ask n (χ n) < p then Finsupp.single (χ n) 1 else 0
    apply hLI T hmem_buy
    refine exploitsBidAsk_of_nonneg_and_inf_gain hw₀ (sub_pos.mpr hp1) ?_ ?_
    · intro n w hw
      unfold bidAskDayProfit T
      split_ifs with h
      · rw [bidAskPortfolioProfit_single]
        simp only [bidAskTerm, zero_le_one, ↓reduceIte, one_mul, hliar_true n h w hw]
        linarith
      · simp
    · intro N
      obtain ⟨n, hn, hask⟩ := hnot N
      refine ⟨n, hn, ?_⟩
      unfold bidAskDayProfit T
      simp only [hask, ↓reduceIte, bidAskPortfolioProfit_single]
      simp only [bidAskTerm, zero_le_one, ↓reduceIte, one_mul,
        hliar_true n hask w₀ (W.limit_subset n hw₀)]
      linarith
  have h2 : ∃ N₂, ∀ n ≥ N₂, M.bid n (χ n) ≤ p := by
    by_contra hnot
    push Not at hnot
    rcases hW with ⟨w₀, hw₀⟩
    let T : Trader Φ R := fun n => if p < M.bid n (χ n) then Finsupp.single (χ n) (-1) else 0
    apply hLI T hmem_sell
    refine exploitsBidAsk_of_nonneg_and_inf_gain hw₀ hp0 ?_ ?_
    · intro n w hw
      unfold bidAskDayProfit T
      split_ifs with h
      · rw [bidAskPortfolioProfit_single]
        unfold bidAskTerm
        have hneg : ¬ (0 : R) ≤ -1 := by norm_num
        simp only [hneg, ↓reduceIte, hliar_false n h w hw]
        linarith
      · simp
    · intro N
      obtain ⟨n, hn, hbid⟩ := hnot N
      refine ⟨n, hn, ?_⟩
      unfold bidAskDayProfit T
      simp only [hbid, ↓reduceIte, bidAskPortfolioProfit_single]
      unfold bidAskTerm
      have hneg : ¬ (0 : R) ≤ -1 := by norm_num
      simp only [hneg, ↓reduceIte, hliar_false n hbid w₀ (W.limit_subset n hw₀)]
      linarith
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  exact ⟨max N₁ N₂, fun n hn =>
    ⟨hN₂ n (le_trans (le_max_right _ _) hn), hN₁ n (le_trans (le_max_left _ _) hn)⟩⟩

/-- **Knightian Liar Escape (`bidAsk_knightian_liar_escape`)**:
Unlike sharp Logical Induction (where `paradox_resistance` forces `P n (χ n) → p`), a Bid-Ask
Logical Inductor with full Knightian spread `[0, 1]` on a Liar claim `χ` is
`Set.univ`-unexploitable, satisfies the Liar straddle, and keeps spread `M.ask n χ - M.bid n χ = 1`
forever! -/
theorem bidAsk_knightian_liar_escape (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (eval : Bool → Unit → ℚ) (M : BidAskMarket Unit ℚ),
      IsBidAskLogicalInductor (WorldStream.const (Set.univ : Set Bool)) eval Set.univ M ∧
      (∀ n, M.bid n () ≤ p ∧ p ≤ M.ask n ()) ∧
      (∀ n, M.ask n () - M.bid n () = 1) := by
  let eval : Bool → Unit → ℚ := fun w _ => if w then 1 else 0
  let M : BidAskMarket Unit ℚ :=
    { bid := fun _ _ => 0
      ask := fun _ _ => 1
      bid_le_ask := fun _ _ => zero_le_one }
  refine ⟨eval, M, ?_, fun _ => ⟨hp0.le, hp1.le⟩, fun _ => by norm_num⟩
  refine walley_envelope_isBidAskLI fun _ w _ _ => ?_
  cases w <;> dsimp [M, eval] <;> constructor <;> norm_num

end BidAskIntrospection

/-! ### §4.3 Bid-Ask Self-Trust (Imprecise Martingale) & Expected Ambiguity Shrinkage -/

section BidAskSelfTrust

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Sequential opening trigger for the upper bid-ask self-trust arbitrage:
opens on day `k` when no prior opened trade has `k ≤ max (f j) (reveal j)` and
`M.ask k (X k) + ε ≤ M.bid k (futBid k)`. -/
def baSelfTrustOpenLo (M : BidAskMarket Φ R) (X futBid : ℕ → Φ) (f reveal : ℕ → ℕ)
    (ε : R) : ℕ → Prop :=
  WellFounded.fix Nat.lt_wfRel.wf fun k ih =>
    (∀ j (hj : j < k), ih j hj → max (f j) (reveal j) < k) ∧
      M.ask k (X k) + ε ≤ M.bid k (futBid k)

omit [IsStrictOrderedRing R] in
theorem baSelfTrustOpenLo_iff (M : BidAskMarket Φ R) (X futBid : ℕ → Φ) (f reveal : ℕ → ℕ)
    (ε : R) (k : ℕ) :
    baSelfTrustOpenLo M X futBid f reveal ε k ↔
      (∀ j < k, baSelfTrustOpenLo M X futBid f reveal ε j → max (f j) (reveal j) < k) ∧
        M.ask k (X k) + ε ≤ M.bid k (futBid k) := by
  unfold baSelfTrustOpenLo
  rw [WellFounded.fix_eq]

omit [IsStrictOrderedRing R] in
theorem baSelfTrustOpenLo_sep (M : BidAskMarket Φ R) (X futBid : ℕ → Φ) (f reveal : ℕ → ℕ)
    (ε : R) {j k : ℕ}
    (hj : baSelfTrustOpenLo M X futBid f reveal ε j)
    (hk : baSelfTrustOpenLo M X futBid f reveal ε k) (hjk : j < k) :
    f j < k ∧ reveal j < k := by
  have hmax := ((baSelfTrustOpenLo_iff M X futBid f reveal ε k).mp hk).1 j hjk hj
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hmax, lt_of_le_of_lt (le_max_right _ _) hmax⟩

omit [IsStrictOrderedRing R] in
theorem baSelfTrustOpenLo_inf (M : BidAskMarket Φ R) (X futBid : ℕ → Φ) (f reveal : ℕ → ℕ)
    (ε : R) (hinf : ∀ N, ∃ n ≥ N, M.ask n (X n) + ε ≤ M.bid n (futBid n)) :
    ∀ N, ∃ k ≥ N, baSelfTrustOpenLo M X futBid f reveal ε k := by
  intro N
  classical
  by_cases hex_ge : ∃ k ≥ N, baSelfTrustOpenLo M X futBid f reveal ε k
  · exact hex_ge
  · exfalso
    push Not at hex_ge
    let prev := (Finset.range N).filter (baSelfTrustOpenLo M X futBid f reveal ε)
    let B := max N (prev.sup (fun j => max (f j) (reveal j)) + 1)
    obtain ⟨n₀, hn₀B, hgap₀⟩ := hinf B
    have hn₀_open : baSelfTrustOpenLo M X futBid f reveal ε n₀ := by
      rw [baSelfTrustOpenLo_iff]
      refine ⟨fun j hjn₀ hj => ?_, hgap₀⟩
      have hjN : j < N := by
        by_contra hge
        exact hex_ge j (not_lt.mp hge) hj
      have hmem : j ∈ prev := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hj⟩
      have hle : max (f j) (reveal j) ≤ prev.sup (fun i => max (f i) (reveal i)) :=
        Finset.le_sup (f := fun i => max (f i) (reveal i)) hmem
      have hltB : max (f j) (reveal j) < B := by
        have h1 : prev.sup (fun i => max (f i) (reveal i)) + 1 ≤ B := le_max_right _ _
        omega
      omega
    exact hex_ge n₀ (le_trans (le_max_left _ _) hn₀B) hn₀_open

/-- Sequential 2-leg bid-ask self-trust arbitrage trader (testing `bid(futBid) > ask(X) + ε`):
* On open day `k`: buys `+1` of `X k` (at `ask`) and sells `-1` of `futBid k` (at `bid`).
* On closing day `f k`: sells `-1` of `X k` (at `bid`). -/
noncomputable def baSelfTrustTraderLo (M : BidAskMarket Φ R) (X futBid : ℕ → Φ)
    (f reveal : ℕ → ℕ) (ε : R) : Trader Φ R := by
  classical
  exact fun n =>
    (if baSelfTrustOpenLo M X futBid f reveal ε n then
      Finsupp.single (X n) 1 + Finsupp.single (futBid n) (-1)
    else 0) +
    ∑ k ∈ (Finset.range n).filter
        (fun k => baSelfTrustOpenLo M X futBid f reveal ε k ∧ f k = n),
      Finsupp.single (X k) (-1)

open scoped Classical in
/-- Superadditive lower bound on cumulative bid-ask profit of `baSelfTrustTraderLo`. -/
theorem bidAskWorldProfit_selfTrustLo_ge (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (X futBid : ℕ → Φ) (f reveal : ℕ → ℕ) (hf : ∀ n, n < f n) (ε : R) (w : World) (N : ℕ) :
    ∑ k ∈ (Finset.range (N + 1)).filter (baSelfTrustOpenLo M X futBid f reveal ε),
        ((eval w (X k) - M.ask k (X k)) + (M.bid k (futBid k) - eval w (futBid k)) +
          if f k ≤ N then M.bid (f k) (X k) - eval w (X k) else 0) ≤
      bidAskWorldProfit M eval (baSelfTrustTraderLo M X futBid f reveal ε) w N := by
  classical
  have hdp_sum : ∀ (s : Finset ℕ) (g : ℕ → Portfolio Φ R) (n : ℕ),
      ∑ k ∈ s, bidAskPortfolioProfit M eval (g k) w n ≤
        bidAskPortfolioProfit M eval (∑ k ∈ s, g k) w n := by
    intro s g n
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (add_le_add le_rfl ih) (bidAskPortfolioProfit_add_ge M eval _ _ w n)
  have hday_ge : ∀ n ∈ Finset.range (N + 1),
      (if baSelfTrustOpenLo M X futBid f reveal ε n then
          (eval w (X n) - M.ask n (X n)) + (M.bid n (futBid n) - eval w (futBid n))
        else 0) +
      ∑ k ∈ (Finset.range n).filter
          (fun k => baSelfTrustOpenLo M X futBid f reveal ε k ∧ f k = n),
        (M.bid n (X k) - eval w (X k)) ≤
      bidAskDayProfit M eval (baSelfTrustTraderLo M X futBid f reveal ε) w n := by
    intro n _
    unfold bidAskDayProfit baSelfTrustTraderLo
    refine le_trans ?_ (bidAskPortfolioProfit_add_ge M eval _ _ w n)
    refine add_le_add ?_ ?_
    · split_ifs
      · have h := bidAskPortfolioProfit_add_ge M eval
          (Finsupp.single (X n) 1) (Finsupp.single (futBid n) (-1)) w n
        simp only [bidAskPortfolioProfit_single, bidAskTerm, zero_le_one, ↓reduceIte] at h
        have hneg : ¬ (0 : R) ≤ -1 := by norm_num
        simp only [hneg, ↓reduceIte] at h
        linarith
      · simp
    · refine le_trans ?_ (hdp_sum _ _ n)
      refine Finset.sum_le_sum fun k _ => ?_
      rw [bidAskPortfolioProfit_single]
      unfold bidAskTerm
      have hneg : ¬ (0 : R) ≤ -1 := by norm_num
      simp only [hneg, ↓reduceIte]
      linarith
  have hstep1 :
      ∑ n ∈ Finset.range (N + 1),
        ((if baSelfTrustOpenLo M X futBid f reveal ε n then
            (eval w (X n) - M.ask n (X n)) + (M.bid n (futBid n) - eval w (futBid n))
          else 0) +
        ∑ k ∈ (Finset.range n).filter
            (fun k => baSelfTrustOpenLo M X futBid f reveal ε k ∧ f k = n),
          (M.bid n (X k) - eval w (X k))) ≤
      bidAskWorldProfit M eval (baSelfTrustTraderLo M X futBid f reveal ε) w N :=
    Finset.sum_le_sum hday_ge
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hstep1
  have hclose_eq :
      ∑ n ∈ Finset.range (N + 1),
        ∑ k ∈ (Finset.range n).filter
            (fun k => baSelfTrustOpenLo M X futBid f reveal ε k ∧ f k = n),
          (M.bid n (X k) - eval w (X k)) =
      ∑ k ∈ (Finset.range (N + 1)).filter (baSelfTrustOpenLo M X futBid f reveal ε),
        (if f k ≤ N then M.bid (f k) (X k) - eval w (X k) else 0) := by
    have hinner : ∀ n ∈ Finset.range (N + 1),
        ∑ k ∈ (Finset.range n).filter
            (fun k => baSelfTrustOpenLo M X futBid f reveal ε k ∧ f k = n),
          (M.bid n (X k) - eval w (X k)) =
        ∑ k ∈ (Finset.range (N + 1)).filter (baSelfTrustOpenLo M X futBid f reveal ε),
          (if f k = n then M.bid (f k) (X k) - eval w (X k) else 0) := by
      intro n hn
      have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      rw [← Finset.sum_filter]
      have hset :
          (Finset.range n).filter
            (fun k => baSelfTrustOpenLo M X futBid f reveal ε k ∧ f k = n) =
          ((Finset.range (N + 1)).filter (baSelfTrustOpenLo M X futBid f reveal ε)).filter
            (fun k => f k = n) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hkn, ho, hfk⟩; exact ⟨⟨by omega, ho⟩, hfk⟩
        · rintro ⟨⟨_, ho⟩, hfk⟩; have := hf k; exact ⟨by omega, ho, hfk⟩
      rw [hset]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hfk : f k ≤ N
    · have hmem : f k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hfk)
      rw [Finset.sum_ite_eq]; simp [hmem, hfk]
    · have hnot : f k ∉ Finset.range (N + 1) := by rw [Finset.mem_range]; omega
      rw [Finset.sum_ite_eq]; simp [hnot, hfk]
  rw [hclose_eq, ← Finset.sum_add_distrib] at hstep1
  exact hstep1

/-- Helper: an infinite predicate on `ℕ` has arbitrarily large finite prefix cardinality. -/
private theorem exists_card_filter_ge (P : ℕ → Prop) [DecidablePred P]
    (hinf : ∀ N, ∃ k ≥ N, P k) (m : ℕ) :
    ∃ N : ℕ, m ≤ ((Finset.range (N + 1)).filter P).card := by
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨k, hk, hPk⟩ := hinf (N + 1)
    refine ⟨k, ?_⟩
    have hsub : (Finset.range (N + 1)).filter P ⊂ (Finset.range (k + 1)).filter P := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx1, hx2⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx1) (by omega)), hx2⟩
      · intro heq
        have hk_in : k ∈ (Finset.range (k + 1)).filter P :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hPk⟩
        rw [← heq] at hk_in
        have := Finset.mem_range.mp (Finset.mem_filter.mp hk_in).1
        omega
    have hlt := Finset.card_lt_card hsub
    omega

/-- **Bid-Ask Self-Trust / Imprecise Martingale (Upper Bound: `bid(futBid) < ask(X) + ε`)**:
If `futBid k` settles to the future lower prevision `M.bid (f k) (X k)` by day `reveal k`, then
for every `ε > 0`, eventually `M.bid n (futBid n) < M.ask n (X n) + ε` (you cannot expect your
future lower prevision to strictly exceed your current upper prevision)! -/
theorem bidAsk_selfTrust_bid_le_ask [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (X futBid : ℕ → Φ) (f reveal : ℕ → ℕ) (hf : ∀ n, n < f n)
    (hX : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (X k) ∧ eval w (X k) ≤ 1)
    (hF : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (futBid k) ∧ eval w (futBid k) ≤ 1)
    (hM01 : ∀ n χ, 0 ≤ M.bid n χ ∧ M.ask n χ ≤ 1)
    (hsettle : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (futBid k) = M.bid (f k) (X k))
    {ε : R} (hε : 0 < ε)
    (hmem : baSelfTrustTraderLo M X futBid f reveal ε ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, M.bid n (futBid n) < M.ask n (X n) + ε := by
  classical
  by_contra hnot
  push Not at hnot
  have hinf := baSelfTrustOpenLo_inf M X futBid f reveal ε hnot
  apply hLI (baSelfTrustTraderLo M X futBid f reveal ε) hmem
  constructor
  · refine ⟨2, fun N w hw => ?_⟩
    refine le_trans ?_ (bidAskWorldProfit_selfTrustLo_ge M eval X futBid f reveal hf ε w N)
    let S := (Finset.range (N + 1)).filter (baSelfTrustOpenLo M X futBid f reveal ε)
    by_cases hS : S.Nonempty
    · let m := S.max' hS
      have hm_mem : m ∈ S := Finset.max'_mem S hS
      have hm_range : m < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
      have hm_open : baSelfTrustOpenLo M X futBid f reveal ε m := (Finset.mem_filter.mp hm_mem).2
      rw [← Finset.add_sum_erase S
        (fun k => (eval w (X k) - M.ask k (X k)) + (M.bid k (futBid k) - eval w (futBid k)) +
          if f k ≤ N then M.bid (f k) (X k) - eval w (X k) else 0) hm_mem]
      have hprev : 0 ≤ ∑ k ∈ S.erase m,
          ((eval w (X k) - M.ask k (X k)) + (M.bid k (futBid k) - eval w (futBid k)) +
            if f k ≤ N then M.bid (f k) (X k) - eval w (X k) else 0) := by
        refine Finset.sum_nonneg fun k hk => ?_
        have hk_mem : k ∈ S := Finset.mem_of_mem_erase hk
        have hlt : k < m :=
          lt_of_le_of_ne (Finset.le_max' S k hk_mem) (Finset.ne_of_mem_erase hk)
        have hk_open : baSelfTrustOpenLo M X futBid f reveal ε k :=
          (Finset.mem_filter.mp hk_mem).2
        have ⟨hfk_lt, hrev_lt⟩ := baSelfTrustOpenLo_sep M X futBid f reveal ε hk_open hm_open hlt
        have hfk_le : f k ≤ N := by omega
        have hrev_le : reveal k ≤ N := by omega
        have hs : eval w (futBid k) = M.bid (f k) (X k) := hsettle k w (W.anti hrev_le hw)
        have hgap := ((baSelfTrustOpenLo_iff M X futBid f reveal ε k).mp hk_open).2
        simp only [hfk_le, ↓reduceIte, hs]
        linarith
      have hlast : -2 ≤ (eval w (X m) - M.ask m (X m)) + (M.bid m (futBid m) - eval w (futBid m)) +
          if f m ≤ N then M.bid (f m) (X m) - eval w (X m) else 0 := by
        have hm_le : m ≤ N := Nat.le_of_lt_succ hm_range
        have hXm := hX m w (W.anti hm_le hw)
        have hFm := hF m w (W.anti hm_le hw)
        have hMX := hM01 m (X m)
        have hMF := hM01 m (futBid m)
        have hMfm := hM01 (f m) (X m)
        split_ifs <;> linarith [M.bid_le_ask m (X m), M.bid_le_ask m (futBid m),
          M.bid_le_ask (f m) (X m)]
      linarith
    · change -2 ≤ ∑ k ∈ S, _
      rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      linarith
  · rcases hW with ⟨w₀, hw₀⟩
    intro K
    obtain ⟨t, ht⟩ := Archimedean.arch (K + 2) hε
    obtain ⟨N₀, hN₀⟩ := exists_card_filter_ge (baSelfTrustOpenLo M X futBid f reveal ε) hinf (t + 2)
    refine ⟨N₀, w₀, W.limit_subset N₀ hw₀, ?_⟩
    refine lt_of_lt_of_le ?_ (bidAskWorldProfit_selfTrustLo_ge M eval X futBid f reveal hf ε w₀ N₀)
    let S := (Finset.range (N₀ + 1)).filter (baSelfTrustOpenLo M X futBid f reveal ε)
    have hScard : t + 2 ≤ S.card := hN₀
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_range : m < N₀ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_open : baSelfTrustOpenLo M X futBid f reveal ε m := (Finset.mem_filter.mp hm_mem).2
    rw [← Finset.add_sum_erase S
      (fun k => (eval w₀ (X k) - M.ask k (X k)) + (M.bid k (futBid k) - eval w₀ (futBid k)) +
        if f k ≤ N₀ then M.bid (f k) (X k) - eval w₀ (X k) else 0) hm_mem]
    have hprev_ge : (((S.erase m).card : ℕ) : R) * ε ≤
        ∑ k ∈ S.erase m,
          ((eval w₀ (X k) - M.ask k (X k)) + (M.bid k (futBid k) - eval w₀ (futBid k)) +
            if f k ≤ N₀ then M.bid (f k) (X k) - eval w₀ (X k) else 0) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_mem : k ∈ S := Finset.mem_of_mem_erase hk
      have hlt : k < m :=
        lt_of_le_of_ne (Finset.le_max' S k hk_mem) (Finset.ne_of_mem_erase hk)
      have hk_open : baSelfTrustOpenLo M X futBid f reveal ε k :=
        (Finset.mem_filter.mp hk_mem).2
      have ⟨hfk_lt, hrev_lt⟩ := baSelfTrustOpenLo_sep M X futBid f reveal ε hk_open hm_open hlt
      have hfk_le : f k ≤ N₀ := by omega
      have hrev_le : reveal k ≤ N₀ := by omega
      have hs : eval w₀ (futBid k) = M.bid (f k) (X k) := hsettle k w₀ (W.limit_subset _ hw₀)
      have hgap := ((baSelfTrustOpenLo_iff M X futBid f reveal ε k).mp hk_open).2
      simp only [hfk_le, ↓reduceIte, hs]
      linarith
    have hlast : -2 ≤ (eval w₀ (X m) - M.ask m (X m)) + (M.bid m (futBid m) - eval w₀ (futBid m)) +
        if f m ≤ N₀ then M.bid (f m) (X m) - eval w₀ (X m) else 0 := by
      have hXm := hX m w₀ (W.limit_subset _ hw₀)
      have hFm := hF m w₀ (W.limit_subset _ hw₀)
      have hMX := hM01 m (X m)
      have hMF := hM01 m (futBid m)
      have hMfm := hM01 (f m) (X m)
      split_ifs <;> linarith [M.bid_le_ask m (X m), M.bid_le_ask m (futBid m),
        M.bid_le_ask (f m) (X m)]
    have hcard_erase : t + 1 ≤ (S.erase m).card := by
      rw [Finset.card_erase_of_mem hm_mem]; omega
    have hK_le : K + 2 ≤ (t : R) * ε := by simpa [nsmul_eq_mul] using ht
    have hmul : ((t + 1 : ℕ) : R) * ε ≤ (((S.erase m).card : ℕ) : R) * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_erase) hε.le
    push_cast at hmul
    linarith

/-- Dual sequential opening trigger for `M.ask k (futAsk k) + ε ≤ M.bid k (X k)`. -/
def baSelfTrustOpenHi (M : BidAskMarket Φ R) (X futAsk : ℕ → Φ) (f reveal : ℕ → ℕ)
    (ε : R) : ℕ → Prop :=
  WellFounded.fix Nat.lt_wfRel.wf fun k ih =>
    (∀ j (hj : j < k), ih j hj → max (f j) (reveal j) < k) ∧
      M.ask k (futAsk k) + ε ≤ M.bid k (X k)

omit [IsStrictOrderedRing R] in
theorem baSelfTrustOpenHi_iff (M : BidAskMarket Φ R) (X futAsk : ℕ → Φ) (f reveal : ℕ → ℕ)
    (ε : R) (k : ℕ) :
    baSelfTrustOpenHi M X futAsk f reveal ε k ↔
      (∀ j < k, baSelfTrustOpenHi M X futAsk f reveal ε j → max (f j) (reveal j) < k) ∧
        M.ask k (futAsk k) + ε ≤ M.bid k (X k) := by
  unfold baSelfTrustOpenHi
  rw [WellFounded.fix_eq]

omit [IsStrictOrderedRing R] in
theorem baSelfTrustOpenHi_sep (M : BidAskMarket Φ R) (X futAsk : ℕ → Φ) (f reveal : ℕ → ℕ)
    (ε : R) {j k : ℕ}
    (hj : baSelfTrustOpenHi M X futAsk f reveal ε j)
    (hk : baSelfTrustOpenHi M X futAsk f reveal ε k) (hjk : j < k) :
    f j < k ∧ reveal j < k := by
  have hmax := ((baSelfTrustOpenHi_iff M X futAsk f reveal ε k).mp hk).1 j hjk hj
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hmax, lt_of_le_of_lt (le_max_right _ _) hmax⟩

omit [IsStrictOrderedRing R] in
theorem baSelfTrustOpenHi_inf (M : BidAskMarket Φ R) (X futAsk : ℕ → Φ) (f reveal : ℕ → ℕ)
    (ε : R) (hinf : ∀ N, ∃ n ≥ N, M.ask n (futAsk n) + ε ≤ M.bid n (X n)) :
    ∀ N, ∃ k ≥ N, baSelfTrustOpenHi M X futAsk f reveal ε k := by
  intro N
  classical
  by_cases hex_ge : ∃ k ≥ N, baSelfTrustOpenHi M X futAsk f reveal ε k
  · exact hex_ge
  · exfalso
    push Not at hex_ge
    let prev := (Finset.range N).filter (baSelfTrustOpenHi M X futAsk f reveal ε)
    let B := max N (prev.sup (fun j => max (f j) (reveal j)) + 1)
    obtain ⟨n₀, hn₀B, hgap₀⟩ := hinf B
    have hn₀_open : baSelfTrustOpenHi M X futAsk f reveal ε n₀ := by
      rw [baSelfTrustOpenHi_iff]
      refine ⟨fun j hjn₀ hj => ?_, hgap₀⟩
      have hjN : j < N := by
        by_contra hge
        exact hex_ge j (not_lt.mp hge) hj
      have hmem : j ∈ prev := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hj⟩
      have hle : max (f j) (reveal j) ≤ prev.sup (fun i => max (f i) (reveal i)) :=
        Finset.le_sup (f := fun i => max (f i) (reveal i)) hmem
      have hltB : max (f j) (reveal j) < B := by
        have h1 : prev.sup (fun i => max (f i) (reveal i)) + 1 ≤ B := le_max_right _ _
        omega
      omega
    exact hex_ge n₀ (le_trans (le_max_left _ _) hn₀B) hn₀_open

/-- Dual sequential 2-leg bid-ask self-trust arbitrage trader (testing `bid(X) > ask(futAsk) + ε`):
* On open day `k`: sells `-1` of `X k` (at `bid`) and buys `+1` of `futAsk k` (at `ask`).
* On closing day `f k`: buys `+1` of `X k` (at `ask`). -/
noncomputable def baSelfTrustTraderHi (M : BidAskMarket Φ R) (X futAsk : ℕ → Φ)
    (f reveal : ℕ → ℕ) (ε : R) : Trader Φ R := by
  classical
  exact fun n =>
    (if baSelfTrustOpenHi M X futAsk f reveal ε n then
      Finsupp.single (X n) (-1) + Finsupp.single (futAsk n) 1
    else 0) +
    ∑ k ∈ (Finset.range n).filter
        (fun k => baSelfTrustOpenHi M X futAsk f reveal ε k ∧ f k = n),
      Finsupp.single (X k) 1

open scoped Classical in
theorem bidAskWorldProfit_selfTrustHi_ge (M : BidAskMarket Φ R) (eval : World → Φ → R)
    (X futAsk : ℕ → Φ) (f reveal : ℕ → ℕ) (hf : ∀ n, n < f n) (ε : R) (w : World) (N : ℕ) :
    ∑ k ∈ (Finset.range (N + 1)).filter (baSelfTrustOpenHi M X futAsk f reveal ε),
        ((M.bid k (X k) - eval w (X k)) + (eval w (futAsk k) - M.ask k (futAsk k)) +
          if f k ≤ N then eval w (X k) - M.ask (f k) (X k) else 0) ≤
      bidAskWorldProfit M eval (baSelfTrustTraderHi M X futAsk f reveal ε) w N := by
  classical
  have hdp_sum : ∀ (s : Finset ℕ) (g : ℕ → Portfolio Φ R) (n : ℕ),
      ∑ k ∈ s, bidAskPortfolioProfit M eval (g k) w n ≤
        bidAskPortfolioProfit M eval (∑ k ∈ s, g k) w n := by
    intro s g n
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (add_le_add le_rfl ih) (bidAskPortfolioProfit_add_ge M eval _ _ w n)
  have hday_ge : ∀ n ∈ Finset.range (N + 1),
      (if baSelfTrustOpenHi M X futAsk f reveal ε n then
          (M.bid n (X n) - eval w (X n)) + (eval w (futAsk n) - M.ask n (futAsk n))
        else 0) +
      ∑ k ∈ (Finset.range n).filter
          (fun k => baSelfTrustOpenHi M X futAsk f reveal ε k ∧ f k = n),
        (eval w (X k) - M.ask n (X k)) ≤
      bidAskDayProfit M eval (baSelfTrustTraderHi M X futAsk f reveal ε) w n := by
    intro n _
    unfold bidAskDayProfit baSelfTrustTraderHi
    refine le_trans ?_ (bidAskPortfolioProfit_add_ge M eval _ _ w n)
    refine add_le_add ?_ ?_
    · split_ifs
      · have h := bidAskPortfolioProfit_add_ge M eval
          (Finsupp.single (X n) (-1)) (Finsupp.single (futAsk n) 1) w n
        simp only [bidAskPortfolioProfit_single, bidAskTerm, zero_le_one, ↓reduceIte] at h
        have hneg : ¬ (0 : R) ≤ -1 := by norm_num
        simp only [hneg, ↓reduceIte] at h
        linarith
      · simp
    · refine le_trans ?_ (hdp_sum _ _ n)
      refine Finset.sum_le_sum fun k _ => ?_
      rw [bidAskPortfolioProfit_single]
      simp only [bidAskTerm, zero_le_one, ↓reduceIte, one_mul]
      exact le_rfl
  have hstep1 :
      ∑ n ∈ Finset.range (N + 1),
        ((if baSelfTrustOpenHi M X futAsk f reveal ε n then
            (M.bid n (X n) - eval w (X n)) + (eval w (futAsk n) - M.ask n (futAsk n))
          else 0) +
        ∑ k ∈ (Finset.range n).filter
            (fun k => baSelfTrustOpenHi M X futAsk f reveal ε k ∧ f k = n),
          (eval w (X k) - M.ask n (X k))) ≤
      bidAskWorldProfit M eval (baSelfTrustTraderHi M X futAsk f reveal ε) w N :=
    Finset.sum_le_sum hday_ge
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hstep1
  have hclose_eq :
      ∑ n ∈ Finset.range (N + 1),
        ∑ k ∈ (Finset.range n).filter
            (fun k => baSelfTrustOpenHi M X futAsk f reveal ε k ∧ f k = n),
          (eval w (X k) - M.ask n (X k)) =
      ∑ k ∈ (Finset.range (N + 1)).filter (baSelfTrustOpenHi M X futAsk f reveal ε),
        (if f k ≤ N then eval w (X k) - M.ask (f k) (X k) else 0) := by
    have hinner : ∀ n ∈ Finset.range (N + 1),
        ∑ k ∈ (Finset.range n).filter
            (fun k => baSelfTrustOpenHi M X futAsk f reveal ε k ∧ f k = n),
          (eval w (X k) - M.ask n (X k)) =
        ∑ k ∈ (Finset.range (N + 1)).filter (baSelfTrustOpenHi M X futAsk f reveal ε),
          (if f k = n then eval w (X k) - M.ask (f k) (X k) else 0) := by
      intro n hn
      have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      rw [← Finset.sum_filter]
      have hset :
          (Finset.range n).filter
            (fun k => baSelfTrustOpenHi M X futAsk f reveal ε k ∧ f k = n) =
          ((Finset.range (N + 1)).filter (baSelfTrustOpenHi M X futAsk f reveal ε)).filter
            (fun k => f k = n) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hkn, ho, hfk⟩; exact ⟨⟨by omega, ho⟩, hfk⟩
        · rintro ⟨⟨_, ho⟩, hfk⟩; have := hf k; exact ⟨by omega, ho, hfk⟩
      rw [hset]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hfk : f k ≤ N
    · have hmem : f k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hfk)
      rw [Finset.sum_ite_eq]; simp [hmem, hfk]
    · have hnot : f k ∉ Finset.range (N + 1) := by rw [Finset.mem_range]; omega
      rw [Finset.sum_ite_eq]; simp [hnot, hfk]
  rw [hclose_eq, ← Finset.sum_add_distrib] at hstep1
  exact hstep1

/-- **Bid-Ask Self-Trust / Imprecise Martingale (Lower Bound: `bid(X) < ask(futAsk) + ε`)**:
If `futAsk k` settles to the future upper prevision `M.ask (f k) (X k)` by day `reveal k`, then
for every `ε > 0`, eventually `M.bid n (X n) < M.ask n (futAsk n) + ε` (you cannot expect your
future upper prevision to fall strictly below your current lower prevision)! -/
theorem bidAsk_selfTrust_ask_ge_bid [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (X futAsk : ℕ → Φ) (f reveal : ℕ → ℕ) (hf : ∀ n, n < f n)
    (hX : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (X k) ∧ eval w (X k) ≤ 1)
    (hF : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (futAsk k) ∧ eval w (futAsk k) ≤ 1)
    (hM01 : ∀ n χ, 0 ≤ M.bid n χ ∧ M.ask n χ ≤ 1)
    (hsettle : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (futAsk k) = M.ask (f k) (X k))
    {ε : R} (hε : 0 < ε)
    (hmem : baSelfTrustTraderHi M X futAsk f reveal ε ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, M.bid n (X n) < M.ask n (futAsk n) + ε := by
  classical
  by_contra hnot
  push Not at hnot
  have hinf := baSelfTrustOpenHi_inf M X futAsk f reveal ε hnot
  apply hLI (baSelfTrustTraderHi M X futAsk f reveal ε) hmem
  constructor
  · refine ⟨2, fun N w hw => ?_⟩
    refine le_trans ?_ (bidAskWorldProfit_selfTrustHi_ge M eval X futAsk f reveal hf ε w N)
    let S := (Finset.range (N + 1)).filter (baSelfTrustOpenHi M X futAsk f reveal ε)
    by_cases hS : S.Nonempty
    · let m := S.max' hS
      have hm_mem : m ∈ S := Finset.max'_mem S hS
      have hm_range : m < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
      have hm_open : baSelfTrustOpenHi M X futAsk f reveal ε m := (Finset.mem_filter.mp hm_mem).2
      rw [← Finset.add_sum_erase S
        (fun k => (M.bid k (X k) - eval w (X k)) + (eval w (futAsk k) - M.ask k (futAsk k)) +
          if f k ≤ N then eval w (X k) - M.ask (f k) (X k) else 0) hm_mem]
      have hprev : 0 ≤ ∑ k ∈ S.erase m,
          ((M.bid k (X k) - eval w (X k)) + (eval w (futAsk k) - M.ask k (futAsk k)) +
            if f k ≤ N then eval w (X k) - M.ask (f k) (X k) else 0) := by
        refine Finset.sum_nonneg fun k hk => ?_
        have hk_mem : k ∈ S := Finset.mem_of_mem_erase hk
        have hlt : k < m :=
          lt_of_le_of_ne (Finset.le_max' S k hk_mem) (Finset.ne_of_mem_erase hk)
        have hk_open : baSelfTrustOpenHi M X futAsk f reveal ε k :=
          (Finset.mem_filter.mp hk_mem).2
        have ⟨hfk_lt, hrev_lt⟩ := baSelfTrustOpenHi_sep M X futAsk f reveal ε hk_open hm_open hlt
        have hfk_le : f k ≤ N := by omega
        have hrev_le : reveal k ≤ N := by omega
        have hs : eval w (futAsk k) = M.ask (f k) (X k) := hsettle k w (W.anti hrev_le hw)
        have hgap := ((baSelfTrustOpenHi_iff M X futAsk f reveal ε k).mp hk_open).2
        simp only [hfk_le, ↓reduceIte, hs]
        linarith
      have hlast : -2 ≤ (M.bid m (X m) - eval w (X m)) + (eval w (futAsk m) - M.ask m (futAsk m)) +
          if f m ≤ N then eval w (X m) - M.ask (f m) (X m) else 0 := by
        have hm_le : m ≤ N := Nat.le_of_lt_succ hm_range
        have hXm := hX m w (W.anti hm_le hw)
        have hFm := hF m w (W.anti hm_le hw)
        have hMX := hM01 m (X m)
        have hMF := hM01 m (futAsk m)
        have hMfm := hM01 (f m) (X m)
        split_ifs <;> linarith [M.bid_le_ask m (X m), M.bid_le_ask m (futAsk m),
          M.bid_le_ask (f m) (X m)]
      linarith
    · change -2 ≤ ∑ k ∈ S, _
      rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      linarith
  · rcases hW with ⟨w₀, hw₀⟩
    intro K
    obtain ⟨t, ht⟩ := Archimedean.arch (K + 2) hε
    obtain ⟨N₀, hN₀⟩ := exists_card_filter_ge (baSelfTrustOpenHi M X futAsk f reveal ε) hinf (t + 2)
    refine ⟨N₀, w₀, W.limit_subset N₀ hw₀, ?_⟩
    refine lt_of_lt_of_le ?_ (bidAskWorldProfit_selfTrustHi_ge M eval X futAsk f reveal hf ε w₀ N₀)
    let S := (Finset.range (N₀ + 1)).filter (baSelfTrustOpenHi M X futAsk f reveal ε)
    have hScard : t + 2 ≤ S.card := hN₀
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hS
    have hm_mem : m ∈ S := Finset.max'_mem S hS
    have hm_range : m < N₀ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_open : baSelfTrustOpenHi M X futAsk f reveal ε m := (Finset.mem_filter.mp hm_mem).2
    rw [← Finset.add_sum_erase S
      (fun k => (M.bid k (X k) - eval w₀ (X k)) + (eval w₀ (futAsk k) - M.ask k (futAsk k)) +
        if f k ≤ N₀ then eval w₀ (X k) - M.ask (f k) (X k) else 0) hm_mem]
    have hprev_ge : (((S.erase m).card : ℕ) : R) * ε ≤
        ∑ k ∈ S.erase m,
          ((M.bid k (X k) - eval w₀ (X k)) + (eval w₀ (futAsk k) - M.ask k (futAsk k)) +
            if f k ≤ N₀ then eval w₀ (X k) - M.ask (f k) (X k) else 0) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_mem : k ∈ S := Finset.mem_of_mem_erase hk
      have hlt : k < m :=
        lt_of_le_of_ne (Finset.le_max' S k hk_mem) (Finset.ne_of_mem_erase hk)
      have hk_open : baSelfTrustOpenHi M X futAsk f reveal ε k :=
        (Finset.mem_filter.mp hk_mem).2
      have ⟨hfk_lt, hrev_lt⟩ := baSelfTrustOpenHi_sep M X futAsk f reveal ε hk_open hm_open hlt
      have hfk_le : f k ≤ N₀ := by omega
      have hrev_le : reveal k ≤ N₀ := by omega
      have hs : eval w₀ (futAsk k) = M.ask (f k) (X k) := hsettle k w₀ (W.limit_subset _ hw₀)
      have hgap := ((baSelfTrustOpenHi_iff M X futAsk f reveal ε k).mp hk_open).2
      simp only [hfk_le, ↓reduceIte, hs]
      linarith
    have hlast : -2 ≤ (M.bid m (X m) - eval w₀ (X m)) + (eval w₀ (futAsk m) - M.ask m (futAsk m)) +
        if f m ≤ N₀ then eval w₀ (X m) - M.ask (f m) (X m) else 0 := by
      have hXm := hX m w₀ (W.limit_subset _ hw₀)
      have hFm := hF m w₀ (W.limit_subset _ hw₀)
      have hMX := hM01 m (X m)
      have hMF := hM01 m (futAsk m)
      have hMfm := hM01 (f m) (X m)
      split_ifs <;> linarith [M.bid_le_ask m (X m), M.bid_le_ask m (futAsk m),
        M.bid_le_ask (f m) (X m)]
    have hcard_erase : t + 1 ≤ (S.erase m).card := by
      rw [Finset.card_erase_of_mem hm_mem]; omega
    have hK_le : K + 2 ≤ (t : R) * ε := by simpa [nsmul_eq_mul] using ht
    have hmul : ((t + 1 : ℕ) : R) * ε ≤ (((S.erase m).card : ℕ) : R) * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_erase) hε.le
    push_cast at hmul
    linarith

/-- **Expected Ambiguity Shrinkage Is Consistent with Bid-Ask Self-Trust**:
Unlike sharp Bayesianism (where martingale reflection forbids expecting your belief to move),
a `Set.univ`-unexploitable Bid-Ask Logical Inductor CAN anticipate its Knightian spread shrinking
from `[0, 1]` on day `0` to sharp `1/2` on day `1` (`M.bid 0 futBid = 1/2 > 0 = M.bid 0 X` and
`M.ask 0 futAsk = 1/2 < 1 = M.ask 0 X`)—because `[1/2, 1/2] ⊆ [0, 1]`! -/
theorem bidAsk_anticipated_spread_shrinkage_allowed :
    ∃ (W : WorldStream Bool) (eval : Bool → Bool → ℚ) (M : BidAskMarket Bool ℚ),
      -- `false` = claim `X` (ambiguous `0` vs `1` on day 0, settles to `1/2`? Even simpler:
      -- `eval true false = 1/2`, `eval false false = 1/2` on day ≥ 1, while day 0 has `[0, 1]`!)
      IsBidAskLogicalInductor W eval Set.univ M ∧
      (∀ w, eval w true = M.bid 1 false ∧ eval w true = M.ask 1 false) ∧
      M.bid 0 false < M.bid 0 true ∧ M.ask 0 true < M.ask 0 false := by
  let W : WorldStream Bool :=
    { atDay := fun n => if n = 0 then Set.univ else {true}
      anti := by
        intro m n hmn w hw
        split_ifs at hw ⊢ with h1 h2
        · trivial
        · exact Set.mem_univ w
        · omega
        · exact hw }
  -- `false` = claim `X`: `eval true X = 1/2`, `eval false X = 0` (eliminated at day 1!)
  -- `true` = claim `fut = "tomorrow's price of X"` = constantly `1/2`!
  let eval : Bool → Bool → ℚ := fun w φ =>
    match φ, w with
    | false, true => 1 / 2
    | false, false => 0
    | true, _ => 1 / 2
  let M : BidAskMarket Bool ℚ :=
    { bid := fun n φ => if φ then 1 / 2 else if n = 0 then 0 else 1 / 2
      ask := fun n φ => if φ then 1 / 2 else if n = 0 then 1 else 1 / 2
      bid_le_ask := fun n φ => by cases φ <;> split_ifs <;> norm_num }
  refine ⟨W, eval, M, ?_, fun w => by cases w <;> simp [eval, M],
    by simp [M], by simp [M]; norm_num⟩
  refine walley_envelope_isBidAskLI fun n w hw φ => ?_
  cases φ
  · by_cases hn : n = 0
    · subst hn
      cases w
      · simp [M, eval]
      · simp [M, eval]; norm_num
    · have hw' : w = true := by simpa [W, hn] using hw
      subst hw'; simp [M, eval, hn]
  · cases w <;> simp [M, eval]

end BidAskSelfTrust

/-! ### §4.4 Bid-Ask Recurring Calibration -/

section BidAskCalibration

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Weighted lower-prevision bias `(∑ wt i * (bid i (φ i) - truth i)) / weightSum W N`. -/
def weightedBidBias (M : BidAskMarket Φ R) (φ : ℕ → Φ) (truth : ℕ → R)
    (W : DivergentWeighting R) (N : ℕ) : R :=
  (∑ i ∈ Finset.range (N + 1), W.wt i * (M.bid i (φ i) - truth i)) / weightSum W N

/-- Weighted upper-prevision bias `(∑ wt i * (truth i - ask i (φ i))) / weightSum W N`. -/
def weightedAskBias (M : BidAskMarket Φ R) (φ : ℕ → Φ) (truth : ℕ → R)
    (W : DivergentWeighting R) (N : ℕ) : R :=
  (∑ i ∈ Finset.range (N + 1), W.wt i * (truth i - M.ask i (φ i))) / weightSum W N

private theorem prefix_min_bound_ba (f : ℕ → R) (N₀ : ℕ) :
    ∃ B : R, 0 ≤ B ∧ ∀ N < N₀, -B ≤ f N := by
  induction N₀ with
  | zero => exact ⟨0, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N₀ ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    refine ⟨max B (-f N₀), le_trans hB0 (le_max_left _ _), fun N hN => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hN with hlt | hEq
    · exact le_trans (neg_le_neg (le_max_left _ _)) (hB N hlt)
    · subst hEq; linarith [le_max_right B (-f N)]

/-- **Bid-Ask Recurring Unbiasedness (Lower Prevision / Bid)**:
On any divergent weighting `W`, a Bid-Ask Logical Inductor cannot persistently have
`weightedBidBias ≥ ε` (selling `-1` weighted by `W.wt` exploits it!). -/
theorem bidAsk_recurring_unbiasedness_bid
    {WS : WorldStream World} (hWS : WS.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor WS eval 𝒯 M)
    (φ : ℕ → Φ) (truth : ℕ → R) (W : DivergentWeighting R)
    (hdec : ∀ i, ∀ w ∈ WS.atDay i, eval w (φ i) = truth i)
    {ε : R} (hε : 0 < ε)
    (hmem : sequenceBetTrader φ W.wt (-1) ∈ 𝒯) :
    ∀ N₀ : ℕ, ∃ N ≥ N₀, weightedBidBias M φ truth W N < ε := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨N₀, hN₀⟩
  obtain ⟨Npos, hNpos⟩ := W.diverges 0
  let N₁ := max N₀ Npos
  have hwt_mono : ∀ m n, m ≤ n → weightSum W m ≤ weightSum W n := fun m n hmn =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hmn 1)) (fun i _ _ => W.nonneg i)
  have hpos_ge : ∀ N ≥ N₁, 0 < weightSum W N := fun N hN =>
    lt_of_lt_of_le hNpos (hwt_mono Npos N (le_trans (le_max_right _ _) hN))
  let T := sequenceBetTrader φ W.wt (-1)
  have hprof : ∀ N, ∀ w ∈ WS.atDay N,
      bidAskWorldProfit M eval T w N =
        ∑ i ∈ Finset.range (N + 1), W.wt i * (M.bid i (φ i) - truth i) := by
    intro N w hw
    unfold bidAskWorldProfit bidAskDayProfit T sequenceBetTrader
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [bidAskPortfolioProfit_single]
    unfold bidAskTerm
    have hw_i : eval w (φ i) = truth i := hdec i w (WS.anti hiN hw)
    rcases eq_or_lt_of_le (W.nonneg i) with h0 | hpos
    · simp [← h0]
    · have hneg : ¬ (0 : R) ≤ -W.wt i := by linarith
      have h1 : (-1 : R) * W.wt i = -W.wt i := by ring
      rw [h1]; simp only [hneg, ↓reduceIte, hw_i]; ring
  have hge_after : ∀ N ≥ N₁,
      ε * weightSum W N ≤ ∑ i ∈ Finset.range (N + 1), W.wt i * (M.bid i (φ i) - truth i) := by
    intro N hN
    have hpos := hpos_ge N hN
    exact (le_div_iff₀ hpos).mp (hN₀ N (le_trans (le_max_left _ _) hN))
  obtain ⟨B, hB0, hB⟩ := prefix_min_bound_ba
    (fun N => ∑ i ∈ Finset.range (N + 1), W.wt i * (M.bid i (φ i) - truth i)) N₁
  apply hLI T hmem
  constructor
  · refine ⟨B, fun N w hw => ?_⟩
    rw [hprof N w hw]
    by_cases hN : N < N₁
    · exact hB N hN
    · push Not at hN
      have hpos := hpos_ge N hN
      have hge := hge_after N hN
      have hnn : 0 ≤ ε * weightSum W N := mul_nonneg hε.le hpos.le
      linarith
  · rcases hWS with ⟨w₀, hw₀⟩
    intro K
    obtain ⟨N₂, hN₂⟩ := W.diverges (max (K / ε) 0)
    let N := max N₁ N₂
    refine ⟨N, w₀, WS.limit_subset N hw₀, ?_⟩
    rw [hprof N w₀ (WS.limit_subset N hw₀)]
    have hge := hge_after N (le_max_left _ _)
    have hsum_gt : K / ε < weightSum W N :=
      lt_of_le_of_lt (le_max_left _ _)
        (lt_of_lt_of_le hN₂ (hwt_mono N₂ N (le_max_right _ _)))
    have hmul : K < ε * weightSum W N := by
      have h := (div_lt_iff₀ hε).mp hsum_gt
      linarith
    exact lt_of_lt_of_le hmul hge

/-- **Bid-Ask Recurring Unbiasedness (Upper Prevision / Ask)**:
On any divergent weighting `W`, a Bid-Ask Logical Inductor cannot persistently have
`weightedAskBias ≥ ε` (buying `+1` weighted by `W.wt` exploits it!). -/
theorem bidAsk_recurring_unbiasedness_ask
    {WS : WorldStream World} (hWS : WS.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor WS eval 𝒯 M)
    (φ : ℕ → Φ) (truth : ℕ → R) (W : DivergentWeighting R)
    (hdec : ∀ i, ∀ w ∈ WS.atDay i, eval w (φ i) = truth i)
    {ε : R} (hε : 0 < ε)
    (hmem : sequenceBetTrader φ W.wt 1 ∈ 𝒯) :
    ∀ N₀ : ℕ, ∃ N ≥ N₀, weightedAskBias M φ truth W N < ε := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨N₀, hN₀⟩
  obtain ⟨Npos, hNpos⟩ := W.diverges 0
  let N₁ := max N₀ Npos
  have hwt_mono : ∀ m n, m ≤ n → weightSum W m ≤ weightSum W n := fun m n hmn =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hmn 1)) (fun i _ _ => W.nonneg i)
  have hpos_ge : ∀ N ≥ N₁, 0 < weightSum W N := fun N hN =>
    lt_of_lt_of_le hNpos (hwt_mono Npos N (le_trans (le_max_right _ _) hN))
  let T := sequenceBetTrader φ W.wt 1
  have hprof : ∀ N, ∀ w ∈ WS.atDay N,
      bidAskWorldProfit M eval T w N =
        ∑ i ∈ Finset.range (N + 1), W.wt i * (truth i - M.ask i (φ i)) := by
    intro N w hw
    unfold bidAskWorldProfit bidAskDayProfit T sequenceBetTrader
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [bidAskPortfolioProfit_single]
    unfold bidAskTerm
    have hw_i : eval w (φ i) = truth i := hdec i w (WS.anti hiN hw)
    simp only [one_mul, W.nonneg i, ↓reduceIte, hw_i]
  have hge_after : ∀ N ≥ N₁,
      ε * weightSum W N ≤ ∑ i ∈ Finset.range (N + 1), W.wt i * (truth i - M.ask i (φ i)) := by
    intro N hN
    have hpos := hpos_ge N hN
    exact (le_div_iff₀ hpos).mp (hN₀ N (le_trans (le_max_left _ _) hN))
  obtain ⟨B, hB0, hB⟩ := prefix_min_bound_ba
    (fun N => ∑ i ∈ Finset.range (N + 1), W.wt i * (truth i - M.ask i (φ i))) N₁
  apply hLI T hmem
  constructor
  · refine ⟨B, fun N w hw => ?_⟩
    rw [hprof N w hw]
    by_cases hN : N < N₁
    · exact hB N hN
    · push Not at hN
      have hpos := hpos_ge N hN
      have hge := hge_after N hN
      have hnn : 0 ≤ ε * weightSum W N := mul_nonneg hε.le hpos.le
      linarith
  · rcases hWS with ⟨w₀, hw₀⟩
    intro K
    obtain ⟨N₂, hN₂⟩ := W.diverges (max (K / ε) 0)
    let N := max N₁ N₂
    refine ⟨N, w₀, WS.limit_subset N hw₀, ?_⟩
    rw [hprof N w₀ (WS.limit_subset N hw₀)]
    have hge := hge_after N (le_max_left _ _)
    have hsum_gt : K / ε < weightSum W N :=
      lt_of_le_of_lt (le_max_left _ _)
        (lt_of_lt_of_le hN₂ (hwt_mono N₂ N (le_max_right _ _)))
    have hmul : K < ε * weightSum W N := by
      have h := (div_lt_iff₀ hε).mp hsum_gt
      linarith
    exact lt_of_lt_of_le hmul hge

/-- **Bid-Ask Recurring Calibration (`bidAsk_recurring_calibration_interval`)**:
On any divergent continuous-indicator weighting `wt i = ctsIndGt δ (M.bid i (φ i)) a *
ctsIndLt δ (M.ask i (φ i)) b` selecting days where `[M.bid i (φ i), M.ask i (φ i)] ⊆ (a, b)`,
if the weighted empirical truth frequency converges to `L`, then **`a ≤ L ≤ b`**! -/
theorem bidAsk_recurring_calibration_interval
    {WS : WorldStream World} (hWS : WS.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor WS eval 𝒯 M)
    (φ : ℕ → Φ) (truth : ℕ → R) {δ a b L : R} (hδ : 0 < δ)
    (hdec : ∀ i, ∀ w ∈ WS.atDay i, eval w (φ i) = truth i)
    (hdiv : ∀ K : R, ∃ N : ℕ,
      K < ∑ i ∈ Finset.range (N + 1),
        ctsIndGt δ (M.bid i (φ i)) a * ctsIndLt δ (M.ask i (φ i)) b)
    (hmemNeg : sequenceBetTrader φ
      (fun i => ctsIndGt δ (M.bid i (φ i)) a * ctsIndLt δ (M.ask i (φ i)) b) (-1) ∈ 𝒯)
    (hmemPos : sequenceBetTrader φ
      (fun i => ctsIndGt δ (M.bid i (φ i)) a * ctsIndLt δ (M.ask i (φ i)) b) 1 ∈ 𝒯)
    (hlim : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀,
      |weightedFreq truth
        ⟨fun i => ctsIndGt δ (M.bid i (φ i)) a * ctsIndLt δ (M.ask i (φ i)) b,
          fun _ => mul_nonneg (ctsIndGt_nonneg ..) (ctsIndGt_nonneg ..), hdiv⟩
        N - L| < ε) :
    a ≤ L ∧ L ≤ b := by
  let W : DivergentWeighting R :=
    ⟨fun i => ctsIndGt δ (M.bid i (φ i)) a * ctsIndLt δ (M.ask i (φ i)) b,
      fun _ => mul_nonneg (ctsIndGt_nonneg ..) (ctsIndGt_nonneg ..), hdiv⟩
  obtain ⟨Npos, hNpos⟩ := W.diverges 0
  have hwt_mono : ∀ m n, m ≤ n → weightSum W m ≤ weightSum W n := fun m n hmn =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hmn 1)) (fun i _ _ => W.nonneg i)
  have hbid_ge : ∀ N, a * weightSum W N ≤ ∑ i ∈ Finset.range (N + 1), W.wt i * M.bid i (φ i) := by
    intro N
    rw [weightSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hp : 0 < W.wt i
    · have h1 : 0 < ctsIndGt δ (M.bid i (φ i)) a := by
        by_contra hle
        have hz : ctsIndGt δ (M.bid i (φ i)) a = 0 :=
          le_antisymm (not_lt.mp hle) (ctsIndGt_nonneg ..)
        dsimp [W] at hp; rw [hz, zero_mul] at hp; exact lt_irrefl _ hp
      have ha := lt_of_ctsIndGt_pos hδ h1
      nlinarith
    · have hz : W.wt i = 0 := le_antisymm (not_lt.mp hp) (W.nonneg i)
      simp [hz]
  have hask_le : ∀ N, ∑ i ∈ Finset.range (N + 1), W.wt i * M.ask i (φ i) ≤ b * weightSum W N := by
    intro N
    rw [weightSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hp : 0 < W.wt i
    · have h2 : 0 < ctsIndLt δ (M.ask i (φ i)) b := by
        by_contra hle
        have hz : ctsIndLt δ (M.ask i (φ i)) b = 0 :=
          le_antisymm (not_lt.mp hle) (ctsIndGt_nonneg ..)
        dsimp [W] at hp; rw [hz, mul_zero] at hp; exact lt_irrefl _ hp
      have hb := lt_of_ctsIndGt_pos hδ (by simpa [ctsIndLt] using h2)
      nlinarith
    · have hz : W.wt i = 0 := le_antisymm (not_lt.mp hp) (W.nonneg i)
      simp [hz]
  constructor
  · by_contra hlt
    push Not at hlt
    let ε : R := (a - L) / 2
    have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := hlim ε hε
    obtain ⟨N, hN, hbias⟩ :=
      bidAsk_recurring_unbiasedness_bid hWS hLI φ truth W hdec hε hmemNeg (max N₀ Npos)
    have hpos : 0 < weightSum W N :=
      lt_of_lt_of_le hNpos (hwt_mono Npos N (le_trans (le_max_right _ _) hN))
    have hfreq := (abs_lt.mp (hN₀ N (le_trans (le_max_left _ _) hN))).2
    have hsplit : weightedBidBias M φ truth W N =
        (∑ i ∈ Finset.range (N + 1), W.wt i * M.bid i (φ i)) / weightSum W N -
          weightedFreq truth W N := by
      unfold weightedBidBias weightedFreq
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have ha_le : a ≤ (∑ i ∈ Finset.range (N + 1), W.wt i * M.bid i (φ i)) / weightSum W N :=
      (le_div_iff₀ hpos).mpr (hbid_ge N)
    rw [hsplit] at hbias
    dsimp [ε] at hbias hfreq
    linarith
  · by_contra hgt
    push Not at hgt
    let ε : R := (L - b) / 2
    have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by norm_num)
    obtain ⟨N₀, hN₀⟩ := hlim ε hε
    obtain ⟨N, hN, hbias⟩ :=
      bidAsk_recurring_unbiasedness_ask hWS hLI φ truth W hdec hε hmemPos (max N₀ Npos)
    have hpos : 0 < weightSum W N :=
      lt_of_lt_of_le hNpos (hwt_mono Npos N (le_trans (le_max_right _ _) hN))
    have hfreq := (abs_lt.mp (hN₀ N (le_trans (le_max_left _ _) hN))).1
    have hsplit : weightedAskBias M φ truth W N =
        weightedFreq truth W N -
          (∑ i ∈ Finset.range (N + 1), W.wt i * M.ask i (φ i)) / weightSum W N := by
      unfold weightedAskBias weightedFreq
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have hb_ge : (∑ i ∈ Finset.range (N + 1), W.wt i * M.ask i (φ i)) / weightSum W N ≤ b :=
      (div_le_iff₀ hpos).mpr (hask_le N)
    rw [hsplit] at hbias
    dsimp [ε] at hbias hfreq
    linarith

end BidAskCalibration

end BidAskProperties

/-! ## §5 Bidirectional `InfraDist` ↔ `BidAskMarket` & Nirvana-UDT Bridge -/

section InfraBridge

/-- **Probability `InfraDist` Nesting Inside `fullIgnorance`**:
For ANY finite probability `InfraDist Θ` (`∀ i, (Θ.val i).IsProb`), the induced Walley market
`Θ.toBidAskMarket claimVal` is nested inside `InfraDist.fullIgnorance.toBidAskMarket claimVal`
(`finMin ≤ Θ.eval ≤ Θ.upperEval ≤ finMax`)! -/
theorem infraDist_prob_nested_fullIgnorance {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]
    {Φ : Type*} (Θ : InfraDist E) (hprob : ∀ i, (Θ.val i).IsProb) (claimVal : E → Φ → ℚ) :
    Nested (Θ.toBidAskMarket claimVal)
      ((InfraDist.fullIgnorance (E := E)).toBidAskMarket claimVal) := by
  intro _ φ
  let f : E → ℚ := fun e => claimVal e φ
  have hlo : finMin f ≤ Θ.eval f := by
    rw [InfraDist.le_eval_iff]
    intro i
    obtain ⟨hmass, hb⟩ := hprob i
    unfold AMeasure.mass at hmass
    unfold AMeasure.eval
    rw [hb, add_zero]
    calc finMin f = (∑ e : E, (Θ.val i).m e) * finMin f := by rw [hmass, one_mul]
      _ = ∑ e : E, (Θ.val i).m e * finMin f := Finset.sum_mul ..
      _ ≤ ∑ e : E, (Θ.val i).m e * f e :=
          Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (finMin_le f e) ((Θ.val i).m_nonneg e)
  have hhi : Θ.upperEval f ≤ finMax f := by
    unfold InfraDist.upperEval
    rw [finMax_le_iff]
    intro i
    obtain ⟨hmass, hb⟩ := hprob i
    unfold AMeasure.mass at hmass
    unfold AMeasure.eval
    rw [hb, add_zero]
    calc ∑ e : E, (Θ.val i).m e * f e
        ≤ ∑ e : E, (Θ.val i).m e * finMax f :=
          Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (le_finMax f e) ((Θ.val i).m_nonneg e)
      _ = (∑ e : E, (Θ.val i).m e) * finMax f := (Finset.sum_mul ..).symm
      _ = finMax f := by rw [hmass, one_mul]
  have hign_hi : (InfraDist.fullIgnorance (E := E)).upperEval f = finMax f := by
    unfold InfraDist.upperEval InfraDist.fullIgnorance
    dsimp only
    simp_rw [AMeasure.eval_dirac]
  change (InfraDist.fullIgnorance (E := E)).eval f ≤ Θ.eval f ∧
    Θ.upperEval f ≤ (InfraDist.fullIgnorance (E := E)).upperEval f
  rw [InfraDist.eval_fullIgnorance, hign_hi]
  exact ⟨hlo, hhi⟩

/-- **Bid-Ask LIA Tracks `fullIgnorance` Bounds**:
On a finite static world set `E`, ANY Bid-Ask Logical Inductor `M` must eventually satisfy
`M.bid n φ < fullIgnorance.upperEval + ε` and `fullIgnorance.eval - ε < M.ask n φ`! -/
theorem bidAsk_tracks_infraDist_fullIgnorance {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]
    {Φ : Type*} {eval : E → Φ → ℚ} {𝒯 : Set (Trader Φ ℚ)} {M : BidAskMarket Φ ℚ}
    (hLI : IsBidAskLogicalInductor (WorldStream.const (Set.univ : Set E)) eval 𝒯 M)
    (φ : Φ) {ε : ℚ} (hε : 0 < ε)
    (hmem_bid : shiftTrader 0
      (scaledTrader (fun n => ctsIndGt (ε / 2) (M.bid n φ)
          ((InfraDist.fullIgnorance (E := E)).upperEval (fun e => eval e φ) + ε / 2))
        (Finsupp.single φ (-1))) ∈ 𝒯)
    (hmem_ask : shiftTrader 0
      (scaledTrader (fun n => ctsIndLt (ε / 2) (M.ask n φ)
          ((InfraDist.fullIgnorance (E := E)).eval (fun e => eval e φ) - ε / 2))
        (Finsupp.single φ 1)) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N,
      M.bid n φ < (InfraDist.fullIgnorance (E := E)).upperEval (fun e => eval e φ) + ε ∧
      (InfraDist.fullIgnorance (E := E)).eval (fun e => eval e φ) - ε < M.ask n φ := by
  have hW : (WorldStream.const (Set.univ : Set E)).limit.Nonempty := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    exact ⟨e₀, Set.mem_iInter.mpr fun _ => Set.mem_univ e₀⟩
  have hign_hi : (InfraDist.fullIgnorance (E := E)).upperEval (fun e => eval e φ) =
      finMax (fun e => eval e φ) := by
    unfold InfraDist.upperEval InfraDist.fullIgnorance
    dsimp only; simp_rw [AMeasure.eval_dirac]
  obtain ⟨N₁, hN₁⟩ := bidAsk_eventually_bid_le hW hLI φ
    ((InfraDist.fullIgnorance (E := E)).upperEval (fun e => eval e φ)) 0
    (fun _ _ w _ => by rw [hign_hi]; exact le_finMax (fun e => eval e φ) w) hε hmem_bid
  obtain ⟨N₂, hN₂⟩ := bidAsk_eventually_ask_ge hW hLI φ
    ((InfraDist.fullIgnorance (E := E)).eval (fun e => eval e φ)) 0
    (fun _ _ w _ => by rw [InfraDist.eval_fullIgnorance]; exact finMin_le (fun e => eval e φ) w)
    hε hmem_ask
  exact ⟨max N₁ N₂, fun n hn =>
    ⟨hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)⟩⟩

/-- **Infra-LI × Nirvana-UDT 1.1 Synthesis (`bidAsk_nirvana_maximin_selects_udt11`)**:
For ANY finite policy-dependent `PolicyProblem P` with `HasFaithfulSupport P`, finite Nirvana
threshold `M_nirv`, and unique strict **UDT 1.1** optimal policy `πStar`:
if a family of Bid-Ask Logical Inductors `M_mkt : (O → Act) → BidAskMarket Φ ℚ` tracks the
purely **causal** Nirvana evaluation `(nirvanaFrame P M_nirv).eu π` (with `bid` tracking
`πStar`'s guaranteed worst-case payoff and every suboptimal policy `π ≠ πStar` bounded above by
`(nirvanaFrame P M_nirv).eu π` on `W.atDay n`, even under Knightian ambiguity!), then:
1. `πStar` is both `nirvanaFrame`-optimal and `P.IsUDT11`, AND
2. **Eventually Maximin (`bid`) strictly selects `πStar` over every suboptimal `π ≠ πStar`**! -/
theorem bidAsk_nirvana_maximin_selects_udt11
    {O Act E W_out : Type} [Fintype O] [DecidableEq O] [Fintype Act] [DecidableEq Act]
    [Nonempty Act] [Fintype E]
    (P : PolicyProblem O Act E W_out)
    (hfaith : HasFaithfulSupport P)
    {U_min U_max p_min M_nirv : ℚ}
    (hU : ∀ π' e, U_min ≤ P.util (P.world π' e) ∧ P.util (P.world π' e) ≤ U_max)
    (hp_pos : 0 < p_min)
    (hp_min : ∀ e, P.prior e = 0 ∨ p_min ≤ P.prior e)
    (hM_nirv : U_max - U_min ≤ p_min * (M_nirv - U_min))
    (πStar : O → Act)
    (hstrict : ∀ π : O → Act, π ≠ πStar → P.policyEU π < P.policyEU πStar)
    {Φ World : Type*}
    {WS : WorldStream World} (hWS : WS.limit.Nonempty) {eval : World → Φ → ℚ}
    {𝒯 : Set (Trader Φ ℚ)} (M_mkt : (O → Act) → BidAskMarket Φ ℚ)
    (hLI : ∀ π, IsBidAskLogicalInductor WS eval 𝒯 (M_mkt π))
    (util : (O → Act) → Φ) (t : ℕ)
    (hStar_bid : ∀ ε, 0 < ε → ∃ N, ∀ n ≥ N,
      (nirvanaFrame P M_nirv).eu πStar - ε < (M_mkt πStar).bid n (util πStar))
    (hsub_world : ∀ π, π ≠ πStar → ∀ n ≥ t, ∀ w ∈ WS.atDay n,
      eval w (util π) ≤ (nirvanaFrame P M_nirv).eu π)
    (hmem_bid : ∀ π, π ≠ πStar → ∀ ε, 0 < ε →
      shiftTrader t
        (scaledTrader
          (fun n => ctsIndGt (ε / 2) ((M_mkt π).bid n (util π))
            ((nirvanaFrame P M_nirv).eu π + ε / 2))
          (Finsupp.single (util π) (-1))) ∈ 𝒯) :
    P.IsUDT11 πStar ∧
    (nirvanaFrame P M_nirv).IsOpt πStar ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ π : O → Act, π ≠ πStar →
      (M_mkt π).bid n (util π) < (M_mkt πStar).bid n (util πStar) := by
  classical
  obtain ⟨heq, hiff⟩ :=
    nirvana_trick_exact_of_faithful P hfaith hU hp_pos hp_min hM_nirv
  have hudt : P.IsUDT11 πStar := by
    intro π
    by_cases h : π = πStar
    · subst h; exact le_rfl
    · exact (hstrict π h).le
  have hopt : (nirvanaFrame P M_nirv).IsOpt πStar := (hiff πStar).mpr hudt
  refine ⟨hudt, hopt, ?_⟩
  refine bidAsk_maximin_selects_optimal hWS M_mkt hLI util πStar
    ((nirvanaFrame P M_nirv).eu πStar) (fun π => (nirvanaFrame P M_nirv).eu π) t
    (fun π hne => by rw [heq π, heq πStar]; exact hstrict π hne)
    hStar_bid hsub_world hmem_bid

end InfraBridge

end Rati.LogicalInduction.InfraLI
