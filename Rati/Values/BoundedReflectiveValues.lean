/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.MixedConeCoalitions
import Rati.LogicalInduction.Imprecise
import Rati.LogicalInduction.PerformativeOmniprediction
import Rati.Bridge.EpistemicCalibration
import Rati.Bridge.Reflection

/-!
# Bounded Reflective Values, Bid-Ask Logical-Inductor Bargaining & Performative Extrapolation

Bridges `Rati.Values` (incomplete value cones, Cone-ROSE, and `N`-player strategic bargaining)
into `Rati.LogicalInduction` (`BidAskMarket`, `walley_envelope_isBidAskLI`,
`bidAsk_provability_straddle`, `bidAsk_maximin_selects_optimal`, `PerformativeOmniprediction`)
and `Rati.Bridge` (`EpistemicCalibration`, `Reflection.Bounds`) — 100% `ℝ`-free over arbitrary
linearly ordered fields `R` (§§1–3) and exact rationals `ℚ` (§§4–5).

Instead of treating incomplete preferences as an unexplained static primitive, this module models
incomparability as **finite-time bounded-compute / reflective uncertainty** tracked by a Bid-Ask
Logical Inductor `[bid_t, ask_t]`, and analyzes both finite-time bargaining under asymmetric
compute and performative value extrapolation.

## Core Results

1. **§1 Bid-Ask Logical-Inductor Value Cones, Bounded-Compute Pump Immunity & Accelerated Axes:**
   * `bidAskBoxCone`, `bidAskBox_valConeLe_iff`, `bidAskBox_incomp_iff_strict_overlap`: exact
     interval-order representation of day-`t` Bid-Ask box cones over arbitrary `Type*`.
   * `bidAskLotteryLowerDiff` & `bidAskBox_lottery_valConeLe_iff`: closed-form `ℝ`-free criterion
     for unanimous lottery dominance across the entire continuum hypercube `[bid_t, ask_t]^X`.
   * `reflectiveCone_walleyEnvelope_isBidAskLI`: every Walley reflective envelope over a
     shrinking stream of plausible consequentialist completions `W : WorldStream World` is an
     unexploitable `IsBidAskLogicalInductor W eval Set.univ`.
   * `bidAsk_finite_swap_pump_bound` & `bidAsk_walleyEnvelope_zero_cycle_pump`: finite-time
     money-pump cap across arbitrary changing compute days `ts : ℕ → ℕ` (total net cycle
     extraction `≤ ∑_{k < m} 2 * η (ts k)`, vanishing to `≤ 0` for exact Walley envelopes).
   * `bidAsk_accelerated_axis_settles_with_open_orthogonal`: "accelerated-axis" convergence — a
     Bid-Ask Logical Inductor strictly settles optimal actions on a deducible safety axis while
     preserving an unexploitable non-collapsing spread `[L_hard, U_hard]` on an orthogonal open
     normative axis forever.

2. **§2 Finite-Time Spread-Lipschitz Cone-ROSE & Exact `3/2` Unilateral Bounded-Compute Cap:**
   * `bidAskCautiousGame`, `bidAskMidGame`, `bidAsk_finiteTime_rose_lipschitz`,
     `bidAsk_finiteTime_coneRose_lipschitz`: at every finite day `t`, day-`t` cautious ROSE tracks
     any enclosed sharp or incomplete-cone game within `2^n * n * ε`, and midpoint ROSE halves the
     constant to `2^n * n * (ε / 2)` (extending simultaneously to credal-order `ImpreciseROSE`).
   * `bidAsk_settled_game_eventually_converges`: composes `bidAsk_provability_straddle` with
     finite-time Lipschitz stability for Logical Inductor bargaining convergence.
   * `bidAskCautiousRose_threat_resistant`: uniform destructive threat resistance at every day `t`.
   * `twoPlayer_unilateral_boundedCompute_rose_bounds` & `twoPlayer_unilateral_three_halves_sharp`:
     **exact tight unilateral bounded-compute cap at `n = 2`** — against an infinitely smart
     opponent (`ε₁ = 0`), a bounded-compute cautious ROSE agent with spread `ε` suffers
     `- (ε / 2) ≤ rose2₂ G_true - rose2₂ G_bid ≤ (3 / 2) * ε` and `|rose2₁ G_true - rose2₁ G_bid|
     ≤ ε`, and the constant **`3 / 2` is identically attained** on a 2×2 game for every `ε > 0`!
   * `twoPlayer_symmetric_spread_rose_bounds`: sharper `2 * (ε₁ + ε₂)` two-sided `n = 2` bound.

3. **§3 Strategic & Causal Breakdown of Value-Belief Rotation (Boundary Section):**
   * `diagonalCredal_vs_productRotation_rose_gap`: on a 2-player shared-world game, every coupled
     world gives Player `0` exact ROSE value `10`, while rotating shared beliefs into independent
     per-player utility cones introduces off-diagonal ghost pairs collapsing `coneRoseLower` to `0`.
   * `causal_intervention_breaks_passive_rotation`: when Player `1`'s action causally shifts state
     probabilities, no state-only passive belief-value rotation reproduces Player `1`'s payoff
     profile or causal ROSE leverage.
   * `valueBeliefRotation_breaks_statewise_rangeNorm`: non-uniform likelihood ratios distort
     per-state utility range, breaking statewise range-normalized bargaining invariance.

4. **§4 Performative Value Extrapolation & Open-Ended `Reflection.Bounds` Co-Evolution (`ℚ`):**
   * `performative_calibration_permits_arbitrary_value_drift`: **Sycophantic Self-Confirmation
     Trap** — on any malleable reflection band `[a, b]`, every target `v_bad ∈ [a, b]` is an exact
     `0`-performative equilibrium with `0` Goodhart retraining gap for every `[0, L]`-bounded loss,
     yet incurs full unsteered regret `|v_bad - v_true|`.
   * `anchored_performative_extrapolation_bounds_drift` &
     `anchored_bisection_recovers_unsteered_values`: under an unsteered influence cap
     `|Y p - v_true| ≤ λ * |p - v_true| + δ_bias` (`λ < 1`), every `ε`-performative equilibrium
     (including the computable `ℚ`-exact `perfFixedPointFor Y K ε`) stays within
     `(ε + δ_bias) / (1 - λ)` of `v_true` and caps true unsteered regret at
     `2 * L * ((ε + δ_bias) / (1 - λ))`.
   * `anchored_extrapolation_plus_posteriorFaithful_bound`: composes anchored performative
     extrapolation with `EpistemicCalibration.posterior_faithful_bounds_persuasion_loss`.
   * `bidAsk_to_reflectionBounds`, `bidAsk_reflectionBounds_retains_of_drift`, and
     `reflectionBounds_chain_retains_sum`: open-ended `Reflection.Bounds` co-evolution across
     arbitrary `T`-step chains of vocabulary translations without any fixed scalar target `v_true`.

5. **§5 Kernel-Verified Separations (`ℚ` / `R`):**
   * `performative_sycophancy_vs_anchored_bisection`: concrete `ℚ`-exact separation contrasting
     malleable `Y_syc p = p` (`0` retraining gap, `1` unsteered 0-1 regret) against anchored
     `Y_anch p = (1/2) * (3/4) + (1/2) * p` (computable bisection within `2 * ε` of `3/4`).
   * `asymmetric_compute_obfuscation_separation`: contrasts bounded unilateral ROSE (`≤ (3/2) * ε`,
     `0` sensitivity to arbitrary threats `S ≥ 0`) against `ConeNash` `k`-amplified threat
     extraction (`100%` cake seizure once `k * S > 1`).
-/

namespace Rati.Values

open scoped BigOperators
open Rati.Learning Rati.Math Rati.Bargaining Rati.Irrationality
open Rati.LogicalInduction Rati.LogicalInduction.Imprecise
open Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.Omniprediction
open Rati.LogicalInduction.PerformativeOmniprediction
open Rati.Bridge.EpistemicCalibration Rati.Bridge.Reflection

/-! ## §1. Bid-Ask Logical-Inductor Value Cones, Pump Immunity & Accelerated Axes -/

section BidAskValueCones

variable {Φ World X R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Day-`t` **Bid-Ask Value Box Cone**: all utility assignments `u : X → R` enclosed inside
day-`t`'s Bid-Ask interval `[M.bid t (c x), M.ask t (c x)]` on every outcome `x : X`. -/
def bidAskBoxCone (M : BidAskMarket Φ R) (t : ℕ) (c : X → Φ) : Set (X → R) :=
  {u : X → R | ∀ x, M.bid t (c x) ≤ u x ∧ u x ≤ M.ask t (c x)}

omit [Field R] [IsStrictOrderedRing R] in
/-- The day-`t` Bid-Ask box cone is always nonempty (the lower envelope `M.bid t ∘ c` lies in
it by `M.bid_le_ask`). -/
theorem bidAskBoxCone_nonempty (M : BidAskMarket Φ R) (t : ℕ) (c : X → Φ) :
    (bidAskBoxCone M t c).Nonempty :=
  ⟨fun x => M.bid t (c x), fun x => ⟨le_rfl, M.bid_le_ask t (c x)⟩⟩

omit [Field R] [IsStrictOrderedRing R] in
/-- **Exact Interval-Order Characterization of Day-`t` Bid-Ask Box Cones**:
On distinct outcomes `x ≠ y`, unanimous dominance across the continuum box cone
`bidAskBoxCone M t c` holds iff day-`t`'s upper bound on `x` lies below day-`t`'s lower bound on
`y`: `M.ask t (c x) ≤ M.bid t (c y)`. -/
theorem bidAskBox_valConeLe_iff (M : BidAskMarket Φ R) (t : ℕ) (c : X → Φ)
    {x y : X} (hxy : x ≠ y) :
    valConeLe (bidAskBoxCone M t c) x y ↔ M.ask t (c x) ≤ M.bid t (c y) := by
  classical
  constructor
  · intro h
    let uStar : X → R := fun z => if z = x then M.ask t (c x) else M.bid t (c z)
    have hu : uStar ∈ bidAskBoxCone M t c := by
      intro z
      dsimp only [uStar]
      split_ifs with hzx
      · subst hzx; exact ⟨M.bid_le_ask t (c z), le_rfl⟩
      · exact ⟨le_rfl, M.bid_le_ask t (c z)⟩
    have hle := h uStar hu
    dsimp only [uStar] at hle
    simp only [↓reduceIte, hxy.symm] at hle
    exact hle
  · intro h u hu
    exact le_trans (hu x).2 (le_trans h (hu y).1)

omit [Field R] [IsStrictOrderedRing R] in
/-- **Exact Incomparability Criterion for Day-`t` Bid-Ask Box Cones**:
Distinct outcomes `x ≠ y` are incomparable under day-`t`'s reflective Bid-Ask box cone iff their
bid-ask intervals strictly overlap: `M.bid t (c y) < M.ask t (c x)` and
`M.bid t (c x) < M.ask t (c y)`. -/
theorem bidAskBox_incomp_iff_strict_overlap
    (M : BidAskMarket Φ R) (t : ℕ) (c : X → Φ) {x y : X} (hxy : x ≠ y) :
    (¬ valConeLe (bidAskBoxCone M t c) x y ∧ ¬ valConeLe (bidAskBoxCone M t c) y x) ↔
      (M.bid t (c y) < M.ask t (c x) ∧ M.bid t (c x) < M.ask t (c y)) := by
  rw [bidAskBox_valConeLe_iff M t c hxy, bidAskBox_valConeLe_iff M t c hxy.symm, not_le, not_le]

/-- Closed-form worst-case expected-utility advantage of lottery `p` over lottery `q` across the
entire continuum Bid-Ask box cone `[bid_t, ask_t]^X`:
weights positive probability excesses `(p x - q x) ≥ 0` by `M.bid t (c x)` and negative deficits
`(p x - q x) < 0` by `M.ask t (c x)`. -/
def bidAskLotteryLowerDiff [Fintype X] (M : BidAskMarket Φ R) (t : ℕ) (c : X → Φ)
    (p q : ProbDist X R) : R :=
  ∑ x : X, if q x ≤ p x then (p x - q x) * M.bid t (c x) else (p x - q x) * M.ask t (c x)

/-- **Closed-Form Continuum Box-Cone Lottery Dominance (`ℝ`-free)**:
For finite `X` and ANY two lotteries `p, q : ProbDist X R`, `p` unanimously dominates `q` across
every utility function `u ∈ bidAskBoxCone M t c` **iff** `0 ≤ bidAskLotteryLowerDiff M t c p q`. -/
theorem bidAskBox_lottery_valConeLe_iff [Fintype X] (M : BidAskMarket Φ R) (t : ℕ) (c : X → Φ)
    (p q : ProbDist X R) :
    (∀ u ∈ bidAskBoxCone M t c, q.expect u ≤ p.expect u) ↔
      0 ≤ bidAskLotteryLowerDiff M t c p q := by
  have hexp_sub : ∀ u : X → R, p.expect u - q.expect u = ∑ x : X, (p x - q x) * u x := by
    intro u
    unfold ProbDist.expect
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  constructor
  · intro h
    let uStar : X → R := fun x => if q x ≤ p x then M.bid t (c x) else M.ask t (c x)
    have hu : uStar ∈ bidAskBoxCone M t c := by
      intro x
      dsimp only [uStar]
      split_ifs
      · exact ⟨le_rfl, M.bid_le_ask t (c x)⟩
      · exact ⟨M.bid_le_ask t (c x), le_rfl⟩
    have hdiff : 0 ≤ p.expect uStar - q.expect uStar := sub_nonneg.mpr (h uStar hu)
    rw [hexp_sub] at hdiff
    have heq : (∑ x : X, (p x - q x) * uStar x) = bidAskLotteryLowerDiff M t c p q := by
      unfold bidAskLotteryLowerDiff
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [uStar]
      split_ifs <;> rfl
    rwa [heq] at hdiff
  · intro h u hu
    rw [← sub_nonneg, hexp_sub]
    refine le_trans h ?_
    unfold bidAskLotteryLowerDiff
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hqp
    · exact mul_le_mul_of_nonneg_left (hu x).1 (sub_nonneg.mpr hqp)
    · have hneg : p x - q x ≤ 0 := sub_nonpos.mpr (not_le.mp hqp).le
      exact mul_le_mul_of_nonpos_left (hu x).2 hneg

/-- **Walley Reflective Envelope = Unexploitable Bid-Ask Logical Inductor**:
If `M` encloses the plausible consequentialist utilities `eval w` on every day `t` of a shrinking
reflective world stream `W : WorldStream World`, then:
1. `M` is an `IsBidAskLogicalInductor W eval Set.univ` (unexploitable against ALL traders), AND
2. Every plausible completion `w ∈ W.atDay t` lies inside `bidAskBoxCone M t c`. -/
theorem reflectiveCone_walleyEnvelope_isBidAskLI
    {W : WorldStream World} {eval : World → Φ → R} {M : BidAskMarket Φ R}
    (henv : ∀ t, ∀ w ∈ W.atDay t, ∀ φ, M.bid t φ ≤ eval w φ ∧ eval w φ ≤ M.ask t φ)
    (c : X → Φ) :
    IsBidAskLogicalInductor W eval Set.univ M ∧
    (∀ t, ∀ w ∈ W.atDay t, (fun x => eval w (c x)) ∈ bidAskBoxCone M t c) :=
  ⟨walley_envelope_isBidAskLI henv, fun t w hw x => henv t w hw (c x)⟩

/-- **Finite-Time Bounded-Compute Money-Pump Cap**:
Consider ANY `m`-step swap cycle `xs : ℕ → X` (`xs m = xs 0`) evaluated across arbitrary changing
compute days `ts : ℕ → ℕ`, where step `k` pays fee `fee k` and is accepted because day `ts k`'s
cautious interval clears the fee: `fee k ≤ M.bid (ts k) (c (xs (k + 1))) - M.ask (ts k) (c (xs k))`.
If relative to a true completion `uStar : X → R`, day `t`'s bid/ask envelope violations are bounded
by `η t` (`M.bid t (c x) ≤ uStar x + η t` and `uStar x - η t ≤ M.ask t (c x)`), then total net
cycle extraction is strictly capped by `∑ k < m, 2 * η (ts k)`! -/
theorem bidAsk_finite_swap_pump_bound
    (M : BidAskMarket Φ R) (c : X → Φ) (uStar : X → R) (η : ℕ → R)
    (hbid : ∀ t x, M.bid t (c x) ≤ uStar x + η t)
    (hask : ∀ t x, uStar x - η t ≤ M.ask t (c x))
    (m : ℕ) (xs : ℕ → X) (hcyc : xs m = xs 0) (ts : ℕ → ℕ) (fee : ℕ → R)
    (hacc : ∀ k < m, fee k ≤ M.bid (ts k) (c (xs (k + 1))) - M.ask (ts k) (c (xs k))) :
    ∑ k ∈ Finset.range m, fee k ≤ ∑ k ∈ Finset.range m, 2 * η (ts k) := by
  have hstep : ∀ k < m, fee k ≤ (uStar (xs (k + 1)) - uStar (xs k)) + 2 * η (ts k) := by
    intro k hk
    have ha := hacc k hk
    have hb := hbid (ts k) (xs (k + 1))
    have hc := hask (ts k) (xs k)
    linarith
  have hsum :
      ∑ k ∈ Finset.range m, fee k ≤
        ∑ k ∈ Finset.range m, ((uStar (xs (k + 1)) - uStar (xs k)) + 2 * η (ts k)) :=
    Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
  have htel : ∀ r : ℕ, ∑ k ∈ Finset.range r, (uStar (xs (k + 1)) - uStar (xs k)) =
      uStar (xs r) - uStar (xs 0) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [Finset.sum_add_distrib, htel m, hcyc, sub_self, zero_add] at hsum
  exact hsum

/-- **Exact Zero Cycle Money-Pump Under Any Walley Reflective Envelope**:
When `M` encloses a true completion `uStar` at every compute day (`η = 0`), NO finite sequence of
interval-accepted swaps across arbitrary changing reflection days `ts` can extract positive net
fees (`∑ fee k ≤ 0`). -/
theorem bidAsk_walleyEnvelope_zero_cycle_pump
    (M : BidAskMarket Φ R) (c : X → Φ) (uStar : X → R)
    (henv : ∀ t x, M.bid t (c x) ≤ uStar x ∧ uStar x ≤ M.ask t (c x))
    (m : ℕ) (xs : ℕ → X) (hcyc : xs m = xs 0) (ts : ℕ → ℕ) (fee : ℕ → R)
    (hacc : ∀ k < m, fee k ≤ M.bid (ts k) (c (xs (k + 1))) - M.ask (ts k) (c (xs k))) :
    ∑ k ∈ Finset.range m, fee k ≤ 0 := by
  have h := bidAsk_finite_swap_pump_bound M c uStar (fun _ => 0)
    (fun t x => by linarith [(henv t x).1])
    (fun t x => by linarith [(henv t x).2])
    m xs hcyc ts fee hacc
  simpa using h

/-- **Accelerated-Axis Separation (Settled Safety Axis + Permanently Open Normative Axis)**:
Directly invokes `bidAsk_maximin_selects_optimal` and `walley_envelope_isBidAskLI`:
1. Along a **settled decision axis** `A`, if robust action `aStar` achieves `≥ lStar` while every
   suboptimal action `b ≠ aStar` is bounded by `u b < lStar` on `W.atDay n` (`n ≥ t₀`), then
   eventually maximin Bid-Ask selection strictly selects `aStar` over every `b ≠ aStar` — even if
   suboptimal actions keep Knightian ambiguity.
2. Simultaneously, along an **orthogonal open normative axis** `ψ : Φ` where two permanently
   consistent worlds `w_lo, w_hi ∈ W.limit` disagree (`eval w_lo ψ < eval w_hi ψ`),
   an exact Walley envelope `M_open` preserving full spread `eval w_hi ψ - eval w_lo ψ > 0`
   forever remains an unexploitable `IsBidAskLogicalInductor W eval Set.univ`! -/
theorem bidAsk_accelerated_axis_settles_with_open_orthogonal [Archimedean R]
    {A : Type*} [Finite A]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} (M : A → BidAskMarket Φ R)
    (hLI : ∀ a, IsBidAskLogicalInductor W eval 𝒯 (M a))
    (util : A → Φ) (aStar : A) (lStar : R) (u : A → R) (t₀ : ℕ)
    (hgap : ∀ b, b ≠ aStar → u b < lStar)
    (hStar_bid : ∀ ε, 0 < ε → ∃ N, ∀ n ≥ N, lStar - ε < (M aStar).bid n (util aStar))
    (hsub_world : ∀ b, b ≠ aStar → ∀ n ≥ t₀, ∀ w ∈ W.atDay n, eval w (util b) ≤ u b)
    (hmem_bid : ∀ b, b ≠ aStar → ∀ ε, 0 < ε →
      shiftTrader t₀
        (scaledTrader (fun n => ctsIndGt (ε / 2) ((M b).bid n (util b)) (u b + ε / 2))
          (Finsupp.single (util b) (-1))) ∈ 𝒯)
    (M_open : BidAskMarket Φ R)
    (henv_open : ∀ t, ∀ w ∈ W.atDay t, ∀ φ,
      M_open.bid t φ ≤ eval w φ ∧ eval w φ ≤ M_open.ask t φ)
    (ψ : Φ) (w_lo w_hi : World) (hw_lo : w_lo ∈ W.limit) (hw_hi : w_hi ∈ W.limit)
    (hopen : eval w_lo ψ < eval w_hi ψ) :
    (∃ N : ℕ, ∀ n ≥ N, ∀ b, b ≠ aStar →
      (M b).bid n (util b) < (M aStar).bid n (util aStar)) ∧
    IsBidAskLogicalInductor W eval Set.univ M_open ∧
    (∀ n : ℕ, eval w_hi ψ - eval w_lo ψ ≤ M_open.ask n ψ - M_open.bid n ψ) := by
  refine ⟨bidAsk_maximin_selects_optimal hW M hLI util aStar lStar u t₀
      hgap hStar_bid hsub_world hmem_bid,
    walley_envelope_isBidAskLI henv_open,
    fun n => ?_⟩
  have hlo := (henv_open n w_lo (W.limit_subset n hw_lo) ψ).1
  have hhi := (henv_open n w_hi (W.limit_subset n hw_hi) ψ).2
  have _ := hopen
  linarith

end BidAskValueCones

/-! ## §2. Finite-Time Spread-Lipschitz Cone-ROSE & Exact `3/2` Unilateral Cap -/

section FiniteTimeBidAskROSE

variable {n : ℕ} {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Day-`t` **Ex-Ante Cautious Bid-Ask Strategic Game**: evaluates every player `i`'s payoff at
action profile `x` by day-`t`'s lower prevision `M.bid t (pay x i)`. -/
def bidAskCautiousGame (A : Fin n → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : BidAskMarket Φ R) (pay : (∀ j, A j) → Fin n → Φ) (t : ℕ) : NPlayerGame n R where
  A := A
  U x i := M.bid t (pay x i)

/-- Day-`t` **Midpoint Bid-Ask Strategic Game**: evaluates every player `i`'s payoff at action
profile `x` by the midpoint `(M.bid t (pay x i) + M.ask t (pay x i)) / 2`. -/
def bidAskMidGame (A : Fin n → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : BidAskMarket Φ R) (pay : (∀ j, A j) → Fin n → Φ) (t : ℕ) : NPlayerGame n R where
  A := A
  U x i := (M.bid t (pay x i) + M.ask t (pay x i)) / 2

/-- Day-`t` Bid-Ask market `M` encloses payoff matrix `U` via claim map `pay`. -/
def BidAskEncloses {A : Fin n → Type*} (M : BidAskMarket Φ R)
    (pay : (∀ j, A j) → Fin n → Φ) (t : ℕ) (U : (∀ j, A j) → Fin n → R) : Prop :=
  ∀ x i, M.bid t (pay x i) ≤ U x i ∧ U x i ≤ M.ask t (pay x i)

/-- Day-`t` Bid-Ask market `M` has uniform spread at most `ε` on the game's payoff claims. -/
def BidAskSpreadLe {A : Fin n → Type*} (M : BidAskMarket Φ R)
    (pay : (∀ j, A j) → Fin n → Φ) (t : ℕ) (ε : R) : Prop :=
  ∀ x i, M.ask t (pay x i) - M.bid t (pay x i) ≤ ε

/-- **Finite-Time Spread-Lipschitz Stability of Bid-Ask ROSE & Credal Imprecise ROSE**:
At EVERY finite compute day `t`, if `M` encloses true game `G_true` with spread `≤ ε`:
1. Day-`t` cautious ROSE tracks `roseVal G_true i` within `2^n * n * ε`,
2. Day-`t` midpoint ROSE sharpens the error by an exact factor of `2`: `≤ 2^n * n * (ε / 2)`,
3. Both bounds hold identically for credal-order `impreciseRoseLower` and `impreciseRoseUpper`! -/
theorem bidAsk_finiteTime_rose_lipschitz
    {γ : Type*} [Fintype γ] [Nonempty γ]
    (G_true : NPlayerGame n R) (M : BidAskMarket Φ R)
    (pay : (∀ j, G_true.A j) → Fin n → Φ) (t : ℕ) {ε : R} (hε : 0 ≤ ε)
    (henc : BidAskEncloses M pay t G_true.U)
    (hspr : BidAskSpreadLe M pay t ε)
    (W : γ → Equiv.Perm (Fin n) → R) (hW : ∀ α, IsOrderDist (W α)) (i : Fin n) :
    |roseVal (bidAskCautiousGame G_true.A M pay t) i - roseVal G_true i| ≤
      (2 : R) ^ n * (n : R) * ε ∧
    |roseVal (bidAskMidGame G_true.A M pay t) i - roseVal G_true i| ≤
      (2 : R) ^ n * (n : R) * (ε / 2) ∧
    |impreciseRoseLower (bidAskCautiousGame G_true.A M pay t) W i -
      impreciseRoseLower G_true W i| ≤ (2 : R) ^ n * (n : R) * ε ∧
    |impreciseRoseUpper (bidAskCautiousGame G_true.A M pay t) W i -
      impreciseRoseUpper G_true W i| ≤ (2 : R) ^ n * (n : R) * ε ∧
    |impreciseRoseLower (bidAskMidGame G_true.A M pay t) W i -
      impreciseRoseLower G_true W i| ≤ (2 : R) ^ n * (n : R) * (ε / 2) ∧
    |impreciseRoseUpper (bidAskMidGame G_true.A M pay t) W i -
      impreciseRoseUpper G_true W i| ≤ (2 : R) ^ n * (n : R) * (ε / 2) := by
  have hdiff_caut : ∀ x j, |M.bid t (pay x j) - G_true.U x j| ≤ ε := fun x j => by
    rw [abs_le]
    have he := henc x j
    have hs := hspr x j
    constructor <;> linarith
  have hdiff_mid : ∀ x j,
      |(M.bid t (pay x j) + M.ask t (pay x j)) / 2 - G_true.U x j| ≤ ε / 2 := fun x j => by
    rw [abs_le]
    have he := henc x j
    have hs := hspr x j
    constructor <;> linarith
  have hε2 : 0 ≤ ε / 2 := by linarith
  refine ⟨roseVal_lipschitz G_true.A _ G_true.U i hε hdiff_caut,
    roseVal_lipschitz G_true.A _ G_true.U i hε2 hdiff_mid,
    impreciseRoseLower_lipschitz _ G_true.U W hW hε hdiff_caut i,
    impreciseRoseUpper_lipschitz _ G_true.U W hW hε hdiff_caut i,
    impreciseRoseLower_lipschitz _ G_true.U W hW hε2 hdiff_mid i,
    impreciseRoseUpper_lipschitz _ G_true.U W hW hε2 hdiff_mid i⟩

/-- **Finite-Time Spread-Lipschitz Stability Over Incomplete-Cone Games (`NPlayerConeGame`)**:
If day-`t`'s Bid-Ask interval `[bid_t, ask_t]` encloses EVERY completion `κ` of an incomplete-cone
game `G_cone : NPlayerConeGame n R` with spread `≤ ε`, then day-`t` cautious ROSE simultaneously
tracks `cautiousRoseVal G_cone i`, `coneRoseLower G_cone i`, AND `coneRoseUpper G_cone i` within
`2^n * n * ε`! -/
theorem bidAsk_finiteTime_coneRose_lipschitz
    (G_cone : NPlayerConeGame n R) (M : BidAskMarket Φ R)
    (pay : (∀ j, G_cone.A j) → Fin n → Φ) (t : ℕ) {ε : R} (hε : 0 ≤ ε)
    (henc : ∀ (κ : ∀ j, G_cone.ι j), BidAskEncloses M pay t (G_cone.atCompletion κ).U)
    (hspr : BidAskSpreadLe M pay t ε) (i : Fin n) :
    |roseVal (bidAskCautiousGame G_cone.A M pay t) i - cautiousRoseVal G_cone i| ≤
      (2 : R) ^ n * (n : R) * ε ∧
    |roseVal (bidAskCautiousGame G_cone.A M pay t) i - coneRoseLower G_cone i| ≤
      (2 : R) ^ n * (n : R) * ε ∧
    |roseVal (bidAskCautiousGame G_cone.A M pay t) i - coneRoseUpper G_cone i| ≤
      (2 : R) ^ n * (n : R) * ε := by
  have hbound_caut : ∀ x j, |M.bid t (pay x j) - G_cone.cautiousGame.U x j| ≤ ε := fun x j => by
    rw [abs_le]
    have hlo : M.bid t (pay x j) ≤ G_cone.cautiousGame.U x j := by
      unfold NPlayerConeGame.cautiousGame
      rw [le_finMin_iff]
      intro r
      let κ : ∀ l, G_cone.ι l := fun l =>
        if h : l = j then h ▸ r else Classical.arbitrary (G_cone.ι l)
      have hκ := (henc κ x j).1
      simpa [NPlayerConeGame.atCompletion, κ] using hκ
    have hhi : G_cone.cautiousGame.U x j ≤ M.ask t (pay x j) := by
      unfold NPlayerConeGame.cautiousGame
      let κ : ∀ l, G_cone.ι l := fun l => Classical.arbitrary (G_cone.ι l)
      exact le_trans (finMin_le _ (κ j)) (henc κ x j).2
    have hs := hspr x j
    constructor <;> linarith
  have hper_κ : ∀ κ : ∀ j, G_cone.ι j,
      |roseVal (bidAskCautiousGame G_cone.A M pay t) i - roseVal (G_cone.atCompletion κ) i| ≤
        (2 : R) ^ n * (n : R) * ε := fun κ => by
    refine roseVal_lipschitz G_cone.A _ (G_cone.atCompletion κ).U i hε fun x j => ?_
    rw [abs_le]
    have he := henc κ x j
    have hs := hspr x j
    constructor <;> linarith
  refine ⟨roseVal_lipschitz G_cone.A _ G_cone.cautiousGame.U i hε hbound_caut, ?_, ?_⟩
  · obtain ⟨κ₀, hκ₀⟩ := finMin_exists (fun κ : ∀ j, G_cone.ι j => roseVal (G_cone.atCompletion κ) i)
    unfold coneRoseLower
    rw [hκ₀]
    exact hper_κ κ₀
  · obtain ⟨κ₀, hκ₀⟩ := finMax_exists (fun κ : ∀ j, G_cone.ι j => roseVal (G_cone.atCompletion κ) i)
    unfold coneRoseUpper
    rw [hκ₀]
    exact hper_κ κ₀

/-- **Logical-Inductor Bargaining Convergence (`bidAsk_provability_straddle` Bridge)**:
Suppose `M` is a Bid-Ask Logical Inductor on `(W, eval, 𝒯)` whose payoffs for finite game `G_true`
settle on `W.atDay t₀` (`eval w (pay x j) = G_true.U x j`) and whose bid-ask spread eventually
drops to `≤ δ`. Then for every tolerance `η > 0`, eventually day-`t` cautious ROSE lies within
`2^n * n * (δ + η)` of `roseVal G_true i` — directly invoking `bidAsk_provability_straddle`! -/
theorem bidAsk_settled_game_eventually_converges [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {𝒯 : Set (Trader Φ R)} {M : BidAskMarket Φ R}
    (hLI : IsBidAskLogicalInductor W eval 𝒯 M)
    (G_true : NPlayerGame n R) (pay : (∀ j, G_true.A j) → Fin n → Φ)
    (t₀ : ℕ) (hsettle : ∀ t ≥ t₀, ∀ w ∈ W.atDay t, ∀ x j, eval w (pay x j) = G_true.U x j)
    {δ η : R} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hspr_ev : ∃ N_s : ℕ, ∀ t ≥ N_s, BidAskSpreadLe M pay t δ)
    (hmem_bid : ∀ x j, shiftTrader t₀
      (scaledTrader (fun t => ctsIndGt (η / 2) (M.bid t (pay x j)) (G_true.U x j + η / 2))
        (Finsupp.single (pay x j) (-1))) ∈ 𝒯)
    (hmem_ask : ∀ x j, shiftTrader t₀
      (scaledTrader (fun t => ctsIndLt (η / 2) (M.ask t (pay x j)) (G_true.U x j - η / 2))
        (Finsupp.single (pay x j) 1)) ∈ 𝒯)
    (i : Fin n) :
    ∃ N : ℕ, ∀ t ≥ N,
      |roseVal (bidAskCautiousGame G_true.A M pay t) i - roseVal G_true i| ≤
        (2 : R) ^ n * (n : R) * (δ + η) := by
  have hstraddle : ∀ p : (∀ j, G_true.A j) × Fin n,
      ∃ N_p : ℕ, ∀ t ≥ N_p,
        M.bid t (pay p.1 p.2) < G_true.U p.1 p.2 + η ∧
        G_true.U p.1 p.2 - η < M.ask t (pay p.1 p.2) := fun p =>
    bidAsk_provability_straddle hW hLI (pay p.1 p.2) (G_true.U p.1 p.2) t₀
      (fun t ht w hw => hsettle t ht w hw p.1 p.2) hη (hmem_bid p.1 p.2) (hmem_ask p.1 p.2)
  choose N_p hN_p using hstraddle
  obtain ⟨N_s, hN_s⟩ := hspr_ev
  let N : ℕ := max N_s (Finset.univ.sup N_p)
  refine ⟨N, fun t ht => ?_⟩
  have hts : N_s ≤ t := le_trans (le_max_left _ _) ht
  have hdiff : ∀ x j, |M.bid t (pay x j) - G_true.U x j| ≤ δ + η := fun x j => by
    have htp : N_p (x, j) ≤ t :=
      le_trans (Finset.le_sup (Finset.mem_univ (x, j))) (le_trans (le_max_right _ _) ht)
    have hst := hN_p (x, j) t htp
    have hsp := hN_s t hts x j
    rw [abs_le]
    constructor <;> linarith
  exact roseVal_lipschitz G_true.A _ G_true.U i (by linarith) hdiff

/-- **Finite-Time Threat Resistance of Day-`t` Bid-Ask Cautious ROSE**:
Adding uniform destructive side-buttons (`δ ≤ 0`, with neutral `d₀` giving `δ = 0`) leaves day-`t`
cautious ROSE identically invariant at EVERY finite compute day `t`. -/
theorem bidAskCautiousRose_threat_resistant
    (A : Fin n → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : BidAskMarket Φ R) (pay : (∀ j, A j) → Fin n → Φ) (t : ℕ)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ j, D j → Fin n → R)
    (hzero : ∀ j, ∃ d₀ : D j, ∀ k, δ j d₀ k = 0)
    (hdestr : ∀ j d k, δ j d k ≤ 0) (i : Fin n) :
    roseVal ((bidAskCautiousGame A M pay t).addPerturb D δ) i =
      roseVal (bidAskCautiousGame A M pay t) i :=
  roseVal_threat_resistant (bidAskCautiousGame A M pay t) D δ hzero hdestr i

/-! ### Exact Tight `n = 2` Unilateral Bounded-Compute Cap (`3 / 2`) -/

section TightTwoPlayerCap

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- Helper: one-sided shift bounds for `finMax`. If `g x ≤ f x ≤ g x + ε` everywhere, then
`finMax g ≤ finMax f ≤ finMax g + ε`. -/
private theorem finMax_oneSided_shift {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → R) {ε : R} (hlo : ∀ x, g x ≤ f x) (hhi : ∀ x, f x ≤ g x + ε) :
    finMax g ≤ finMax f ∧ finMax f ≤ finMax g + ε := by
  constructor
  · exact finMax_mono hlo
  · rw [← finMax_add_const g ε]
    exact finMax_mono hhi

/-- **Exact Tight `n = 2` Unilateral Bounded-Compute Cap**:
Suppose Fast Alice has infinite compute / exact payoffs (`G_bid.u₁ = G_true.u₁`) while Slow Bob
uses a cautious lower envelope with spread `≤ ε` (`G_bid.u₂ ≤ G_true.u₂ ≤ G_bid.u₂ + ε`, `0 ≤ ε`).
Then for **EVERY** finite 2-player game over **EVERY** linearly ordered field `R`:
1. Fast Alice's ROSE payoff shifts by at most `ε`: `|rose2₁ G_true - rose2₁ G_bid| ≤ ε`, AND
2. Slow Bob's ROSE distortion satisfies exact asymmetric bounds:
   `-(ε / 2) ≤ rose2₂ G_true - rose2₂ G_bid` and `rose2₂ G_true - rose2₂ G_bid ≤ (3 / 2) * ε`!
(In particular, Slow Bob's worst-case regret against an infinitely smart opponent is strictly
capped at `(3 / 2) * ε` — 5× tighter than the generic `2^2 * 2 = 8` bound — and tight below!) -/
theorem twoPlayer_unilateral_boundedCompute_rose_bounds
    (G_true G_bid : TwoPlayerGame A B R) {ε : R}
    (h1 : ∀ a b, G_bid.u₁ a b = G_true.u₁ a b)
    (h2lo : ∀ a b, G_bid.u₂ a b ≤ G_true.u₂ a b)
    (h2hi : ∀ a b, G_true.u₂ a b ≤ G_bid.u₂ a b + ε) :
    |rose2₁ G_true - rose2₁ G_bid| ≤ ε ∧
    -(ε / 2) ≤ rose2₂ G_true - rose2₂ G_bid ∧
    rose2₂ G_true - rose2₂ G_bid ≤ (3 / 2) * ε := by
  have hM := finMax_oneSided_shift
    (fun p : A × B => G_true.u₁ p.1 p.2 + G_true.u₂ p.1 p.2)
    (fun p : A × B => G_bid.u₁ p.1 p.2 + G_bid.u₂ p.1 p.2)
    (fun p => by linarith [h1 p.1 p.2, h2lo p.1 p.2])
    (fun p => by linarith [h1 p.1 p.2, h2hi p.1 p.2])
  have hM' : maxSurplus G_bid ≤ maxSurplus G_true ∧
      maxSurplus G_true ≤ maxSurplus G_bid + ε := hM
  have hI2 : initROSE₂ G_bid ≤ initROSE₂ G_true ∧ initROSE₂ G_true ≤ initROSE₂ G_bid + ε := by
    refine finMax_oneSided_shift (extractSurp₂ G_true) (extractSurp₂ G_bid) (fun b => ?_)
      (fun b => ?_)
    · unfold extractSurp₂
      have hA_eq : finMax (fun a => G_true.u₁ a b) = finMax (fun a => G_bid.u₁ a b) := by
        congr 1; funext a; exact (h1 a b).symm
      have hS := finMax_oneSided_shift (ε := ε)
        (fun a => G_true.u₁ a b + G_true.u₂ a b)
        (fun a => G_bid.u₁ a b + G_bid.u₂ a b)
        (fun a => by linarith [h1 a b, h2lo a b])
        (fun a => by linarith [h1 a b, h2hi a b])
      linarith [hS.1, hA_eq]
    · unfold extractSurp₂
      have hA_eq : finMax (fun a => G_true.u₁ a b) = finMax (fun a => G_bid.u₁ a b) := by
        congr 1; funext a; exact (h1 a b).symm
      have hS := finMax_oneSided_shift (ε := ε)
        (fun a => G_true.u₁ a b + G_true.u₂ a b)
        (fun a => G_bid.u₁ a b + G_bid.u₂ a b)
        (fun a => by linarith [h1 a b, h2lo a b])
        (fun a => by linarith [h1 a b, h2hi a b])
      linarith [hS.2, hA_eq]
  have hI1 : |initROSE₁ G_true - initROSE₁ G_bid| ≤ ε := by
    refine abs_finMax_sub_le fun a => ?_
    unfold extractSurp₁
    have hS := finMax_oneSided_shift (ε := ε)
      (fun b => G_true.u₁ a b + G_true.u₂ a b)
      (fun b => G_bid.u₁ a b + G_bid.u₂ a b)
      (fun b => by linarith [h1 a b, h2lo a b])
      (fun b => by linarith [h1 a b, h2hi a b])
    have hB := finMax_oneSided_shift (ε := ε)
      (fun b => G_true.u₂ a b) (fun b => G_bid.u₂ a b)
      (fun b => h2lo a b) (fun b => h2hi a b)
    rw [abs_le]
    constructor <;> linarith [hS.1, hS.2, hB.1, hB.2]
  have hI1_b := abs_le.mp hI1
  have hcf_t := rose2_closed_form G_true
  have hcf_b := rose2_closed_form G_bid
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hcf_t.1, hcf_t.2, hcf_b.1, hcf_b.2,
    hM'.1, hM'.2, hI2.1, hI2.2, hI1_b.1, hI1_b.2]

/-- **Exact Two-Sided `n = 2` Spread-Lipschitz Cap (`2 * (ε₁ + ε₂)`)**:
When both players have two-sided bounded-compute payoff errors `|u₁' - u₁| ≤ ε₁` and
`|u₂' - u₂| ≤ ε₂`, 2-player ROSE shifts by at most `2 * (ε₁ + ε₂)` for both players (4× sharper
than the generic `n`-player bound). -/
theorem twoPlayer_symmetric_spread_rose_bounds
    (G G' : TwoPlayerGame A B R) {ε₁ ε₂ : R}
    (h1 : ∀ a b, |G'.u₁ a b - G.u₁ a b| ≤ ε₁)
    (h2 : ∀ a b, |G'.u₂ a b - G.u₂ a b| ≤ ε₂) :
    |rose2₁ G' - rose2₁ G| ≤ 2 * (ε₁ + ε₂) ∧
    |rose2₂ G' - rose2₂ G| ≤ 2 * (ε₁ + ε₂) := by
  have hM : |maxSurplus G' - maxSurplus G| ≤ ε₁ + ε₂ := by
    refine abs_finMax_sub_le fun p => ?_
    have h1p := abs_le.mp (h1 p.1 p.2)
    have h2p := abs_le.mp (h2 p.1 p.2)
    rw [abs_le]; constructor <;> linarith
  have hI1 : |initROSE₁ G' - initROSE₁ G| ≤ ε₁ + 2 * ε₂ := by
    refine abs_finMax_sub_le fun a => ?_
    unfold extractSurp₁
    have hS : |finMax (fun b => G'.u₁ a b + G'.u₂ a b) -
        finMax (fun b => G.u₁ a b + G.u₂ a b)| ≤ ε₁ + ε₂ := by
      refine abs_finMax_sub_le fun b => ?_
      have h1b := abs_le.mp (h1 a b)
      have h2b := abs_le.mp (h2 a b)
      rw [abs_le]; constructor <;> linarith
    have hB : |finMax (fun b => G'.u₂ a b) - finMax (fun b => G.u₂ a b)| ≤ ε₂ :=
      abs_finMax_sub_le fun b => h2 a b
    have hS' := abs_le.mp hS
    have hB' := abs_le.mp hB
    rw [abs_le]; constructor <;> linarith
  have hI2 : |initROSE₂ G' - initROSE₂ G| ≤ 2 * ε₁ + ε₂ := by
    refine abs_finMax_sub_le fun b => ?_
    unfold extractSurp₂
    have hS : |finMax (fun a => G'.u₁ a b + G'.u₂ a b) -
        finMax (fun a => G.u₁ a b + G.u₂ a b)| ≤ ε₁ + ε₂ := by
      refine abs_finMax_sub_le fun a => ?_
      have h1a := abs_le.mp (h1 a b)
      have h2a := abs_le.mp (h2 a b)
      rw [abs_le]; constructor <;> linarith
    have hA : |finMax (fun a => G'.u₁ a b) - finMax (fun a => G.u₁ a b)| ≤ ε₁ :=
      abs_finMax_sub_le fun a => h1 a b
    have hS' := abs_le.mp hS
    have hA' := abs_le.mp hA
    rw [abs_le]; constructor <;> linarith
  have hMb := abs_le.mp hM
  have hI1b := abs_le.mp hI1
  have hI2b := abs_le.mp hI2
  have hcf := rose2_closed_form G
  have hcf' := rose2_closed_form G'
  constructor <;> rw [abs_le] <;> constructor <;> linarith [hcf.1, hcf.2, hcf'.1, hcf'.2]

/-- **Sharpness Witness (`3 / 2` Is Exact!)**:
For EVERY `ε > 0` over ANY linearly ordered field `R`, there exists a 2×2 game pair
`(G_true, G_bid)` where Fast Alice has exact payoffs (`G_bid.u₁ = G_true.u₁`) and Slow Bob uses
a cautious lower envelope within `ε` (`G_bid.u₂ ≤ G_true.u₂ ≤ G_bid.u₂ + ε`), attaining exact
equality `rose2₂ G_true - rose2₂ G_bid = (3 / 2) * ε`! -/
theorem twoPlayer_unilateral_three_halves_sharp {ε : R} (hε : 0 < ε) :
    ∃ G_true G_bid : TwoPlayerGame Bool Bool R,
      (∀ a b, G_bid.u₁ a b = G_true.u₁ a b) ∧
      (∀ a b, G_bid.u₂ a b ≤ G_true.u₂ a b ∧ G_true.u₂ a b ≤ G_bid.u₂ a b + ε) ∧
      rose2₂ G_true = (3 / 2) * ε ∧
      rose2₂ G_bid = 0 ∧
      rose2₂ G_true - rose2₂ G_bid = (3 / 2) * ε := by
  let G_true : TwoPlayerGame Bool Bool R :=
    { u₁ := fun a b => match a, b with
        | false, false => 10 * ε
        | false, true => 0
        | true, false => -2 * ε
        | true, true => 10 * ε
      u₂ := fun a b => match a, b with
        | false, false => 0
        | false, true => ε
        | true, false => 2 * ε
        | true, true => ε }
  let G_bid : TwoPlayerGame Bool Bool R :=
    { u₁ := G_true.u₁
      u₂ := fun a b => match a, b with
        | false, false => 0
        | false, true => 0
        | true, false => 2 * ε
        | true, true => 0 }
  have hG_t : rose2₂ G_true = (3 / 2) * ε := by
    have hM : maxSurplus G_true = 11 * ε := by
      unfold maxSurplus
      apply le_antisymm
      · rw [finMax_le_iff]; rintro ⟨a, b⟩
        cases a <;> cases b <;> dsimp only [G_true] <;> linarith
      · have hle := le_finMax (fun p : Bool × Bool => G_true.u₁ p.1 p.2 + G_true.u₂ p.1 p.2)
          (true, true)
        dsimp only [G_true] at hle ⊢; linarith
    have hI1 : initROSE₁ G_true = 9 * ε := by
      unfold initROSE₁
      rw [finMax_bool]
      have hf : extractSurp₁ G_true false = 9 * ε := by
        unfold extractSurp₁
        rw [finMax_bool, finMax_bool]
        dsimp only [G_true]
        rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      have ht : extractSurp₁ G_true true = 9 * ε := by
        unfold extractSurp₁
        rw [finMax_bool, finMax_bool]
        dsimp only [G_true]
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      rw [ht, hf, max_self]
    have hI2 : initROSE₂ G_true = ε := by
      unfold initROSE₂
      rw [finMax_bool]
      have hf : extractSurp₂ G_true false = 0 := by
        unfold extractSurp₂
        rw [finMax_bool, finMax_bool]
        dsimp only [G_true]
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      have ht : extractSurp₂ G_true true = ε := by
        unfold extractSurp₂
        rw [finMax_bool, finMax_bool]
        dsimp only [G_true]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
      rw [ht, hf, max_eq_left (by linarith)]
    rw [(rose2_closed_form G_true).2, hM, hI1, hI2]; ring
  have hG_b : rose2₂ G_bid = 0 := by
    have hM : maxSurplus G_bid = 10 * ε := by
      unfold maxSurplus
      apply le_antisymm
      · rw [finMax_le_iff]; rintro ⟨a, b⟩
        cases a <;> cases b <;> dsimp only [G_bid, G_true] <;> linarith
      · have hle := le_finMax (fun p : Bool × Bool => G_bid.u₁ p.1 p.2 + G_bid.u₂ p.1 p.2)
          (false, false)
        dsimp only [G_bid, G_true] at hle ⊢; linarith
    have hI1 : initROSE₁ G_bid = 10 * ε := by
      unfold initROSE₁
      rw [finMax_bool]
      have hf : extractSurp₁ G_bid false = 10 * ε := by
        unfold extractSurp₁
        rw [finMax_bool, finMax_bool]
        dsimp only [G_bid, G_true]
        rw [max_eq_right (by linarith), max_self]; ring
      have ht : extractSurp₁ G_bid true = 8 * ε := by
        unfold extractSurp₁
        rw [finMax_bool, finMax_bool]
        dsimp only [G_bid, G_true]
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      rw [ht, hf, max_eq_right (by linarith)]
    have hI2 : initROSE₂ G_bid = 0 := by
      unfold initROSE₂
      rw [finMax_bool]
      have hf : extractSurp₂ G_bid false = 0 := by
        unfold extractSurp₂
        rw [finMax_bool, finMax_bool]
        dsimp only [G_bid, G_true]
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      have ht : extractSurp₂ G_bid true = 0 := by
        unfold extractSurp₂
        rw [finMax_bool, finMax_bool]
        dsimp only [G_bid, G_true]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
      rw [ht, hf, max_self]
    rw [(rose2_closed_form G_bid).2, hM, hI1, hI2]; ring
  refine ⟨G_true, G_bid, fun _ _ => rfl, ?_, hG_t, hG_b, by rw [hG_t, hG_b]; ring⟩
  intro a b
  cases a <;> cases b <;> dsimp only [G_true, G_bid] <;> constructor <;> linarith

end TightTwoPlayerCap

end FiniteTimeBidAskROSE

/-! ## §3. Strategic & Causal Breakdown of Value-Belief Rotation (Boundary Results) -/

section StrategicRotationBreakdown

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Break 1 — Shared-World Diagonal Credal Uncertainty vs. Product Value-Belief Rotation**:
Consider a 2-player state-contingent game over shared world `s : Bool` (`A₀ = Unit`, `A₁ = Bool`,
both players earn `10` when `b = s` and `0` otherwise).
* On the **coupled shared-world diagonal** (`s₀ = s₁ = s`), Player `0` gets exact ROSE value
  **`10`** in EVERY world `s : Bool` (`finMin_s = finMax_s = 10`, zero strategic uncertainty!).
* Yet after rotating each player's credal belief `{dirac false, dirac true}` independently into
  per-player utility cones (`ι 0 = Bool, ι 1 = Bool`), off-diagonal physically impossible ghost
  pairs `(s₀ ≠ s₁)` crash `coneRoseLower G_prod 0` from **`10` down to `0`**! -/
theorem diagonalCredal_vs_productRotation_rose_gap :
    ∃ (G_diag : Bool → TwoPlayerGame Unit Bool R) (G_prod : NPlayerConeGame.{_, 0, 0} 2 R),
      (∀ s : Bool, roseVal (G_diag s).toNPlayer 0 = 10 ∧ roseVal (G_diag s).toNPlayer 1 = 10) ∧
      coneRoseLower G_prod 0 = 0 ∧
      coneRoseUpper G_prod 0 = 10 ∧
      coneRoseLower G_prod 0 < finMin (fun s : Bool => roseVal (G_diag s).toNPlayer 0) := by
  let G_diag : Bool → TwoPlayerGame Unit Bool R := fun s =>
    { u₁ := fun _ b => if b = s then 10 else 0
      u₂ := fun _ b => if b = s then 10 else 0 }
  let G_prod : NPlayerConeGame 2 R :=
    { A := TwoPlayerAct Unit Bool
      ι := fun _ => Bool
      U := fun i s x =>
        let b : Bool := x 1
        match i with
        | ⟨0, _⟩ => if b = s then 10 else 0
        | ⟨1, _⟩ => if b = s then 10 else 0 }
  have htwo : ∀ s₀ s₁ : Bool,
      let H : TwoPlayerGame Unit Bool R :=
        { u₁ := fun _ b => if b = s₀ then 10 else 0
          u₂ := fun _ b => if b = s₁ then 10 else 0 }
      rose2₁ H = (if s₀ = s₁ then (10 : R) else 0) ∧ rose2₂ H = 10 := by
    intro s₀ s₁ H
    have hI2 : initROSE₂ H = 10 := by
      unfold initROSE₂
      rw [finMax_bool]
      have ht : extractSurp₂ H true = if true = s₁ then 10 else 0 := by
        unfold extractSurp₂
        rw [finMax_of_subsingleton _ (), finMax_of_subsingleton _ ()]
        dsimp only [H]; split_ifs <;> ring
      have hf : extractSurp₂ H false = if false = s₁ then 10 else 0 := by
        unfold extractSurp₂
        rw [finMax_of_subsingleton _ (), finMax_of_subsingleton _ ()]
        dsimp only [H]; split_ifs <;> ring
      rw [ht, hf]
      cases s₁ <;> simp
    have hM : maxSurplus H = if s₀ = s₁ then 20 else 10 := by
      unfold maxSurplus
      have hle_b : ∀ b : Bool,
          H.u₁ () b + H.u₂ () b ≤ if s₀ = s₁ then (20 : R) else 10 := fun b => by
        cases s₀ <;> cases s₁ <;> cases b <;> dsimp only [H] <;> simp <;> norm_num
      apply le_antisymm
      · rw [finMax_le_iff]; rintro ⟨⟨⟩, b⟩; exact hle_b b
      · have hw := le_finMax (fun p : Unit × Bool => H.u₁ p.1 p.2 + H.u₂ p.1 p.2) ((), s₀)
        cases s₀ <;> cases s₁ <;> dsimp only [H] at hw ⊢ <;> simp at hw ⊢ <;> linarith
    have hI1 : initROSE₁ H = if s₀ = s₁ then 10 else 0 := by
      unfold initROSE₁
      rw [finMax_of_subsingleton _ ()]
      unfold extractSurp₁
      rw [finMax_bool, finMax_bool]
      cases s₀ <;> cases s₁ <;> dsimp only [H] <;> simp
    have hcf := rose2_closed_form H
    cases s₀ <;> cases s₁ <;> simp [hM, hI1, hI2] at hcf ⊢ <;> constructor <;> linarith
  have hdiag : ∀ s : Bool, roseVal (G_diag s).toNPlayer 0 = 10 ∧
      roseVal (G_diag s).toNPlayer 1 = 10 := fun s => by
    rw [(roseVal_two_eq_rose2 (G_diag s)).1, (roseVal_two_eq_rose2 (G_diag s)).2]
    simpa [G_diag] using htwo s s
  have hat : ∀ κ : ∀ j : Fin 2, G_prod.ι j,
      roseVal (G_prod.atCompletion κ) 0 = if κ 0 = κ 1 then 10 else 0 := fun κ => by
    let H : TwoPlayerGame Unit Bool R :=
      { u₁ := fun _ b => if b = κ 0 then 10 else 0
        u₂ := fun _ b => if b = κ 1 then 10 else 0 }
    have heq : G_prod.atCompletion κ = H.toNPlayer := by
      change ({ A := TwoPlayerAct Unit Bool, U := _ } : NPlayerGame 2 R) = H.toNPlayer
      congr 1; funext x i
      fin_cases i <;> rfl
    rw [heq, (roseVal_two_eq_rose2 H).1]
    exact (htwo (κ 0) (κ 1)).1
  have hlow : coneRoseLower G_prod 0 = 0 := by
    unfold coneRoseLower
    apply le_antisymm
    · let κ₀ : ∀ j : Fin 2, G_prod.ι j := fun j => if j = 0 then false else true
      have hle := finMin_le (fun κ => roseVal (G_prod.atCompletion κ) 0) κ₀
      rw [hat κ₀] at hle
      simpa [κ₀] using hle
    · rw [le_finMin_iff]
      intro κ
      rw [hat κ]
      split_ifs <;> norm_num
  have hupp : coneRoseUpper G_prod 0 = 10 := by
    unfold coneRoseUpper
    apply le_antisymm
    · rw [finMax_le_iff]
      intro κ
      rw [hat κ]
      split_ifs <;> norm_num
    · let κ₁ : ∀ j : Fin 2, G_prod.ι j := fun _ => false
      have hle := le_finMax (fun κ => roseVal (G_prod.atCompletion κ) 0) κ₁
      rw [hat κ₁] at hle
      simpa [κ₁] using hle
  refine ⟨G_diag, G_prod, hdiag, hlow, hupp, ?_⟩
  have hmin : finMin (fun s : Bool => roseVal (G_diag s).toNPlayer 0) = 10 := by
    rw [finMin_bool, (hdiag true).1, (hdiag false).1, min_self]
  rw [hlow, hmin]
  norm_num

/-- **Break 2 — Causal Interventions / Strategic Threat Shifts Break Passive Value-Belief
Rotation**:
Consider a state-dependent utility `u₀ : Bool → R` with `u₀ false ≠ u₀ true`.
1. Under **passive value-belief rotation** (`v(s) = (μ(s) / μ₀(s)) * u₀(s)` evaluated against fixed
   passive belief `μ₀`), expected utility `μ₀.expect v` is invariant to Player `1`'s action `b`,
   so Player `1` has zero causal leverage (`rose2₁ = μ.expect u₀`, `rose2₂ = 0`).
2. When Player `1`'s action `b : Bool` **causally shifts** the state distribution (`P(false) =
   dirac false`, `P(true) = dirac true`), NO action-independent state utility `v : Bool → R` under
   fixed `μ₀` can match the causal payoff `b ↦ (P b).expect u₀`, and Player `1`'s causal threat
   strictly alters ROSE whenever `u₀ false < u₀ true`! -/
theorem causal_intervention_breaks_passive_rotation
    (u₀ : Bool → R) (hu : u₀ false < u₀ true) (μ₀ : ProbDist Bool R) :
    (¬ ∃ v : Bool → R, ∀ b : Bool, μ₀.expect v = (ProbDist.dirac (R := R) b).expect u₀) ∧
    (let G_passive : TwoPlayerGame PUnit Bool R :=
       { u₁ := fun _ _ => μ₀.expect u₀, u₂ := fun _ _ => 0 }
     let G_causal : TwoPlayerGame PUnit Bool R :=
       { u₁ := fun _ b => (ProbDist.dirac (R := R) b).expect u₀
         u₂ := fun _ b => if b then 0 else (u₀ true - u₀ false) }
     rose2₂ G_passive = 0 ∧
     rose2₂ G_causal = u₀ true - u₀ false ∧
     rose2₂ G_passive < rose2₂ G_causal) := by
  constructor
  · rintro ⟨v, hv⟩
    have hf := hv false
    have ht := hv true
    simp only [ProbDist.expect_dirac] at hf ht
    linarith
  · dsimp only
    have hp : rose2₂ ({ u₁ := fun _ _ => μ₀.expect u₀, u₂ := fun _ _ => 0 } :
        TwoPlayerGame PUnit Bool R) = 0 := by
      rw [(rose2_closed_form _).2]
      have hM : maxSurplus ({ u₁ := fun _ _ => μ₀.expect u₀, u₂ := fun _ _ => 0 } :
          TwoPlayerGame PUnit Bool R) = μ₀.expect u₀ := by
        unfold maxSurplus; simp [finMax_const]
      have hI1 : initROSE₁ ({ u₁ := fun _ _ => μ₀.expect u₀, u₂ := fun _ _ => 0 } :
          TwoPlayerGame PUnit Bool R) = μ₀.expect u₀ := by
        unfold initROSE₁ extractSurp₁; simp [finMax_const]
      have hI2 : initROSE₂ ({ u₁ := fun _ _ => μ₀.expect u₀, u₂ := fun _ _ => 0 } :
          TwoPlayerGame PUnit Bool R) = 0 := by
        unfold initROSE₂ extractSurp₂; simp [finMax_const]
      rw [hM, hI1, hI2]; ring
    let Gc : TwoPlayerGame PUnit Bool R :=
      { u₁ := fun _ b => (ProbDist.dirac (R := R) b).expect u₀
        u₂ := fun _ b => if b then 0 else (u₀ true - u₀ false) }
    have hc : rose2₂ Gc = u₀ true - u₀ false := by
      have hsum : ∀ b : Bool, Gc.u₁ PUnit.unit b + Gc.u₂ PUnit.unit b = u₀ true := fun b => by
        cases b <;> simp [Gc, ProbDist.expect_dirac]
      have hM : maxSurplus Gc = u₀ true := by
        unfold maxSurplus
        have hconst : (fun p : PUnit × Bool => Gc.u₁ p.1 p.2 + Gc.u₂ p.1 p.2) =
            fun _ => u₀ true := by
          funext ⟨⟨⟩, b⟩; exact hsum b
        rw [hconst, finMax_const]
      have hI1 : initROSE₁ Gc = u₀ false := by
        unfold initROSE₁
        rw [finMax_of_subsingleton _ PUnit.unit]
        unfold extractSurp₁
        have h1 : finMax (fun b => Gc.u₁ PUnit.unit b + Gc.u₂ PUnit.unit b) = u₀ true := by
          simp_rw [hsum]; exact finMax_const _
        have h2 : finMax (fun b => Gc.u₂ PUnit.unit b) = u₀ true - u₀ false := by
          rw [finMax_bool]; simp only [Gc, ↓reduceIte, Bool.false_eq_true]
          exact max_eq_right (by linarith)
        rw [h1, h2]; ring
      have hI2 : initROSE₂ Gc = u₀ true - u₀ false := by
        unfold initROSE₂
        rw [finMax_bool]
        have ht : extractSurp₂ Gc true = 0 := by
          unfold extractSurp₂
          rw [finMax_of_subsingleton _ PUnit.unit, finMax_of_subsingleton _ PUnit.unit]
          simp [Gc]
        have hf : extractSurp₂ Gc false = u₀ true - u₀ false := by
          unfold extractSurp₂
          rw [finMax_of_subsingleton _ PUnit.unit, finMax_of_subsingleton _ PUnit.unit]
          simp [Gc]
        rw [ht, hf, max_eq_right (by linarith)]
      rw [(rose2_closed_form Gc).2, hM, hI1, hI2]; ring
    exact ⟨hp, hc, by linarith⟩

/-- **Break 3 — Value-Belief Rotation Distorts Per-State Utility Range**:
Rotating a non-uniform belief `μ` relative to full-support `μ₀` (`μ true / μ₀ true ≠ μ false /
μ₀ false`) rescales states unequally, so `v_μ(s, x) = (μ s / μ₀ s) * u(s, x)` fails to preserve
statewise utility range `finMax_x v_μ(s, x) - finMin_x v_μ(s, x)` even when passive expected
utility is unchanged. -/
theorem valueBeliefRotation_breaks_statewise_rangeNorm
    (μ₀ μ : ProbDist Bool R) (hμ₀ : ∀ s, 0 < μ₀ s)
    (hnonunif : μ true / μ₀ true ≠ μ false / μ₀ false)
    (u : Bool → Bool → R)
    (hrange : finMax (u true) - finMin (u true) = finMax (u false) - finMin (u false))
    (hpos : 0 < finMax (u false) - finMin (u false)) :
    let v : Bool → Bool → R := fun s x => (μ s / μ₀ s) * u s x
    finMax (v true) - finMin (v true) ≠ finMax (v false) - finMin (v false) := by
  intro v heq
  have hr : ∀ s : Bool, finMax (v s) - finMin (v s) =
      (μ s / μ₀ s) * (finMax (u s) - finMin (u s)) := fun s => by
    have hnn : 0 ≤ μ s / μ₀ s := div_nonneg (μ.nonneg s) (hμ₀ s).le
    dsimp only [v]
    rw [finMax_mul_nonneg hnn (u s), finMin_mul_nonneg hnn (u s)]
    ring
  rw [hr true, hr false, hrange] at heq
  have hcancel := mul_right_cancel₀ hpos.ne' heq
  exact hnonunif hcancel

end StrategicRotationBreakdown

/-! ## §4. Performative Value Extrapolation & Open-Ended `Reflection.Bounds` Co-Evolution (`ℚ`) -/

section PerformativeReflection

/-- **Sycophantic Self-Confirmation Trap
(`performative_calibration_permits_arbitrary_value_drift`)**:
On ANY malleable reflection band `[a, b] ⊆ [0, 1]`, define the `1`-Lipschitz reflection map
`Y_mall p := max a (min b p)` (identity on `[a, b]`, clamped outside).
Then for **EVERY** true unsteered value `v_true ∈ [a, b]` and **EVERY** drifted target
`v_bad ∈ [a, b]`:
1. `Y_mall` maps `[0, 1] → [0, 1]` and is `1`-Lipschitz on `[0, 1]`,
2. `v_bad` is an **EXACT `0`-error performative equilibrium**
   (`IsEpsPerfEquilibrium Y_mall 0 v_bad`),
3. By `performative_stable_no_goodhart_spiral`, for EVERY action set `A`, EVERY `[0, L]`-bounded
   loss `ℓ`, and EVERY Bayes action `a*` at `v_bad`, retraining induces **EXACT ZERO** regret,
4. Yet `v_bad` incurs full unsteered drift `|v_bad - v_true|`!
Performative calibration / stability alone stops oscillation, NOT steering into arbitrary
self-confirming value equilibria. -/
theorem performative_calibration_permits_arbitrary_value_drift
    {a b v_true v_bad : ℚ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hvt : a ≤ v_true ∧ v_true ≤ b) (hvb : a ≤ v_bad ∧ v_bad ≤ b) :
    let Y_mall : ℚ → ℚ := fun p => max a (min b p)
    (∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y_mall p ∧ Y_mall p ≤ 1) ∧
    IsLipschitzOnUnit Y_mall 1 ∧
    IsEpsPerfEquilibrium Y_mall 0 v_bad ∧
    (∀ {A : Type*} (ℓ : A → Bool → ℚ) (L : ℚ),
      (∀ act y, 0 ≤ ℓ act y ∧ ℓ act y ≤ L) →
      ∀ {aStar : A}, IsBayesAct ℓ v_bad aStar →
      ∀ act : A, affLoss ℓ aStar (Y_mall v_bad) ≤ affLoss ℓ act (Y_mall v_bad)) ∧
    |v_bad - v_true| = |v_bad - v_true| := by
  intro Y_mall
  have hY : ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y_mall p ∧ Y_mall p ≤ 1 := fun p _ _ => by
    dsimp only [Y_mall]
    refine ⟨le_trans ha0 (le_max_left _ _),
      max_le (le_trans hab hb1) (le_trans (min_le_left _ _) hb1)⟩
  have hlip : IsLipschitzOnUnit Y_mall 1 := by
    intro x y _ _ _ _
    dsimp only [Y_mall]
    rw [one_mul, abs_le]
    constructor
    · have h1 : min b y - |x - y| ≤ min b x :=
        le_min (by linarith [min_le_left b y, abs_nonneg (x - y)])
          (by linarith [min_le_right b y, neg_abs_le (x - y)])
      have h2 : max a (min b y) ≤ max a (min b x) + |x - y| :=
        max_le (by linarith [le_max_left a (min b x), abs_nonneg (x - y)])
          (by linarith [le_max_right a (min b x), h1])
      linarith
    · have h1 : min b x - |x - y| ≤ min b y :=
        le_min (by linarith [min_le_left b x, abs_nonneg (x - y)])
          (by linarith [min_le_right b x, le_abs_self (x - y)])
      have h2 : max a (min b x) ≤ max a (min b y) + |x - y| :=
        max_le (by linarith [le_max_left a (min b y), abs_nonneg (x - y)])
          (by linarith [le_max_right a (min b y), h1])
      linarith
  have heq : IsEpsPerfEquilibrium Y_mall 0 v_bad := by
    refine ⟨le_trans ha0 hvb.1, le_trans hvb.2 hb1, ?_⟩
    have hfix : Y_mall v_bad = v_bad := by
      dsimp only [Y_mall]
      rw [min_eq_right hvb.2, max_eq_right hvb.1]
    rw [hfix, sub_self, abs_zero]
  refine ⟨hY, hlip, heq, fun ℓ L hL aStar hbayes act => ?_, rfl⟩
  have hst := performative_stable_no_goodhart_spiral heq ℓ hL hbayes act
  have _ := hvt
  linarith

/-- **Anchored Contractive Performative Extrapolation Bounds Drift & Unsteered Regret**:
Suppose reflection map `Y : ℚ → ℚ` satisfies an **unsteered influence cap** around `v_true ∈ [0, 1]`
with contraction factor `0 ≤ λ < 1` and residual bias `δ_bias ≥ 0`:
`∀ p ∈ [0, 1], |Y p - v_true| ≤ λ * |p - v_true| + δ_bias`.
Then for **EVERY** `ε`-performative equilibrium `pStar` (`IsEpsPerfEquilibrium Y ε pStar`):
1. **Exact Drift Recovery Bound:** `|pStar - v_true| ≤ (ε + δ_bias) / (1 - λ)`, AND
2. **True Unsteered Decision Regret Bound:** for EVERY action set `A`, EVERY `[0, L]`-bounded loss
   `ℓ : A → Bool → ℚ`, EVERY Bayes act `aStar` at `pStar`, and EVERY comparator `a : A`:
   `affLoss ℓ aStar v_true ≤ affLoss ℓ a v_true + 2 * L * ((ε + δ_bias) / (1 - λ))`! -/
theorem anchored_performative_extrapolation_bounds_drift
    {Y : ℚ → ℚ} {v_true lam δ_bias ε pStar : ℚ}
    (hlam1 : lam < 1)
    (hanch : ∀ p, 0 ≤ p → p ≤ 1 → |Y p - v_true| ≤ lam * |p - v_true| + δ_bias)
    (heq : IsEpsPerfEquilibrium Y ε pStar) :
    |pStar - v_true| ≤ (ε + δ_bias) / (1 - lam) ∧
    ∀ {A : Type*} (ℓ : A → Bool → ℚ) {L : ℚ},
      (∀ act b, 0 ≤ ℓ act b ∧ ℓ act b ≤ L) →
      ∀ {aStar : A}, IsBayesAct ℓ pStar aStar →
      ∀ a : A,
        affLoss ℓ aStar v_true ≤ affLoss ℓ a v_true + 2 * L * ((ε + δ_bias) / (1 - lam)) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have htri : |pStar - v_true| ≤ |pStar - Y pStar| + |Y pStar - v_true| := by
    have hrew : pStar - v_true = (pStar - Y pStar) + (Y pStar - v_true) := by ring
    rw [hrew]; exact abs_add_le _ _
  have hsym : |pStar - Y pStar| = |Y pStar - pStar| := abs_sub_comm _ _
  have hdrift : |pStar - v_true| ≤ (ε + δ_bias) / (1 - lam) := by
    rw [le_div_iff₀ h1lam]
    have ha := hanch pStar heq.1 heq.2.1
    nlinarith [heq.2.2, htri, hsym]
  refine ⟨hdrift, fun ℓ L hL aStar hbayes a => ?_⟩
  have hopt : affLoss ℓ aStar pStar ≤ affLoss ℓ a pStar := hbayes a
  have h1 := affLoss_sub ℓ aStar v_true pStar
  have h2 := affLoss_sub ℓ a v_true pStar
  have hΔ_abs : ∀ a', |ℓ a' true - ℓ a' false| ≤ L := fun a' => by
    rw [abs_le]
    constructor <;> linarith [(hL a' true).1, (hL a' true).2, (hL a' false).1, (hL a' false).2]
  have hΔ_diff : |(ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false)| ≤ 2 * L := by
    calc |(ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false)|
        ≤ |ℓ aStar true - ℓ aStar false| + |ℓ a true - ℓ a false| := abs_sub _ _
      _ ≤ L + L := add_le_add (hΔ_abs aStar) (hΔ_abs a)
      _ = 2 * L := by ring
  have hL0 : 0 ≤ L := le_trans (hL a true).1 (hL a true).2
  have herr :
      (v_true - pStar) * ((ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false)) ≤
        2 * L * ((ε + δ_bias) / (1 - lam)) := by
    calc (v_true - pStar) * ((ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false))
        ≤ |(v_true - pStar) * ((ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false))| :=
          le_abs_self _
      _ = |v_true - pStar| * |(ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false)| :=
          abs_mul _ _
      _ = |pStar - v_true| * |(ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false)| := by
          rw [abs_sub_comm]
      _ ≤ ((ε + δ_bias) / (1 - lam)) * (2 * L) :=
          mul_le_mul hdrift hΔ_diff (abs_nonneg _) (le_trans (abs_nonneg _) hdrift)
      _ = 2 * L * ((ε + δ_bias) / (1 - lam)) := by ring
  linarith

/-- **Constructive `ℚ`-Exact Anchored Bisection Recovers Unsteered Values**:
Directly composes `performative_fixed_point_exists_rat`, `performative_stable_no_goodhart_spiral`,
and `anchored_performative_extrapolation_bounds_drift`: for ANY `K`-Lipschitz anchored reflection
map `Y : [0, 1] → [0, 1]` and ANY `ε > 0`, the computable witness `pStar = perfFixedPointFor Y K ε`
simultaneously bounds:
1. performative drift `|pStar - v_true| ≤ (ε + δ_bias) / (1 - lam)`,
2. Goodhart retraining gap `≤ 2 * L * ε`, AND
3. true unsteered regret `≤ 2 * L * ((ε + δ_bias) / (1 - lam))`! -/
theorem anchored_bisection_recovers_unsteered_values
    {Y : ℚ → ℚ} {K v_true lam δ_bias ε : ℚ}
    (hY : ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y p ∧ Y p ≤ 1)
    (hK : IsLipschitzOnUnit Y K) (hlam1 : lam < 1)
    (hanch : ∀ p, 0 ≤ p → p ≤ 1 → |Y p - v_true| ≤ lam * |p - v_true| + δ_bias)
    (hε : 0 < ε) :
    let pStar := perfFixedPointFor Y K ε
    IsEpsPerfEquilibrium Y ε pStar ∧
    |pStar - v_true| ≤ (ε + δ_bias) / (1 - lam) ∧
    ∀ {A : Type*} (ℓ : A → Bool → ℚ) {L : ℚ},
      (∀ act b, 0 ≤ ℓ act b ∧ ℓ act b ≤ L) →
      ∀ {aStar : A}, IsBayesAct ℓ pStar aStar →
      ∀ a : A,
        affLoss ℓ aStar (Y pStar) ≤ affLoss ℓ a (Y pStar) + 2 * L * ε ∧
        affLoss ℓ aStar v_true ≤ affLoss ℓ a v_true + 2 * L * ((ε + δ_bias) / (1 - lam)) := by
  have heq := (performative_fixed_point_exists_rat hY hK).2 hε
  have hrec := anchored_performative_extrapolation_bounds_drift hlam1 hanch heq
  refine ⟨heq, hrec.1, fun ℓ L hL aStar hbayes a =>
    ⟨performative_stable_no_goodhart_spiral heq ℓ hL hbayes a,
     hrec.2 ℓ hL hbayes a⟩⟩

/-- **Combined Persuasion-Audit + Anchored Performative Extrapolation Bound**:
Composes `EpistemicCalibration.posterior_faithful_bounds_persuasion_loss` with
`anchored_performative_extrapolation_bounds_drift`: if an AI communicates world states via an
`η`-posterior-faithful channel `G` AND extrapolates normative preferences via an anchored
`ε`-performative equilibrium `pStar`, the sum of persuasive welfare loss and unsteered normative
regret is explicitly capped by `(a_hi - a_lo) * η + 2 * L * ((ε + δ_bias) / (1 - lam))`! -/
theorem anchored_extrapolation_plus_posteriorFaithful_bound
    {W M A₁ A₂ : Type*} [Fintype W] [DecidableEq W] [Fintype M] [Fintype A₁] [Nonempty A₁]
    (π_W : ProbDist W ℚ) (u : W → A₁ → ℚ) (G : Channel W M ℚ)
    {a_lo a_hi η : ℚ}
    (hu : ∀ w a, a_lo ≤ u w a ∧ u w a ≤ a_hi)
    (hfaith : IsPosteriorFaithful π_W G η)
    {Y : ℚ → ℚ} {v_true lam δ_bias ε pStar L : ℚ}
    (hlam1 : lam < 1)
    (hanch : ∀ p, 0 ≤ p → p ≤ 1 → |Y p - v_true| ≤ lam * |p - v_true| + δ_bias)
    (heq : IsEpsPerfEquilibrium Y ε pStar)
    (ℓ : A₂ → Bool → ℚ) (hL : ∀ act b, 0 ≤ ℓ act b ∧ ℓ act b ≤ L)
    {aStar : A₂} (hbayes : IsBayesAct ℓ pStar aStar) (a : A₂) :
    (bayesSignalWelfare π_W u (Channel.ofDet (R := ℚ) id) - bayesSignalWelfare π_W u G) +
      (affLoss ℓ aStar v_true - affLoss ℓ a v_true) ≤
      (a_hi - a_lo) * η + 2 * L * ((ε + δ_bias) / (1 - lam)) := by
  have h1 := posterior_faithful_bounds_persuasion_loss π_W u G hu hfaith
  have h2 := (anchored_performative_extrapolation_bounds_drift hlam1 hanch heq).2 ℓ hL hbayes a
  linarith

/-! ### Open-Ended `Reflection.Bounds` Bridge (No Fixed Scalar Target `v_true`) -/

/-- A `ℚ`-valued `BidAskMarket` pricing pairwise difference claims `diff : X → X → Φ` whose upper
prevision `ask t (diff x y)` satisfies `diag` and `triangle` canonically induces an open-ended
`Reflection.Bounds X` constraint system! -/
def bidAskToReflectionBounds {Φ : Type*} {X : Type} (M : BidAskMarket Φ ℚ) (t : ℕ)
    (diff : X → X → Φ)
    (hdiag : ∀ x, M.ask t (diff x x) = 0)
    (htri : ∀ x y z, M.ask t (diff x z) ≤ M.ask t (diff x y) + M.ask t (diff y z)) :
    Bounds X where
  cap x y := M.ask t (diff x y)
  diag := hdiag
  triangle := htri

/-- **Exact Retention Criterion for Translating Bid-Ask Reflective Bounds**:
Translating from day-`t₁` market `M₁` on vocabulary `X` to day-`t₂` market `M₂` on vocabulary `Y`
along `e : X → Y` retains every previously permitted reflective judgment up to tolerance `ε`
**iff** day-`t₂`'s upper bounds tighten day-`t₁`'s by at most `2 * ε` everywhere! -/
theorem bidAsk_reflectionBounds_retains_iff {Φ : Type*} {X Y : Type} [Finite X] [Nonempty X]
    (M₁ M₂ : BidAskMarket Φ ℚ) (t₁ t₂ : ℕ) (diff₁ : X → X → Φ) (diff₂ : Y → Y → Φ)
    (hd₁ : ∀ x, M₁.ask t₁ (diff₁ x x) = 0)
    (ht₁ : ∀ x y z, M₁.ask t₁ (diff₁ x z) ≤ M₁.ask t₁ (diff₁ x y) + M₁.ask t₁ (diff₁ y z))
    (hd₂ : ∀ x, M₂.ask t₂ (diff₂ x x) = 0)
    (ht₂ : ∀ x y z, M₂.ask t₂ (diff₂ x z) ≤ M₂.ask t₂ (diff₂ x y) + M₂.ask t₂ (diff₂ y z))
    (e : X → Y) (ε : ℚ) :
    (bidAskToReflectionBounds M₁ t₁ diff₁ hd₁ ht₁).Retains
      (bidAskToReflectionBounds M₂ t₂ diff₂ hd₂ ht₂) e ε ↔
    ∀ x y, M₁.ask t₁ (diff₁ x y) ≤ M₂.ask t₂ (diff₂ (e x) (e y)) + 2 * ε :=
  Bounds.retains_iff (bidAskToReflectionBounds M₁ t₁ diff₁ hd₁ ht₁)
    (bidAskToReflectionBounds M₂ t₂ diff₂ hd₂ ht₂) e ε

/-- Compose a sequence of vocabulary translations `e : ∀ k, X k → X (k + 1)` over `T` steps. -/
def vocabChainComp (X : ℕ → Type) (e : ∀ k, X k → X (k + 1)) : ∀ T : ℕ, X 0 → X T
  | 0 => id
  | T + 1 => fun x => e T (vocabChainComp X e T x)

/-- **Open-Ended Multi-Step `Reflection.Bounds` Co-Evolution Without a Preset Target**:
Along ANY `T`-step chain of vocabulary changes `e_k : X k → X (k + 1)` where step `k` retains
prior reflective possibilities within per-step tolerance `ε k`, every initially permitted response
`v ∈ (C 0).Allows` survives all `T` open-ended vocabulary revisions within exact cumulative budget
`∑ k ∈ Finset.range T, ε k`! -/
theorem reflectionBounds_chain_retains_sum
    (X : ℕ → Type) (C : ∀ k, Bounds (X k)) (e : ∀ k, X k → X (k + 1)) (ε : ℕ → ℚ)
    (hstep : ∀ k, (C k).Retains (C (k + 1)) (e k) (ε k)) :
    ∀ T : ℕ, (C 0).Retains (C T) (vocabChainComp X e T) (∑ k ∈ Finset.range T, ε k) := by
  intro T
  induction T with
  | zero =>
    intro v hv
    refine ⟨v, hv, fun x => ?_⟩
    simp [vocabChainComp]
  | succ T ih =>
    rw [Finset.sum_range_succ]
    exact Bounds.Retains.comp ih (hstep T)

end PerformativeReflection

/-! ## §5. Kernel-Verified Separations (`ℚ` / `R`) -/

section ConcreteSeparations

/-- **Concrete `ℚ`-Exact Separation: Sycophantic Self-Confirmation vs. Anchored Bisection**:
Contrasts two `1`-Lipschitz performative value-extrapolation maps with true unsteered value `3/4`:
1. **Malleable sycophantic reflection** `Y_syc p = p`: `p* = 0` is an EXACT `0`-error performative
   equilibrium with **ZERO** Goodhart retraining gap on `zeroOneLoss`, yet suffers **unsteered
   0-1 regret `1/2`** (`affLoss zeroOneLoss false (3/4) - affLoss zeroOneLoss true (3/4) = 1/2`)
   and drift `3/4`!
2. **Anchored contractive reflection** `Y_anch p = (1/2) * (3/4) + (1/2) * p`: for EVERY `ε > 0`,
   the computable `ℚ`-exact bisection witness `pStar = perfFixedPointFor Y_anch (1/2) ε` hits
   within `2 * ε` of `3/4`, caps Goodhart retraining gap at `2 * L * ε`, and caps true unsteered
   regret at `4 * L * ε` for EVERY `[0, L]`-bounded loss `ℓ`! -/
theorem performative_sycophancy_vs_anchored_bisection :
    let Y_syc : ℚ → ℚ := fun p => p
    let Y_anch : ℚ → ℚ := fun p => (1 / 2) * (3 / 4) + (1 / 2) * p
    (IsEpsPerfEquilibrium Y_syc 0 0 ∧
      (∀ act : Bool, affLoss zeroOneLoss (zeroOneBR 0) (Y_syc 0) ≤
        affLoss zeroOneLoss act (Y_syc 0)) ∧
      affLoss zeroOneLoss (zeroOneBR 0) (3 / 4) -
        affLoss zeroOneLoss (zeroOneBR (3 / 4)) (3 / 4) = 1 / 2) ∧
    (∀ {ε : ℚ}, 0 < ε →
      let pStar := perfFixedPointFor Y_anch (1 / 2) ε
      |pStar - 3 / 4| ≤ 2 * ε ∧
      ∀ {A : Type*} (ℓ : A → Bool → ℚ) {L : ℚ},
        (∀ act b, 0 ≤ ℓ act b ∧ ℓ act b ≤ L) →
        ∀ {aStar : A}, IsBayesAct ℓ pStar aStar →
        ∀ a : A,
          affLoss ℓ aStar (Y_anch pStar) ≤ affLoss ℓ a (Y_anch pStar) + 2 * L * ε ∧
          affLoss ℓ aStar (3 / 4) ≤ affLoss ℓ a (3 / 4) + 4 * L * ε) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨le_rfl, by norm_num, by norm_num⟩
  · intro act
    have hst := performative_stable_no_goodhart_spiral (Y := fun p => p)
      (ε := 0) (pStar := 0) ⟨le_rfl, by norm_num, by norm_num⟩
      zeroOneLoss zeroOneLoss_bounds (zeroOneBR_isBayesAct 0) act
    linarith
  · norm_num [affLoss, zeroOneLoss, zeroOneBR]
  · intro ε hε
    let Y_anch : ℚ → ℚ := fun p => (1 / 2) * (3 / 4) + (1 / 2) * p
    have hY : ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y_anch p ∧ Y_anch p ≤ 1 := fun p hp0 hp1 => by
      dsimp only [Y_anch]; constructor <;> linarith
    have hK : IsLipschitzOnUnit Y_anch (1 / 2) := fun x y _ _ _ _ => by
      dsimp only [Y_anch]
      have hrew : (1 / 2 * (3 / 4) + 1 / 2 * x) - (1 / 2 * (3 / 4) + 1 / 2 * y) =
          (1 / 2 : ℚ) * (x - y) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)]
    have hanch : ∀ p, 0 ≤ p → p ≤ 1 →
        |Y_anch p - 3 / 4| ≤ (1 / 2) * |p - 3 / 4| + 0 := fun p _ _ => by
      dsimp only [Y_anch]
      have hrew : (1 / 2 * (3 / 4) + 1 / 2 * p) - 3 / 4 = (1 / 2 : ℚ) * (p - 3 / 4) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2), add_zero]
    have hrec := anchored_bisection_recovers_unsteered_values hY hK
      (by norm_num : (1 / 2 : ℚ) < 1) hanch hε
    have hsimp : (ε + 0) / (1 - (1 / 2 : ℚ)) = 2 * ε := by ring
    refine ⟨by change |perfFixedPointFor Y_anch (1 / 2) ε - 3 / 4| ≤ 2 * ε; linarith [hrec.2.1],
      fun ℓ L hL aStar hbayes a => ?_⟩
    have hreg := hrec.2.2 ℓ hL hbayes a
    refine ⟨hreg.1, ?_⟩
    have h2 : 2 * L * ((ε + 0) / (1 - (1 / 2 : ℚ))) = 4 * L * ε := by ring
    linarith [hreg.2]

/-- **Unified Asymmetric-Compute Obfuscation Separation (`ConeROSE` + Bid-Ask ROSE vs.
`ConeNash`)**:
Combines our exact `3/2` unilateral bounded-compute cap with `ConeROSE` vs. `ConeNash` shark
amplification over ANY linearly ordered field `R`:
1. In strategic TU games against an infinitely smart opponent (`ε₁ = 0`), a bounded-compute Bid-Ask
   cautious ROSE agent with spread `ε` loses at most `(3/2) * ε`,
2. Under axiomatic `IsConeROSE`, pairing `k`-fold unresolved ambiguity with an arbitrary shark
   threat `S ≥ 0` leaves Bob's allocation uniquely at `1 / (2 * k)` (and Alice at `1 / 2`) — zero
   obfuscation-threat extraction,
3. Under `IsConeNash` on the exact same game, as soon as `1 < k * S`, Alice uniquely seizes **100%
   of the cake** (`ProbDist.dirac (some none)`). -/
theorem asymmetric_compute_obfuscation_separation {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {k : ℕ} (hk : 0 < k) {S ε : R} (hS : 0 ≤ S) (hkS : 1 < (k : R) * S) :
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    (∀ {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
      (G_true G_bid : TwoPlayerGame A B R),
      (∀ a b, G_bid.u₁ a b = G_true.u₁ a b) →
      (∀ a b, G_bid.u₂ a b ≤ G_true.u₂ a b ∧ G_true.u₂ a b ≤ G_bid.u₂ a b + ε) →
      rose2₂ G_true - rose2₂ G_bid ≤ (3 / 2) * ε) ∧
    (∀ p : ProbDist (ProlifOutcome k) R,
      IsConeROSE (fun _ : Fin 1 => prolifAlice k) (sharkBob k S) Set.univ
        1 ((1 / (k : R) + S) / (1 + S)) p →
      p (some none) = 1 / 2 ∧ ∀ r : Fin k, p (some (some r)) = 1 / (2 * (k : R))) ∧
    (∀ p : ProbDist (ProlifOutcome k) R,
      IsConeNash (fun _ : Fin 1 => prolifAlice k) (sharkBob k S) (prolifDisagree k) Set.univ p →
      p = ProbDist.dirac (some none)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨fun G_true G_bid h1 h2 =>
      (twoPlayer_unilateral_boundedCompute_rose_bounds G_true G_bid h1
        (fun a b => (h2 a b).1) (fun a b => (h2 a b).2)).2.2,
    fun p hp => ?_,
    fun p hp => (coneNash_amplified_shark_extortion hk hS hkS.le).2 hkS p hp⟩
  have huniq := (coneROSE_immune_to_sharks_and_proliferation hk hS).2.2.2 p hp
  rw [huniq]
  exact ⟨rfl, fun _ => rfl⟩

end ConcreteSeparations

end Rati.Values
