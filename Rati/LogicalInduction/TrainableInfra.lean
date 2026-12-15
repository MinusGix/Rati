/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Cartesian.InfraBayesian
import Rati.LogicalInduction.Online
import Rati.LogicalInduction.Randomness

/-!
# Trainable Infra-Bayesian Predictors, Infra-Solomonoff, & the `InfraDist` Monad

This module develops a 100% `ℝ`-free, `log`-free, `√`-free theory of trainable imprecise /
Infra-Bayesian predictors over `ℚ`, uniting four pillars:

## Architecture & Main Results

1. **§1 Impossibility of Strictly Proper Single-Outcome Interval Scoring**:
   * Models single-outcome interval scoring rules `IntervalScore := (ℚ × ℚ) → Bool → ℚ` under
     expected score `expIntervalScore` and Knightian maximin score `minIntervalScore`.
   * Proves the exact endpoint infimum characterization **`minIntervalScore_eq_inf`**.
   * Shows sharp strict propriety IS constructively achievable over `ℚ`
     (`brierIntervalScore_strictlyProperSharp`), yet proves
     **`strictly_proper_interval_scoring_impossible`** (and the sharp 3-interval theorem
     `strictly_proper_interval_scoring_impossible_three` on `{[1/4, 3/4], [1/4, 1], [0, 3/4]}`):
     NO single-outcome interval scoring rule can be strictly proper under Knightian worst-case
     expectation!

2. **§2 Computable Bid-Ask Online Trainer (`bidAskTrainStep`, `bidAskTrain_arbitrage_bound_rat`)**:
   * Circumvents the §1 impossibility via **Dual Blackwell Bid-Ask Steering** over a finite bank of
     `[0, 1]`-bounded context critics `ctx : ι → ℕ → ℚ` and target spread schedule `Δ : ℕ → ℚ`.
   * Directly bridges to `Online.blackwell_coord_sq_le` on `ι ⊕ ι` and `Online.blackwellDist`.
   * Proves **`bidAskTrain_valid_interval`** (`0 ≤ bid_t ≤ ask_t ≤ 1`),
     **`bidAskTrainAdaptive_arbitrage_bound_rat`** & **`bidAskTrain_arbitrage_bound_rat`**
     (simultaneous `O(√(|ι| T))` upper & lower Bid-Ask no-arbitrage against arbitrary adaptive
     `[0, 1]` outcomes), and **`bidAskTrain_spread_shrinks_on_decay`** (vanishing spread with
     `Δ t = 1 / (t + 1)` while preserving full `O(√T)` Bid-Ask no-arbitrage).

3. **§3 Infra-Solomonoff Convergence (`infra_solomonoff_log_mistake_bound_rat`)**:
   * Defines `InfraSemimeasure` (finite nonempty credal family of binary-tree `Semimeasure`s) with
     cylinder envelope `infraSemimeasureLower`, `infraSemimeasureUpper`, and lower semimeasure
     `InfraSemimeasure.lowerSemimeasure`.
   * Constructs the flattened universal mixture **`infraUnivSemimeasure`** weighting each Knightian
     hypothesis `ℋ k` by `w k` and splitting uniformly across its internal Murphy points
     `j : (ℋ k).Idx` (`w k / |(ℋ k).Idx|`), proving `infraUnivSemimeasure_isSemimeasure` and
     `infraUnivSemimeasure_dominates`.
   * Directly invokes `Randomness.solomonoff_log_mistake_bound_rat` and
     `Randomness.solomonoff_expected_log_mistakes_rat` to prove
     **`infra_solomonoff_log_mistake_bound_rat`** and
     **`infra_solomonoff_expected_log_mistakes_rat`**: exact
     `O((log₂(1 / w k) + log₂(|(ℋ k).Idx|)) / ε²)` mistake bounds purely over `ℚ`!

4. **§4 The `sa`-Measure & `InfraDist` Monad (`AMeasure.bind`, `InfraDist.bind`)**:
   * Defines `AMeasure.pure` / `AMeasure.bind` and proves exact evaluation interchange
     **`AMeasure.eval_bind`**, all three monad laws (`AMeasure.bind_pure_left`,
     `AMeasure.bind_pure_right`, `AMeasure.bind_assoc`), probability preservation
     (`AMeasure.isProb_bind`), and pushforward compatibility (`AMeasure.bind_dirac_eq_pushforward`).
   * Lifts to `InfraDist.pure` / `InfraDist.bind` and proves the **Flagship Bellman /
     Dynamic-Consistency Monad Interchange Law** **`InfraDist.eval_bind`** (and dual
     `InfraDist.upperEval_bind`) along with all three `eval`-monad laws
     (`InfraDist.eval_bind_pure_left`, `InfraDist.eval_bind_pure_right`,
     `InfraDist.eval_bind_assoc`), followed by kernel-verified rational benchmarks.
-/

open scoped BigOperators
open Rati.Math Rati.Cartesian.InfraBayesian Rati.LogicalInduction
  Rati.LogicalInduction.UniversalPrior Rati.LogicalInduction.Randomness
  Rati.LogicalInduction.Online

namespace Rati.LogicalInduction.TrainableInfra

/-! ## §1 Impossibility of Strictly Proper Single-Outcome Interval Scoring -/

section IntervalScoringImpossibility

/-- A single-outcome **interval scoring rule** assigning a rational score `S (b, a) y` to a
reported probability interval `(b, a)` and a single realized Boolean outcome `y : Bool`. -/
abbrev IntervalScore := (ℚ × ℚ) → Bool → ℚ

/-- Predicate stating that `(b, a)` is a valid probability interval `0 ≤ b ≤ a ≤ 1`. -/
def ValidInterval (b a : ℚ) : Prop :=
  0 ≤ b ∧ b ≤ a ∧ a ≤ 1

/-- Expected score of reported interval `(b, a)` under sharp Bernoulli probability `q : ℚ`. -/
def expIntervalScore (S : IntervalScore) (b a q : ℚ) : ℚ :=
  q * S (b, a) true + (1 - q) * S (b, a) false

/-- Knightian worst-case (maximin) expected score of reported interval `(b, a)` under credal
interval `[L, U]`, evaluated at its two extreme points `{L, U}`. -/
def minIntervalScore (S : IntervalScore) (b a L U : ℚ) : ℚ :=
  min (expIntervalScore S b a L) (expIntervalScore S b a U)

theorem expIntervalScore_eq_affine (S : IntervalScore) (b a q : ℚ) :
    expIntervalScore S b a q = S (b, a) false + q * (S (b, a) true - S (b, a) false) := by
  unfold expIntervalScore
  ring

theorem minIntervalScore_diag (S : IntervalScore) (b a q : ℚ) :
    minIntervalScore S b a q q = expIntervalScore S b a q := by
  simp [minIntervalScore]

/-- Because `q ↦ expIntervalScore S b a q` is affine in `q`, `minIntervalScore` lower-bounds
`expIntervalScore S b a q` for every `q ∈ [L, U]`. -/
theorem minIntervalScore_le_exp (S : IntervalScore) (b a : ℚ) {L U q : ℚ}
    (hLq : L ≤ q) (hqU : q ≤ U) :
    minIntervalScore S b a L U ≤ expIntervalScore S b a q := by
  unfold minIntervalScore
  rw [expIntervalScore_eq_affine, expIntervalScore_eq_affine, expIntervalScore_eq_affine]
  rcases le_or_gt (S (b, a) false) (S (b, a) true) with hle | hgt
  · have hstep : S (b, a) false + L * (S (b, a) true - S (b, a) false) ≤
        S (b, a) false + q * (S (b, a) true - S (b, a) false) := by
      have hmul : 0 ≤ (q - L) * (S (b, a) true - S (b, a) false) :=
        mul_nonneg (sub_nonneg.mpr hLq) (sub_nonneg.mpr hle)
      linarith
    exact le_trans (min_le_left _ _) hstep
  · have hstep : S (b, a) false + U * (S (b, a) true - S (b, a) false) ≤
        S (b, a) false + q * (S (b, a) true - S (b, a) false) := by
      have hmul : 0 ≤ (U - q) * (S (b, a) false - S (b, a) true) :=
        mul_nonneg (sub_nonneg.mpr hqU) (sub_nonneg.mpr hgt.le)
      linarith
    exact le_trans (min_le_right _ _) hstep

/-- The Knightian minimum `minIntervalScore S b a L U` is attained at an endpoint of `[L, U]`. -/
theorem minIntervalScore_attained (S : IntervalScore) (b a : ℚ) {L U : ℚ} (hLU : L ≤ U) :
    ∃ q : ℚ, L ≤ q ∧ q ≤ U ∧ expIntervalScore S b a q = minIntervalScore S b a L U := by
  unfold minIntervalScore
  rcases le_total (expIntervalScore S b a L) (expIntervalScore S b a U) with hle | hge
  · exact ⟨L, le_rfl, hLU, (min_eq_left hle).symm⟩
  · exact ⟨U, hLU, le_rfl, (min_eq_right hge).symm⟩

/-- **Exact Infimum Characterization (`minIntervalScore_eq_inf`)**:
For any `L ≤ U`, `minIntervalScore S b a L U` is the exact greatest lower bound of
`{expIntervalScore S b a q | q ∈ [L, U]}` over `ℚ`. -/
theorem minIntervalScore_eq_inf (S : IntervalScore) (b a : ℚ) {L U : ℚ} (hLU : L ≤ U) (c : ℚ) :
    c ≤ minIntervalScore S b a L U ↔
      ∀ q : ℚ, L ≤ q → q ≤ U → c ≤ expIntervalScore S b a q := by
  constructor
  · intro hc q hLq hqU
    exact le_trans hc (minIntervalScore_le_exp S b a hLq hqU)
  · intro hall
    exact le_min (hall L le_rfl hLU) (hall U hLU le_rfl)

/-- If `[L', U'] ⊆ [L, U]`, the Knightian worst-case score on `[L, U]` is at most that on
`[L', U']`. -/
theorem minIntervalScore_anti_subinterval (S : IntervalScore) (b a : ℚ)
    {L U L' U' : ℚ} (hLL' : L ≤ L') (hL'U' : L' ≤ U') (hU'U : U' ≤ U) :
    minIntervalScore S b a L U ≤ minIntervalScore S b a L' U' :=
  le_min (minIntervalScore_le_exp S b a hLL' (le_trans hL'U' hU'U))
    (minIntervalScore_le_exp S b a (le_trans hLL' hL'U') hU'U)

/-- Strict propriety of `S` for sharp beliefs `q ∈ [0, 1]`. -/
def IsStrictlyProperSharp (S : IntervalScore) : Prop :=
  ∀ q : ℚ, 0 ≤ q → q ≤ 1 → ∀ b a : ℚ, ValidInterval b a → (b, a) ≠ (q, q) →
    expIntervalScore S b a q < expIntervalScore S q q q

/-- Strict propriety of `S` under Knightian worst-case expectation across all valid intervals
`[L, U]` (`0 ≤ L ≤ U ≤ 1`). -/
def IsStrictlyProperInterval (S : IntervalScore) : Prop :=
  ∀ L U : ℚ, ValidInterval L U → ∀ b a : ℚ, ValidInterval b a → (b, a) ≠ (L, U) →
    minIntervalScore S b a L U < minIntervalScore S L U L U

theorem IsStrictlyProperInterval.toSharp {S : IntervalScore} (h : IsStrictlyProperInterval S) :
    IsStrictlyProperSharp S := by
  intro q hq0 hq1 b a hba hne
  have hqq : ValidInterval q q := ⟨hq0, le_rfl, hq1⟩
  simpa [minIntervalScore_diag] using h q q hqq b a hba hne

/-- Concrete sharp-strictly-proper interval scoring rule (penalized Brier score):
`S (b, a) y = -((y - b)^2 + (a - b)^2)`, demonstrating that `IsStrictlyProperSharp` IS
constructively satisfiable over `ℚ`. -/
def brierIntervalScore : IntervalScore :=
  fun ba y => -(((if y then (1 : ℚ) else 0) - ba.1) ^ 2 + (ba.2 - ba.1) ^ 2)

theorem brierIntervalScore_strictlyProperSharp : IsStrictlyProperSharp brierIntervalScore := by
  intro q _ _ b a _ hne
  unfold expIntervalScore brierIntervalScore
  have hdiff :
      (q * -((1 - q) ^ 2 + (q - q) ^ 2) + (1 - q) * -((0 - q) ^ 2 + (q - q) ^ 2)) -
      (q * -((1 - b) ^ 2 + (a - b) ^ 2) + (1 - q) * -((0 - b) ^ 2 + (a - b) ^ 2)) =
      (b - q) ^ 2 + (a - b) ^ 2 := by ring
  have hpos : 0 < (b - q) ^ 2 + (a - b) ^ 2 := by
    by_cases hbq : b = q
    · subst hbq
      have hab : a ≠ b := fun h => hne (by rw [h])
      have hne0 : a - b ≠ 0 := sub_ne_zero.mpr hab
      have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero hne0
      linarith
    · have hne0 : b - q ≠ 0 := sub_ne_zero.mpr hbq
      have hsq : 0 < (b - q) ^ 2 := sq_pos_of_ne_zero hne0
      have hsq2 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      linarith
  simp only [↓reduceIte, Bool.false_eq_true]
  linarith

/-- **Three-Interval Knightian Scoring Impossibility
(`strictly_proper_interval_scoring_impossible_three`)**:
Even on any single interior interval `[L, U]` (`0 < L < U < 1`) together with its two
one-sided extensions `[L, 1]` and `[0, U]`, NO single-outcome scoring rule `S : IntervalScore` can
be strictly proper under Knightian worst-case expectation! -/
theorem strictly_proper_interval_scoring_impossible_three (S : IntervalScore)
    {L U : ℚ} (hL0 : 0 < L) (hLU : L < U) (hU1 : U < 1)
    (hLU_R : minIntervalScore S L 1 L U < minIntervalScore S L U L U)
    (hLU_L : minIntervalScore S 0 U L U < minIntervalScore S L U L U)
    (hR : minIntervalScore S L U L 1 < minIntervalScore S L 1 L 1)
    (hL : minIntervalScore S L U 0 U < minIntervalScore S 0 U 0 U) :
    False := by
  rcases le_or_gt (S (L, U) false) (S (L, U) true) with hle | hgt
  · have h_eq_LU : minIntervalScore S L U L U = expIntervalScore S L U L := by
      unfold minIntervalScore
      apply min_eq_left
      rw [expIntervalScore_eq_affine, expIntervalScore_eq_affine]
      have hmul : 0 ≤ (U - L) * (S (L, U) true - S (L, U) false) :=
        mul_nonneg (sub_nonneg.mpr hLU.le) (sub_nonneg.mpr hle)
      linarith
    have h_eq_L1 : minIntervalScore S L U L 1 = expIntervalScore S L U L := by
      unfold minIntervalScore
      apply min_eq_left
      rw [expIntervalScore_eq_affine, expIntervalScore_eq_affine]
      have hmul : 0 ≤ (1 - L) * (S (L, U) true - S (L, U) false) :=
        mul_nonneg (sub_nonneg.mpr (le_trans hLU.le hU1.le)) (sub_nonneg.mpr hle)
      linarith
    have hsub : minIntervalScore S L 1 L 1 ≤ minIntervalScore S L 1 L U :=
      minIntervalScore_anti_subinterval S L 1 le_rfl hLU.le hU1.le
    linarith
  · have h_eq_LU : minIntervalScore S L U L U = expIntervalScore S L U U := by
      unfold minIntervalScore
      apply min_eq_right
      rw [expIntervalScore_eq_affine, expIntervalScore_eq_affine]
      have hmul : 0 ≤ (U - L) * (S (L, U) false - S (L, U) true) :=
        mul_nonneg (sub_nonneg.mpr hLU.le) (sub_nonneg.mpr hgt.le)
      linarith
    have h_eq_0U : minIntervalScore S L U 0 U = expIntervalScore S L U U := by
      unfold minIntervalScore
      apply min_eq_right
      rw [expIntervalScore_eq_affine, expIntervalScore_eq_affine]
      have hmul : 0 ≤ U * (S (L, U) false - S (L, U) true) :=
        mul_nonneg (le_trans hL0.le hLU.le) (sub_nonneg.mpr hgt.le)
      linarith
    have hsub : minIntervalScore S 0 U 0 U ≤ minIntervalScore S 0 U L U :=
      minIntervalScore_anti_subinterval S 0 U hL0.le hLU.le le_rfl
    linarith

/-- **FLAGSHIP IMPOSSIBILITY THEOREM (`strictly_proper_interval_scoring_impossible`)**:
NO single-outcome interval scoring rule `S : ℚ × ℚ → Bool → ℚ` can be strictly proper under
Knightian worst-case expectation `minIntervalScore` across valid intervals `[L, U]`! -/
theorem strictly_proper_interval_scoring_impossible (S : IntervalScore) :
    ¬ IsStrictlyProperInterval S := by
  intro hprop
  have hV_mid : ValidInterval (1 / 4) (3 / 4) := by unfold ValidInterval; norm_num
  have hV_R : ValidInterval (1 / 4) 1 := by unfold ValidInterval; norm_num
  have hV_L : ValidInterval 0 (3 / 4) := by unfold ValidInterval; norm_num
  have hne_R : ((1 / 4 : ℚ), (1 : ℚ)) ≠ (1 / 4, 3 / 4) := by norm_num
  have hne_L : ((0 : ℚ), (3 / 4 : ℚ)) ≠ (1 / 4, 3 / 4) := by norm_num
  exact strictly_proper_interval_scoring_impossible_three S
    (L := 1 / 4) (U := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (hprop (1 / 4) (3 / 4) hV_mid (1 / 4) 1 hV_R hne_R)
    (hprop (1 / 4) (3 / 4) hV_mid 0 (3 / 4) hV_L hne_L)
    (hprop (1 / 4) 1 hV_R (1 / 4) (3 / 4) hV_mid hne_R.symm)
    (hprop 0 (3 / 4) hV_L (1 / 4) (3 / 4) hV_mid hne_L.symm)

/-- Corollary explicitly negating simultaneous sharp & Knightian-interval strict propriety. -/
theorem strictly_proper_sharp_and_interval_impossible (S : IntervalScore) :
    ¬ (IsStrictlyProperSharp S ∧ IsStrictlyProperInterval S) :=
  fun h => strictly_proper_interval_scoring_impossible S h.2

end IntervalScoringImpossibility

/-! ## §2 Computable Bid-Ask Online Trainer (Dual Blackwell Steering) -/

section BidAskOnlineTrainer

variable {ι : Type*} [Fintype ι]

/-- **Bid-Ask Superadditive Advantage**: widening any sharp midpoint `p` to an interval
`bid ≤ p ≤ ask` weakly lowers both upper-side (`y - ask`) and lower-side (`bid - y`) arbitrage
for every nonnegative context weight `c ≥ 0`. -/
theorem bidAsk_arbitrage_le_midpoint {c y bid p ask : ℚ} (hc : 0 ≤ c)
    (hbp : bid ≤ p) (hpa : p ≤ ask) :
    c * (y - ask) ≤ c * (y - p) ∧ c * (bid - y) ≤ c * (p - y) :=
  ⟨mul_le_mul_of_nonneg_left (by linarith) hc, mul_le_mul_of_nonneg_left (by linarith) hc⟩

/-- Positive-part upper-arbitrage critic pressure `A = ∑ i, max 0 (S_up i) * c i`. -/
def upperPressure (c : ι → ℚ) (S_up : ι → ℚ) : ℚ :=
  ∑ i : ι, max 0 (S_up i) * c i

/-- Positive-part lower-arbitrage critic pressure `B = ∑ i, max 0 (S_lo i) * c i`. -/
def lowerPressure (c : ι → ℚ) (S_lo : ι → ℚ) : ℚ :=
  ∑ i : ι, max 0 (S_lo i) * c i

/-- Computable **Dual Blackwell Bid-Ask Predictor**: given context vector `c : ι → ℚ`, target
spread `δ ∈ [0, 1]`, and cumulative `(S_up, S_lo)` arbitrage vectors, outputs `(bid, ask)`
satisfying exact Blackwell steering against ALL outcomes `y ∈ [0, 1]` with spread `ask - bid = δ`!
* When upper pressure equals lower pressure (`A = B`), quotes the symmetric interval
  `[(1 - δ)/2, (1 + δ)/2]`.
* When upper pressure exceeds lower pressure (`B < A`), anchors high at `[1 - δ, 1]`.
* When lower pressure exceeds upper pressure (`A < B`), anchors low at `[0, δ]`. -/
def bidAskPredict (c : ι → ℚ) (δ : ℚ) (S_up S_lo : ι → ℚ) : ℚ × ℚ :=
  let A := upperPressure c S_up
  let B := lowerPressure c S_lo
  if A = B then ((1 - δ) / 2, (1 + δ) / 2)
  else if B < A then (1 - δ, 1)
  else (0, δ)

/-- Relation to `Online.blackwellDist` on `ι ⊕ ι`: whenever total positive arbitrage potential
`Z = ∑ x : ι ⊕ ι, max 0 (Sum.elim S_up S_lo x)` is positive, `upperPressure` and `lowerPressure`
are exact positive-scalar multiples of the `blackwellDist`-weighted critic pressures! -/
theorem pressure_eq_total_mul_blackwellDist [Nonempty ι] (c : ι → ℚ) (S_up S_lo : ι → ℚ)
    (hZ : 0 < ∑ x : ι ⊕ ι, max 0 (Sum.elim S_up S_lo x)) :
    upperPressure c S_up =
      (∑ x : ι ⊕ ι, max 0 (Sum.elim S_up S_lo x)) *
        (∑ i : ι, blackwellDist (Sum.elim S_up S_lo) (Sum.inl i) * c i) ∧
    lowerPressure c S_lo =
      (∑ x : ι ⊕ ι, max 0 (Sum.elim S_up S_lo x)) *
        (∑ i : ι, blackwellDist (Sum.elim S_up S_lo) (Sum.inr i) * c i) := by
  have hZne : (∑ x : ι ⊕ ι, max 0 (Sum.elim S_up S_lo x)) ≠ 0 := ne_of_gt hZ
  constructor
  · unfold upperPressure blackwellDist
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hZ, ↓reduceIte, Sum.elim_inl]
    field_simp [hZne]
  · unfold lowerPressure blackwellDist
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hZ, ↓reduceIte, Sum.elim_inr]
    field_simp [hZne]

/-- Exact validity of `bidAskPredict`: for any `0 ≤ δ ≤ 1`, `0 ≤ bid ≤ ask ≤ 1` and
`ask - bid = δ`. -/
theorem bidAskPredict_valid (c : ι → ℚ) {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (S_up S_lo : ι → ℚ) :
    let ba := bidAskPredict c δ S_up S_lo
    ValidInterval ba.1 ba.2 ∧ ba.2 - ba.1 = δ := by
  intro ba
  dsimp only [ba, bidAskPredict, ValidInterval]
  split_ifs <;> refine ⟨⟨by linarith, by linarith, by linarith⟩, by ring⟩

/-- **Exact Dual Blackwell Steering Inequality (`bidAskPredict_steering`)**:
For EVERY nonnegative context `c ≥ 0`, spread `0 ≤ δ ≤ 1`, cumulative state `(S_up, S_lo)`, and
EVERY realized outcome `y ∈ [0, 1]`, the dual Blackwell inner product is nonpositive! -/
theorem bidAskPredict_steering {c : ι → ℚ} (hc0 : ∀ i, 0 ≤ c i)
    {δ : ℚ} (hδ0 : 0 ≤ δ) (S_up S_lo : ι → ℚ) {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let ba := bidAskPredict c δ S_up S_lo
    (∑ i : ι, max 0 (S_up i) * (c i * (y - ba.2))) +
      (∑ i : ι, max 0 (S_lo i) * (c i * (ba.1 - y))) ≤ 0 := by
  intro ba
  have hA_nn : 0 ≤ upperPressure c S_up :=
    Finset.sum_nonneg fun i _ => mul_nonneg (le_max_left 0 _) (hc0 i)
  have hB_nn : 0 ≤ lowerPressure c S_lo :=
    Finset.sum_nonneg fun i _ => mul_nonneg (le_max_left 0 _) (hc0 i)
  have hfac1 : (∑ i : ι, max 0 (S_up i) * (c i * (y - ba.2))) =
      upperPressure c S_up * (y - ba.2) := by
    unfold upperPressure
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hfac2 : (∑ i : ι, max 0 (S_lo i) * (c i * (ba.1 - y))) =
      lowerPressure c S_lo * (ba.1 - y) := by
    unfold lowerPressure
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hfac1, hfac2]
  dsimp only [ba, bidAskPredict]
  split_ifs with hEq hLt
  · rw [hEq]
    have hid : lowerPressure c S_lo * (y - (1 + δ) / 2) +
        lowerPressure c S_lo * ((1 - δ) / 2 - y) = -(lowerPressure c S_lo * δ) := by ring
    rw [hid]
    nlinarith
  · have hid : upperPressure c S_up * (y - 1) + lowerPressure c S_lo * (1 - δ - y) =
        (upperPressure c S_up - lowerPressure c S_lo) * (y - 1) -
          lowerPressure c S_lo * δ := by ring
    rw [hid]
    have h1 : (upperPressure c S_up - lowerPressure c S_lo) * (y - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ lowerPressure c S_lo * δ := mul_nonneg hB_nn hδ0
    linarith
  · have hA_lt_B : upperPressure c S_up < lowerPressure c S_lo := by
      rcases lt_trichotomy (upperPressure c S_up) (lowerPressure c S_lo) with h | h | h
      · exact h
      · exact absurd h hEq
      · exact absurd h hLt
    have hid : upperPressure c S_up * (y - δ) + lowerPressure c S_lo * (0 - y) =
        (upperPressure c S_up - lowerPressure c S_lo) * y -
          upperPressure c S_up * δ := by ring
    rw [hid]
    have h1 : (upperPressure c S_up - lowerPressure c S_lo) * y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hy0
    have h2 : 0 ≤ upperPressure c S_up * δ := mul_nonneg hA_nn hδ0
    linarith

/-- **Computable Single-Step Bid-Ask Online Update (`bidAskTrainStep`)**:
Given context vector `c`, target spread `δ`, realized outcome `y`, and current cumulative
arbitrage state `(S_up, S_lo)`, computes `(bid, ask)` and updates both arbitrage accumulators. -/
def bidAskTrainStep (c : ι → ℚ) (δ : ℚ) (y : ℚ) (st : (ι → ℚ) × (ι → ℚ)) :
    (ι → ℚ) × (ι → ℚ) :=
  let ba := bidAskPredict c δ st.1 st.2
  (fun i => st.1 i + c i * (y - ba.2), fun i => st.2 i + c i * (ba.1 - y))

/-- Computable trajectory of cumulative `(S_up, S_lo)` arbitrage states against an **adaptive**
adversary `adv : ℕ → (ℚ × ℚ) → ℚ` that inspects the posted `(bid_t, ask_t)` before choosing
`y_t`! -/
def bidAskTrainAdaptiveState (ctx : ι → ℕ → ℚ) (Δ : ℕ → ℚ)
    (adv : ℕ → (ℚ × ℚ) → ℚ) : ℕ → (ι → ℚ) × (ι → ℚ)
  | 0 => (fun _ => 0, fun _ => 0)
  | t + 1 =>
    let st := bidAskTrainAdaptiveState ctx Δ adv t
    let ba := bidAskPredict (fun i => ctx i t) (Δ t) st.1 st.2
    bidAskTrainStep (fun i => ctx i t) (Δ t) (adv t ba) st

/-- Quoted `(bid_t, ask_t)` interval on round `t` under adaptive adversary `adv`. -/
def bidAskTrainAdaptiveQuote (ctx : ι → ℕ → ℚ) (Δ : ℕ → ℚ)
    (adv : ℕ → (ℚ × ℚ) → ℚ) (t : ℕ) : ℚ × ℚ :=
  let st := bidAskTrainAdaptiveState ctx Δ adv t
  bidAskPredict (fun i => ctx i t) (Δ t) st.1 st.2

/-- Realized adaptive outcome `y_t = adv t (bid_t, ask_t)` on round `t`. -/
def bidAskTrainAdaptiveOutcome (ctx : ι → ℕ → ℚ) (Δ : ℕ → ℚ)
    (adv : ℕ → (ℚ × ℚ) → ℚ) (t : ℕ) : ℚ :=
  adv t (bidAskTrainAdaptiveQuote ctx Δ adv t)

/-- Computable trajectory of cumulative `(S_up, S_lo)` states for any outcome sequence
`y : ℕ → ℚ`. -/
def bidAskTrainState (ctx : ι → ℕ → ℚ) (Δ : ℕ → ℚ) (y : ℕ → ℚ) (t : ℕ) :
    (ι → ℚ) × (ι → ℚ) :=
  bidAskTrainAdaptiveState ctx Δ (fun s _ => y s) t

/-- Quoted `(bid_t, ask_t)` interval on round `t` for outcome sequence `y : ℕ → ℚ`. -/
def bidAskTrainQuote (ctx : ι → ℕ → ℚ) (Δ : ℕ → ℚ) (y : ℕ → ℚ) (t : ℕ) : ℚ × ℚ :=
  bidAskTrainAdaptiveQuote ctx Δ (fun s _ => y s) t

theorem bidAskTrainAdaptive_valid_interval (ctx : ι → ℕ → ℚ) {Δ : ℕ → ℚ}
    (hΔ : ∀ t, 0 ≤ Δ t ∧ Δ t ≤ 1) (adv : ℕ → (ℚ × ℚ) → ℚ) (t : ℕ) :
    let ba := bidAskTrainAdaptiveQuote ctx Δ adv t
    ValidInterval ba.1 ba.2 ∧ ba.2 - ba.1 = Δ t :=
  bidAskPredict_valid (fun i => ctx i t) (hΔ t).1 (hΔ t).2 _ _

/-- **Valid-Interval Invariant (`bidAskTrain_valid_interval`)**:
For every round `t`, `0 ≤ bid_t ≤ ask_t ≤ 1` and `ask_t - bid_t = Δ t`. -/
theorem bidAskTrain_valid_interval (ctx : ι → ℕ → ℚ) {Δ : ℕ → ℚ}
    (hΔ : ∀ t, 0 ≤ Δ t ∧ Δ t ≤ 1) (y : ℕ → ℚ) (t : ℕ) :
    let ba := bidAskTrainQuote ctx Δ y t
    0 ≤ ba.1 ∧ ba.1 ≤ ba.2 ∧ ba.2 ≤ 1 :=
  (bidAskTrainAdaptive_valid_interval ctx hΔ (fun s _ => y s) t).1

theorem bidAskTrain_spread_eq (ctx : ι → ℕ → ℚ) {Δ : ℕ → ℚ}
    (hΔ : ∀ t, 0 ≤ Δ t ∧ Δ t ≤ 1) (y : ℕ → ℚ) (t : ℕ) :
    let ba := bidAskTrainQuote ctx Δ y t
    ba.2 - ba.1 = Δ t :=
  (bidAskTrainAdaptive_valid_interval ctx hΔ (fun s _ => y s) t).2

theorem bidAskTrainAdaptiveState_eq_sums (ctx : ι → ℕ → ℚ) (Δ : ℕ → ℚ)
    (adv : ℕ → (ℚ × ℚ) → ℚ) (T : ℕ) (i : ι) :
    (bidAskTrainAdaptiveState ctx Δ adv T).1 i =
      ∑ t ∈ Finset.range T,
        ctx i t * (bidAskTrainAdaptiveOutcome ctx Δ adv t -
          (bidAskTrainAdaptiveQuote ctx Δ adv t).2) ∧
    (bidAskTrainAdaptiveState ctx Δ adv T).2 i =
      ∑ t ∈ Finset.range T,
        ctx i t * ((bidAskTrainAdaptiveQuote ctx Δ adv t).1 -
          bidAskTrainAdaptiveOutcome ctx Δ adv t) := by
  induction T with
  | zero => simp [bidAskTrainAdaptiveState]
  | succ T ih =>
    constructor
    · rw [Finset.sum_range_succ, ← ih.1]
      rfl
    · rw [Finset.sum_range_succ, ← ih.2]
      rfl

/-- **FLAGSHIP ADAPTIVE BID-ASK NO-ARBITRAGE BOUND (`bidAskTrainAdaptive_arbitrage_bound_rat`)**:
For EVERY horizon `T`, EVERY `[0, 1]`-bounded context bank `ctx`, EVERY spread schedule
`Δ t ∈ [0, 1]`, EVERY adaptive adversary `adv` choosing `y_t ∈ [0, 1]` after seeing
`(bid_t, ask_t)`, and EVERY critic `i : ι`:
* Upper arbitrage `(max 0 (∑_{t < T} ctx i t * (y_t - ask_t))) ^ 2 ≤ 2 * |ι| * T`, AND
* Lower arbitrage `(max 0 (∑_{t < T} ctx i t * (bid_t - y_t))) ^ 2 ≤ 2 * |ι| * T`! -/
theorem bidAskTrainAdaptive_arbitrage_bound_rat {ctx : ι → ℕ → ℚ}
    (hctx : ∀ i t, 0 ≤ ctx i t ∧ ctx i t ≤ 1)
    {Δ : ℕ → ℚ} (hΔ : ∀ t, 0 ≤ Δ t ∧ Δ t ≤ 1)
    {adv : ℕ → (ℚ × ℚ) → ℚ}
    (hadv : ∀ t ba, ValidInterval ba.1 ba.2 → 0 ≤ adv t ba ∧ adv t ba ≤ 1)
    (T : ℕ) (i : ι) :
    max 0 (∑ t ∈ Finset.range T,
        ctx i t * (bidAskTrainAdaptiveOutcome ctx Δ adv t -
          (bidAskTrainAdaptiveQuote ctx Δ adv t).2)) ^ 2 ≤
      2 * (Fintype.card ι : ℚ) * (T : ℚ) ∧
    max 0 (∑ t ∈ Finset.range T,
        ctx i t * ((bidAskTrainAdaptiveQuote ctx Δ adv t).1 -
          bidAskTrainAdaptiveOutcome ctx Δ adv t)) ^ 2 ≤
      2 * (Fintype.card ι : ℚ) * (T : ℚ) := by
  let S : ℕ → ι ⊕ ι → ℚ := fun t =>
    Sum.elim (bidAskTrainAdaptiveState ctx Δ adv t).1 (bidAskTrainAdaptiveState ctx Δ adv t).2
  let g : ℕ → ι ⊕ ι → ℚ := fun t =>
    Sum.elim
      (fun j => ctx j t * (bidAskTrainAdaptiveOutcome ctx Δ adv t -
        (bidAskTrainAdaptiveQuote ctx Δ adv t).2))
      (fun j => ctx j t * ((bidAskTrainAdaptiveQuote ctx Δ adv t).1 -
        bidAskTrainAdaptiveOutcome ctx Δ adv t))
  have h0 : ∀ x : ι ⊕ ι, S 0 x = 0 := by
    rintro (j | j) <;> rfl
  have hstep : ∀ t (x : ι ⊕ ι), S (t + 1) x = S t x + g t x := by
    intro t x
    cases x <;> rfl
  have hsteer : ∀ t, ∑ x : ι ⊕ ι, max 0 (S t x) * g t x ≤ 0 := by
    intro t
    rw [Fintype.sum_sum_type]
    have hval := (bidAskTrainAdaptive_valid_interval ctx hΔ adv t).1
    have hy : 0 ≤ bidAskTrainAdaptiveOutcome ctx Δ adv t ∧
        bidAskTrainAdaptiveOutcome ctx Δ adv t ≤ 1 :=
      hadv t (bidAskTrainAdaptiveQuote ctx Δ adv t) hval
    exact bidAskPredict_steering (fun j => (hctx j t).1) (hΔ t).1
      (bidAskTrainAdaptiveState ctx Δ adv t).1 (bidAskTrainAdaptiveState ctx Δ adv t).2
      hy.1 hy.2
  have hnorm : ∀ t, ∑ x : ι ⊕ ι, g t x ^ 2 ≤ 2 * (Fintype.card ι : ℚ) := by
    intro t
    rw [Fintype.sum_sum_type]
    have hval := (bidAskTrainAdaptive_valid_interval ctx hΔ adv t).1
    have hy : 0 ≤ bidAskTrainAdaptiveOutcome ctx Δ adv t ∧
        bidAskTrainAdaptiveOutcome ctx Δ adv t ≤ 1 :=
      hadv t (bidAskTrainAdaptiveQuote ctx Δ adv t) hval
    have h1 : ∑ j : ι, g t (Sum.inl j) ^ 2 ≤ (Fintype.card ι : ℚ) := by
      calc ∑ j : ι, g t (Sum.inl j) ^ 2
          ≤ ∑ _j : ι, (1 : ℚ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            dsimp only [g, Sum.elim_inl]
            have hc := hctx j t
            have hdiff_le : bidAskTrainAdaptiveOutcome ctx Δ adv t -
                (bidAskTrainAdaptiveQuote ctx Δ adv t).2 ≤ 1 := by linarith [hy.2, hval.1, hval.2.1]
            have hdiff_ge : -1 ≤ bidAskTrainAdaptiveOutcome ctx Δ adv t -
                (bidAskTrainAdaptiveQuote ctx Δ adv t).2 := by linarith [hy.1, hval.2.2]
            have hprod_le : ctx j t * (bidAskTrainAdaptiveOutcome ctx Δ adv t -
                (bidAskTrainAdaptiveQuote ctx Δ adv t).2) ≤ 1 := by nlinarith
            have hprod_ge : -1 ≤ ctx j t * (bidAskTrainAdaptiveOutcome ctx Δ adv t -
                (bidAskTrainAdaptiveQuote ctx Δ adv t).2) := by nlinarith
            nlinarith
        _ = (Fintype.card ι : ℚ) := by simp
    have h2 : ∑ j : ι, g t (Sum.inr j) ^ 2 ≤ (Fintype.card ι : ℚ) := by
      calc ∑ j : ι, g t (Sum.inr j) ^ 2
          ≤ ∑ _j : ι, (1 : ℚ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            dsimp only [g, Sum.elim_inr]
            have hc := hctx j t
            have hdiff_le : (bidAskTrainAdaptiveQuote ctx Δ adv t).1 -
                bidAskTrainAdaptiveOutcome ctx Δ adv t ≤ 1 := by
              linarith [hy.1, hval.2.1, hval.2.2]
            have hdiff_ge : -1 ≤ (bidAskTrainAdaptiveQuote ctx Δ adv t).1 -
                bidAskTrainAdaptiveOutcome ctx Δ adv t := by linarith [hy.2, hval.1]
            have hprod_le : ctx j t * ((bidAskTrainAdaptiveQuote ctx Δ adv t).1 -
                bidAskTrainAdaptiveOutcome ctx Δ adv t) ≤ 1 := by nlinarith
            have hprod_ge : -1 ≤ ctx j t * ((bidAskTrainAdaptiveQuote ctx Δ adv t).1 -
                bidAskTrainAdaptiveOutcome ctx Δ adv t) := by nlinarith
            nlinarith
        _ = (Fintype.card ι : ℚ) := by simp
    linarith
  have hup := blackwell_coord_sq_le S g h0 hstep hsteer hnorm T (Sum.inl i)
  have hlo := blackwell_coord_sq_le S g h0 hstep hsteer hnorm T (Sum.inr i)
  have hsums := bidAskTrainAdaptiveState_eq_sums ctx Δ adv T i
  dsimp only [S, Sum.elim_inl, Sum.elim_inr] at hup hlo
  rw [hsums.1] at hup
  rw [hsums.2] at hlo
  constructor <;> linarith

/-- **Bid-Ask Online No-Arbitrage Theorem (`bidAskTrain_arbitrage_bound_rat`)**:
For EVERY horizon `T`, EVERY `[0, 1]` outcome sequence `y`, EVERY `[0, 1]` context bank `ctx`,
EVERY spread schedule `Δ t ∈ [0, 1]`, and EVERY critic `i : ι`:
* Upper arbitrage `(max 0 (∑_{t < T} ctx i t * (y t - ask_t))) ^ 2 ≤ 2 * |ι| * T`, AND
* Lower arbitrage `(max 0 (∑_{t < T} ctx i t * (bid_t - y t))) ^ 2 ≤ 2 * |ι| * T`! -/
theorem bidAskTrain_arbitrage_bound_rat {ctx : ι → ℕ → ℚ}
    (hctx : ∀ i t, 0 ≤ ctx i t ∧ ctx i t ≤ 1)
    {Δ : ℕ → ℚ} (hΔ : ∀ t, 0 ≤ Δ t ∧ Δ t ≤ 1)
    {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1)
    (T : ℕ) (i : ι) :
    max 0 (∑ t ∈ Finset.range T,
        ctx i t * (y t - (bidAskTrainQuote ctx Δ y t).2)) ^ 2 ≤
      2 * (Fintype.card ι : ℚ) * (T : ℚ) ∧
    max 0 (∑ t ∈ Finset.range T,
        ctx i t * ((bidAskTrainQuote ctx Δ y t).1 - y t)) ^ 2 ≤
      2 * (Fintype.card ι : ℚ) * (T : ℚ) :=
  bidAskTrainAdaptive_arbitrage_bound_rat hctx hΔ (fun t _ _ => hy t) T i

/-- Canonical decaying spread schedule `Δ t = 1 / (t + 1)` in `(0, 1]`. -/
def decaySpread (t : ℕ) : ℚ :=
  1 / ((t : ℚ) + 1)

theorem decaySpread_bounds (t : ℕ) : 0 ≤ decaySpread t ∧ decaySpread t ≤ 1 := by
  unfold decaySpread
  have hpos : (0 : ℚ) < (t : ℚ) + 1 := by positivity
  refine ⟨div_nonneg zero_le_one hpos.le, ?_⟩
  rw [div_le_one hpos]
  linarith [Nat.cast_nonneg (α := ℚ) t]

/-- **Vanishing-Spread Bid-Ask Calibration (`bidAskTrain_spread_shrinks_on_decay`)**:
Under the decaying spread schedule `Δ t = 1 / (t + 1)`, the quoted spread `ask_t - bid_t`
vanishes below any `ε > 0` for all sufficiently large `t` while maintaining the exact
`O(√(|ι| T))` Bid-Ask no-arbitrage bound at EVERY horizon `T`! -/
theorem bidAskTrain_spread_shrinks_on_decay {ctx : ι → ℕ → ℚ}
    (hctx : ∀ i t, 0 ≤ ctx i t ∧ ctx i t ≤ 1)
    {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) :
    (∀ ε : ℚ, 0 < ε → ∃ T₀ : ℕ, ∀ t ≥ T₀,
        (bidAskTrainQuote ctx decaySpread y t).2 -
          (bidAskTrainQuote ctx decaySpread y t).1 ≤ ε) ∧
    (∀ (T : ℕ) (i : ι),
        max 0 (∑ t ∈ Finset.range T,
            ctx i t * (y t - (bidAskTrainQuote ctx decaySpread y t).2)) ^ 2 ≤
          2 * (Fintype.card ι : ℚ) * (T : ℚ) ∧
        max 0 (∑ t ∈ Finset.range T,
            ctx i t * ((bidAskTrainQuote ctx decaySpread y t).1 - y t)) ^ 2 ≤
          2 * (Fintype.card ι : ℚ) * (T : ℚ)) := by
  refine ⟨?_, fun T i => bidAskTrain_arbitrage_bound_rat hctx decaySpread_bounds hy T i⟩
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨T₀, fun t ht => ?_⟩
  rw [bidAskTrain_spread_eq ctx decaySpread_bounds y t]
  unfold decaySpread
  have htpos : (0 : ℚ) < (t : ℚ) + 1 := by positivity
  have hT₀t : (T₀ : ℚ) ≤ (t : ℚ) := Nat.cast_le.mpr ht
  have hinv : 1 / ε < (t : ℚ) + 1 := by linarith
  have hmul : 1 < ε * ((t : ℚ) + 1) := by
    have := (div_lt_iff₀ hε).mp hinv
    linarith
  rw [div_le_iff₀ htpos]
  linarith

end BidAskOnlineTrainer

/-! ## §3 Infra-Solomonoff Convergence (`infra_solomonoff_log_mistake_bound_rat`) -/

section InfraSolomonoffConvergence

/-- A finite nonempty Knightian family of binary-tree `Semimeasure`s representing an imprecise
sequence-prediction hypothesis (Murphy chooses `j : Idx`). -/
structure InfraSemimeasure where
  Idx : Type
  idxFintype : Fintype Idx
  idxNonempty : Nonempty Idx
  val : Idx → Semimeasure

attribute [instance] InfraSemimeasure.idxFintype InfraSemimeasure.idxNonempty

/-- Lower cylinder probability of an `InfraSemimeasure` at finite binary string `x`. -/
def infraSemimeasureLower (Θ : InfraSemimeasure) (x : BitStr) : ℚ :=
  finMin (fun j : Θ.Idx => (Θ.val j).prob x)

/-- Upper cylinder probability of an `InfraSemimeasure` at finite binary string `x`. -/
def infraSemimeasureUpper (Θ : InfraSemimeasure) (x : BitStr) : ℚ :=
  finMax (fun j : Θ.Idx => (Θ.val j).prob x)

theorem infraSemimeasureLower_le (Θ : InfraSemimeasure) (j : Θ.Idx) (x : BitStr) :
    infraSemimeasureLower Θ x ≤ (Θ.val j).prob x :=
  finMin_le (fun i : Θ.Idx => (Θ.val i).prob x) j

theorem le_infraSemimeasureUpper (Θ : InfraSemimeasure) (j : Θ.Idx) (x : BitStr) :
    (Θ.val j).prob x ≤ infraSemimeasureUpper Θ x :=
  le_finMax (fun i : Θ.Idx => (Θ.val i).prob x) j

theorem infraSemimeasureLower_le_upper (Θ : InfraSemimeasure) (x : BitStr) :
    infraSemimeasureLower Θ x ≤ infraSemimeasureUpper Θ x :=
  finMin_le_finMax (fun i : Θ.Idx => (Θ.val i).prob x)

/-- The lower cylinder envelope `infraSemimeasureLower Θ` is itself a valid `Semimeasure`! -/
def InfraSemimeasure.lowerSemimeasure (Θ : InfraSemimeasure) : Semimeasure where
  prob := infraSemimeasureLower Θ
  nonneg x := le_finMin_iff.mpr fun j => (Θ.val j).nonneg x
  empty_le_one :=
    le_trans (infraSemimeasureLower_le Θ (Classical.arbitrary Θ.Idx) [])
      (Θ.val (Classical.arbitrary Θ.Idx)).empty_le_one
  superadd x := by
    unfold infraSemimeasureLower
    rw [le_finMin_iff]
    intro j
    exact le_trans
      (add_le_add (finMin_le (fun i : Θ.Idx => (Θ.val i).prob (x ++ [false])) j)
        (finMin_le (fun i : Θ.Idx => (Θ.val i).prob (x ++ [true])) j))
      ((Θ.val j).superadd x)

/-- Flattened prior weight `w k / |(ℋ k).Idx|` splitting each hypothesis's weight `w k` uniformly
across its internal Murphy credal points `j : (ℋ k).Idx`. -/
def infraFlatWeight {N : ℕ} (ℋ : Fin (N + 1) → InfraSemimeasure) (w : Fin (N + 1) → ℚ)
    (p : Σ k : Fin (N + 1), (ℋ k).Idx) : ℚ :=
  w p.1 / (Fintype.card (ℋ p.1).Idx : ℚ)

theorem infraFlatWeight_pos {N : ℕ} (ℋ : Fin (N + 1) → InfraSemimeasure) (w : Fin (N + 1) → ℚ)
    (hw_pos : ∀ k, 0 < w k) (p : Σ k : Fin (N + 1), (ℋ k).Idx) :
    0 < infraFlatWeight ℋ w p := by
  unfold infraFlatWeight
  have hcard : (0 : ℚ) < (Fintype.card (ℋ p.1).Idx : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  exact div_pos (hw_pos p.1) hcard

theorem infraFlatWeight_sum_eq_one {N : ℕ} (ℋ : Fin (N + 1) → InfraSemimeasure)
    (w : Fin (N + 1) → ℚ) (hw_sum : ∑ k : Fin (N + 1), w k = 1) :
    ∑ p : Σ k : Fin (N + 1), (ℋ k).Idx, infraFlatWeight ℋ w p = 1 := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ k : Fin (N + 1),
      ∑ _j : (ℋ k).Idx, infraFlatWeight ℋ w ⟨k, _j⟩ = w k := by
    intro k
    have hconst : (fun _j : (ℋ k).Idx => infraFlatWeight ℋ w ⟨k, _j⟩) =
        fun _ => w k / (Fintype.card (ℋ k).Idx : ℚ) := rfl
    rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_ne : (Fintype.card (ℋ k).Idx : ℚ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
    exact mul_div_cancel₀ (w k) hcard_ne
  simp_rw [hinner]
  exact hw_sum

/-- **Flattened Universal Infra-Mixture Semimeasure (`infraUnivSemimeasure`)**:
Mixes a finite family of Knightian hypotheses `ℋ : Fin (N + 1) → InfraSemimeasure` with positive
prior weights `w k` (`∑ w = 1`), splitting each hypothesis's weight uniformly across its internal
credal points `j : (ℋ k).Idx` (`w k / |(ℋ k).Idx|`). -/
def infraUnivSemimeasure {N : ℕ} (ℋ : Fin (N + 1) → InfraSemimeasure) (w : Fin (N + 1) → ℚ)
    (hw_pos : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin (N + 1), w k = 1) : Semimeasure :=
  univMixFin (fun p : Σ k : Fin (N + 1), (ℋ k).Idx => (ℋ p.1).val p.2)
    (infraFlatWeight ℋ w)
    (fun p => (infraFlatWeight_pos ℋ w hw_pos p).le)
    (infraFlatWeight_sum_eq_one ℋ w hw_sum).le

/-- Verification of all three binary-tree `Semimeasure` axioms for `infraUnivSemimeasure`. -/
theorem infraUnivSemimeasure_isSemimeasure {N : ℕ} (ℋ : Fin (N + 1) → InfraSemimeasure)
    (w : Fin (N + 1) → ℚ) (hw_pos : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin (N + 1), w k = 1) :
    let M := infraUnivSemimeasure ℋ w hw_pos hw_sum
    (∀ s, 0 ≤ M.prob s) ∧ M.prob [] ≤ 1 ∧
      ∀ s, M.prob (s ++ [false]) + M.prob (s ++ [true]) ≤ M.prob s :=
  ⟨(infraUnivSemimeasure ℋ w hw_pos hw_sum).nonneg,
    (infraUnivSemimeasure ℋ w hw_pos hw_sum).empty_le_one,
    (infraUnivSemimeasure ℋ w hw_pos hw_sum).superadd⟩

theorem infraUnivSemimeasure_isProbMeasure {N : ℕ} (ℋ : Fin (N + 1) → InfraSemimeasure)
    (hprob : ∀ k (j : (ℋ k).Idx), ((ℋ k).val j).IsProbMeasure)
    (w : Fin (N + 1) → ℚ) (hw_pos : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin (N + 1), w k = 1) :
    (infraUnivSemimeasure ℋ w hw_pos hw_sum).IsProbMeasure :=
  univMixFin_isProbMeasure (fun p : Σ k : Fin (N + 1), (ℋ k).Idx => (ℋ p.1).val p.2)
    (fun p => hprob p.1 p.2) (infraFlatWeight ℋ w)
    (fun p => (infraFlatWeight_pos ℋ w hw_pos p).le)
    (infraFlatWeight_sum_eq_one ℋ w hw_sum)

/-- **Exact Infra-Dominance (`infraUnivSemimeasure_dominates`)**:
For EVERY Knightian hypothesis `k : Fin (N + 1)`, EVERY internal Murphy choice `j : (ℋ k).Idx`,
and EVERY binary prefix `x : BitStr`:
`(w k / |(ℋ k).Idx|) * ((ℋ k).val j).prob x ≤ (infraUnivSemimeasure ℋ w).prob x`! -/
theorem infraUnivSemimeasure_dominates {N : ℕ} (ℋ : Fin (N + 1) → InfraSemimeasure)
    (w : Fin (N + 1) → ℚ) (hw_pos : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin (N + 1), w k = 1)
    (k : Fin (N + 1)) (j : (ℋ k).Idx) (x : BitStr) :
    (w k / (Fintype.card (ℋ k).Idx : ℚ)) * ((ℋ k).val j).prob x ≤
      (infraUnivSemimeasure ℋ w hw_pos hw_sum).prob x :=
  univMixFin_dominates (fun p : Σ m : Fin (N + 1), (ℋ m).Idx => (ℋ p.1).val p.2)
    (infraFlatWeight ℋ w)
    (fun p => (infraFlatWeight_pos ℋ w hw_pos p).le)
    (infraFlatWeight_sum_eq_one ℋ w hw_sum).le
    ⟨k, j⟩ x

/-- Helper combining prior complexity `(1/4)^kW ≤ w k` and credal size `|(ℋ k).Idx| ≤ 4^kI` into
a single dominance exponent `(1/4)^(kW + kI) ≤ w k / |(ℋ k).Idx|`. -/
theorem quarter_pow_add_le_flatWeight {w_k : ℚ} {c kW kI : ℕ}
    (hc_pos : 0 < c) (hwk : (1 / 4 : ℚ) ^ kW ≤ w_k) (hcard : (c : ℚ) ≤ (4 : ℚ) ^ kI) :
    (1 / 4 : ℚ) ^ (kW + kI) ≤ w_k / (c : ℚ) := by
  have hcQ : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr hc_pos
  have h4pos : (0 : ℚ) < (4 : ℚ) ^ kI := by positivity
  rw [pow_add]
  have hinv : (1 / 4 : ℚ) ^ kI = 1 / (4 : ℚ) ^ kI := by rw [one_div_pow]
  rw [hinv, mul_one_div]
  have h1 : (1 / 4 : ℚ) ^ kW / (4 : ℚ) ^ kI ≤ (1 / 4 : ℚ) ^ kW / (c : ℚ) :=
    div_le_div_of_nonneg_left (by positivity) hcQ hcard
  have h2 : (1 / 4 : ℚ) ^ kW / (c : ℚ) ≤ w_k / (c : ℚ) :=
    div_le_div_of_nonneg_right hwk hcQ.le
  exact le_trans h1 h2

/-- **FLAGSHIP LOGARITHMIC INFRA-SOLOMONOFF TAIL BOUND (`infra_solomonoff_log_mistake_bound_rat`)**:
If the true environment `P := (ℋ k).val j` is ANY probability measure inside ANY Knightian
hypothesis `ℋ k`, with `(1 / 4)^kW ≤ w k` (prior bits `kW ≈ ½ log₂(1 / w k)`),
`|(ℋ k).Idx| ≤ 4^kI` (credal complexity `kI ≈ ½ log₂(|(ℋ k).Idx|)`), and `8 / ε² ≤ d`, then for
EVERY horizon `T` and EVERY confidence level `m : ℕ`:
`P({s ∈ bitStrs T | d * (kW + kI + m) ≤ pathMistakes P M ε s}) ≤ (1 / 2) ^ m`! -/
theorem infra_solomonoff_log_mistake_bound_rat {N : ℕ} (ℋ : Fin (N + 1) → InfraSemimeasure)
    (w : Fin (N + 1) → ℚ) (hw_pos : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin (N + 1), w k = 1)
    (k : Fin (N + 1)) (j : (ℋ k).Idx) (hP : ((ℋ k).val j).IsProbMeasure)
    {ε : ℚ} (hε : 0 < ε) {kW kI d : ℕ}
    (hkW : (1 / 4 : ℚ) ^ kW ≤ w k)
    (hkI : (Fintype.card (ℋ k).Idx : ℚ) ≤ (4 : ℚ) ^ kI)
    (hd : 8 / ε ^ 2 ≤ d) (T m : ℕ) :
    ∑ s ∈ (bitStrs T).filter (fun s =>
        d * ((kW + kI) + m) ≤
          pathMistakes ((ℋ k).val j) (infraUnivSemimeasure ℋ w hw_pos hw_sum) ε s),
      ((ℋ k).val j).prob s ≤ (1 / 2 : ℚ) ^ m :=
  solomonoff_log_mistake_bound_rat hP hε
    (fun s => infraUnivSemimeasure_dominates ℋ w hw_pos hw_sum k j s)
    (quarter_pow_add_le_flatWeight Fintype.card_pos hkW hkI)
    hd T m

/-- **FLAGSHIP LOGARITHMIC INFRA-SOLOMONOFF EXPECTED MISTAKE BOUND
(`infra_solomonoff_expected_log_mistakes_rat`)**:
Under the same hypotheses, for EVERY horizon `T`, the expected number of `ε`-mistakes of
`infraUnivSemimeasure ℋ w` under any true environment `P = (ℋ k).val j` is uniformly bounded by
`d * ((kW + kI) + 2)` — exact `O((log₂(1 / w k) + log₂(|(ℋ k).Idx|)) / ε²)` purely over `ℚ`! -/
theorem infra_solomonoff_expected_log_mistakes_rat {N : ℕ} (ℋ : Fin (N + 1) → InfraSemimeasure)
    (w : Fin (N + 1) → ℚ) (hw_pos : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin (N + 1), w k = 1)
    (k : Fin (N + 1)) (j : (ℋ k).Idx) (hP : ((ℋ k).val j).IsProbMeasure)
    {ε : ℚ} (hε : 0 < ε) {kW kI d : ℕ}
    (hkW : (1 / 4 : ℚ) ^ kW ≤ w k)
    (hkI : (Fintype.card (ℋ k).Idx : ℚ) ≤ (4 : ℚ) ^ kI)
    (hd : 8 / ε ^ 2 ≤ d) (T : ℕ) :
    ∑ s ∈ bitStrs T,
      ((ℋ k).val j).prob s *
        (pathMistakes ((ℋ k).val j) (infraUnivSemimeasure ℋ w hw_pos hw_sum) ε s : ℚ) ≤
      (d : ℚ) * (((kW + kI : ℕ) : ℚ) + 2) :=
  solomonoff_expected_log_mistakes_rat hP hε
    (fun s => infraUnivSemimeasure_dominates ℋ w hw_pos hw_sum k j s)
    (quarter_pow_add_le_flatWeight Fintype.card_pos hkW hkI)
    hd T

end InfraSolomonoffConvergence

end Rati.LogicalInduction.TrainableInfra

/-! ## §4 The `sa`-Measure & `InfraDist` Monad (`AMeasure.bind`, `InfraDist.bind`) -/

namespace Rati.Cartesian.InfraBayesian

namespace AMeasure

variable {E F G : Type}

/-- Structural extensionality lemma for `AMeasure E`. -/
theorem eq_of_m_b {μ ν : AMeasure E} (hm : μ.m = ν.m) (hb : μ.b = ν.b) : μ = ν := by
  cases μ
  cases ν
  simp only [mk.injEq]
  exact ⟨hm, hb⟩

/-- Monadic unit `pure e := dirac e` for `AMeasure E`. -/
def pure [DecidableEq E] (e : E) : AMeasure E :=
  AMeasure.dirac e

/-- Monadic Kleisli composition `μ.bind K` of an `sa`-measure `μ : AMeasure E` with a Markov /
`sa`-measure kernel `K : E → AMeasure F`:
* `m f := ∑ e, μ.m e * (K e).m f`
* `b := μ.b + ∑ e, μ.m e * (K e).b` -/
def bind [Fintype E] (μ : AMeasure E) (K : E → AMeasure F) : AMeasure F where
  m f := ∑ e : E, μ.m e * (K e).m f
  b := μ.b + ∑ e : E, μ.m e * (K e).b
  m_nonneg f := Finset.sum_nonneg fun e _ => mul_nonneg (μ.m_nonneg e) ((K e).m_nonneg f)

/-- **Exact `sa`-Measure Monad Evaluation Law (`AMeasure.eval_bind`)**:
`(μ.bind K).eval g = μ.eval (fun e => (K e).eval g)`! -/
theorem eval_bind [Fintype E] [Fintype F] (μ : AMeasure E) (K : E → AMeasure F) (g : F → ℚ) :
    (μ.bind K).eval g = μ.eval (fun e => (K e).eval g) := by
  unfold eval bind
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsplit :
      (∑ e : E, μ.m e * ((∑ f : F, (K e).m f * g f) + (K e).b)) =
      (∑ e : E, ∑ f : F, μ.m e * (K e).m f * g f) + ∑ e : E, μ.m e * (K e).b := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => by ring
  rw [hsplit]
  ring

/-- **Left Identity Monad Law (`AMeasure.bind_pure_left`)**:
`(AMeasure.dirac e).bind K = K e`. -/
theorem bind_pure_left [Fintype E] [DecidableEq E] (e : E) (K : E → AMeasure F) :
    (AMeasure.dirac e).bind K = K e := by
  apply eq_of_m_b
  · funext f
    unfold bind dirac
    dsimp only
    have h1 : (∑ x : E, (if x = e then (1 : ℚ) else 0) * (K x).m f) =
        ∑ x : E, if x = e then (K x).m f else 0 := by
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [h1, Finset.sum_ite_eq' Finset.univ e]
    simp
  · unfold bind dirac
    dsimp only
    have h1 : (∑ x : E, (if x = e then (1 : ℚ) else 0) * (K x).b) =
        ∑ x : E, if x = e then (K x).b else 0 := by
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [h1, Finset.sum_ite_eq' Finset.univ e]
    simp

theorem bind_pure_left' [Fintype E] [DecidableEq E] (e : E) (K : E → AMeasure F) :
    (AMeasure.pure e).bind K = K e :=
  bind_pure_left e K

/-- **Right Identity Monad Law (`AMeasure.bind_pure_right`)**:
`μ.bind AMeasure.dirac = μ`. -/
theorem bind_pure_right [Fintype E] [DecidableEq E] (μ : AMeasure E) :
    μ.bind AMeasure.dirac = μ := by
  apply eq_of_m_b
  · funext f
    unfold bind dirac
    dsimp only
    have h1 : (∑ e : E, μ.m e * (if f = e then (1 : ℚ) else 0)) =
        ∑ e : E, if e = f then μ.m e else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : e = f
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [h1, Finset.sum_ite_eq' Finset.univ f]
    simp
  · unfold bind dirac
    simp

theorem bind_pure_right' [Fintype E] [DecidableEq E] (μ : AMeasure E) :
    μ.bind AMeasure.pure = μ :=
  bind_pure_right μ

/-- **Associativity Monad Law (`AMeasure.bind_assoc`)**:
`(μ.bind K).bind L = μ.bind (fun e => (K e).bind L)`. -/
theorem bind_assoc [Fintype E] [Fintype F] (μ : AMeasure E)
    (K : E → AMeasure F) (L : F → AMeasure G) :
    (μ.bind K).bind L = μ.bind (fun e => (K e).bind L) := by
  apply eq_of_m_b
  · funext g
    unfold bind
    dsimp only
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  · unfold bind
    dsimp only
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [add_assoc]
    congr 1
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

/-- Exact mass formula under `AMeasure.bind`: `(μ.bind K).mass = ∑ e, μ.m e * (K e).mass`. -/
theorem mass_bind [Fintype E] [Fintype F] (μ : AMeasure E) (K : E → AMeasure F) :
    (μ.bind K).mass = ∑ e : E, μ.m e * (K e).mass := by
  unfold mass bind
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]

/-- Binding a probability measure along a Markov kernel of probability measures yields a
probability measure (`AMeasure.isProb_bind`). -/
theorem isProb_bind [Fintype E] [Fintype F] {μ : AMeasure E} {K : E → AMeasure F}
    (hμ : μ.IsProb) (hK : ∀ e, (K e).IsProb) :
    (μ.bind K).IsProb := by
  constructor
  · rw [mass_bind]
    simp_rw [fun e => (hK e).1, mul_one]
    exact hμ.1
  · unfold bind
    dsimp only
    simp_rw [fun e => (hK e).2, mul_zero, Finset.sum_const_zero, add_zero]
    exact hμ.2

/-- Pushforward is the special case of `AMeasure.bind` along deterministic transitions
`e ↦ AMeasure.dirac (h e)`. -/
theorem bind_dirac_eq_pushforward [Fintype E] [DecidableEq F] (h : E → F) (μ : AMeasure E) :
    μ.bind (fun e => AMeasure.dirac (h e)) = μ.pushforward h := by
  apply eq_of_m_b
  · funext f
    unfold bind dirac pushforward
    dsimp only
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : h e = f
    · simp [he]
    · simp [he, Ne.symm he]
  · unfold bind dirac pushforward
    simp

end AMeasure

namespace InfraDist

variable {E F G : Type}

/-- Monadic unit `pure e := singleton (AMeasure.dirac e)` for `InfraDist E`. -/
def pure [DecidableEq E] (e : E) : InfraDist E :=
  InfraDist.singleton (AMeasure.dirac e)

@[simp]
theorem eval_pure [Fintype E] [DecidableEq E] (e : E) (f : E → ℚ) :
    (InfraDist.pure e).eval f = f e := by
  simp [InfraDist.pure]

/-- **Monadic Kleisli Composition for `InfraDist` (`InfraDist.bind`)**:
Composes a first-stage Knightian belief `Θ : InfraDist E` with a state-contingent Knightian
transition kernel `K : E → InfraDist F`. Murphy chooses BOTH a first-stage measure `i : Θ.Idx`
and a state-contingent second-stage response `f : ∀ e : E, (K e).Idx`. -/
def bind [Fintype E] [DecidableEq E] (Θ : InfraDist E) (K : E → InfraDist F) : InfraDist F where
  Idx := Θ.Idx × (∀ e : E, (K e).Idx)
  idxFintype := inferInstance
  idxNonempty := ⟨(Classical.arbitrary Θ.Idx, fun e => Classical.arbitrary (K e).Idx)⟩
  val p := (Θ.val p.1).bind (fun e => (K e).val (p.2 e))

/-- **FLAGSHIP BELLMAN / DYNAMIC-CONSISTENCY MONAD INTERCHANGE LAW (`InfraDist.eval_bind`)**:
For EVERY finite `InfraDist E`, EVERY Knightian transition kernel `K : E → InfraDist F`, and EVERY
payoff `g : F → ℚ`:
`(Θ.bind K).eval g = Θ.eval (fun e => (K e).eval g)`! -/
theorem eval_bind [Fintype E] [DecidableEq E] [Fintype F]
    (Θ : InfraDist E) (K : E → InfraDist F) (g : F → ℚ) :
    (Θ.bind K).eval g = Θ.eval (fun e => (K e).eval g) := by
  apply le_antisymm
  · rcases Θ.eval_exists (fun e => (K e).eval g) with ⟨i₀, hi₀⟩
    have hex : ∀ e : E, ∃ j : (K e).Idx, (K e).eval g = ((K e).val j).eval g :=
      fun e => (K e).eval_exists g
    choose f₀ hf₀ using hex
    calc (Θ.bind K).eval g
        ≤ ((Θ.bind K).val (i₀, f₀)).eval g := (Θ.bind K).eval_le g (i₀, f₀)
      _ = (Θ.val i₀).eval (fun e => ((K e).val (f₀ e)).eval g) :=
          AMeasure.eval_bind (Θ.val i₀) (fun e => (K e).val (f₀ e)) g
      _ = (Θ.val i₀).eval (fun e => (K e).eval g) := by
          congr 1; funext e; exact (hf₀ e).symm
      _ = Θ.eval (fun e => (K e).eval g) := hi₀.symm
  · rw [InfraDist.le_eval_iff]
    rintro ⟨i, f⟩
    change Θ.eval (fun e => (K e).eval g) ≤ ((Θ.val i).bind (fun e => (K e).val (f e))).eval g
    rw [AMeasure.eval_bind]
    exact le_trans (Θ.eval_le (fun e => (K e).eval g) i)
      ((Θ.val i).eval_mono fun e => (K e).eval_le g (f e))

/-- Dual optimistic Bellman interchange law for `upperEval`:
`(Θ.bind K).upperEval g = Θ.upperEval (fun e => (K e).upperEval g)`. -/
theorem upperEval_bind [Fintype E] [DecidableEq E] [Fintype F]
    (Θ : InfraDist E) (K : E → InfraDist F) (g : F → ℚ) :
    (Θ.bind K).upperEval g = Θ.upperEval (fun e => (K e).upperEval g) := by
  apply le_antisymm
  · unfold upperEval
    rw [finMax_le_iff]
    rintro ⟨i, f⟩
    change ((Θ.val i).bind (fun e => (K e).val (f e))).eval g ≤
      finMax (fun j : Θ.Idx => (Θ.val j).eval (fun e => (K e).upperEval g))
    rw [AMeasure.eval_bind]
    exact le_trans
      ((Θ.val i).eval_mono fun e => le_finMax (fun j => ((K e).val j).eval g) (f e))
      (le_finMax (fun j : Θ.Idx => (Θ.val j).eval (fun e => (K e).upperEval g)) i)
  · rcases finMax_exists (fun i : Θ.Idx => (Θ.val i).eval (fun e => (K e).upperEval g)) with
      ⟨i₀, hi₀⟩
    have hex : ∀ e : E, ∃ j : (K e).Idx, (K e).upperEval g = ((K e).val j).eval g :=
      fun e => finMax_exists (fun j => ((K e).val j).eval g)
    choose f₀ hf₀ using hex
    calc Θ.upperEval (fun e => (K e).upperEval g)
        = (Θ.val i₀).eval (fun e => (K e).upperEval g) := hi₀
      _ = (Θ.val i₀).eval (fun e => ((K e).val (f₀ e)).eval g) := by
          congr 1; funext e; exact hf₀ e
      _ = ((Θ.bind K).val (i₀, f₀)).eval g :=
          (AMeasure.eval_bind (Θ.val i₀) (fun e => (K e).val (f₀ e)) g).symm
      _ ≤ (Θ.bind K).upperEval g :=
          le_finMax (fun p : (Θ.bind K).Idx => ((Θ.bind K).val p).eval g) (i₀, f₀)

/-- **Left Identity (`eval`-equivalence)**: `((pure e).bind K).eval g = (K e).eval g`. -/
theorem eval_bind_pure_left [Fintype E] [DecidableEq E] [Fintype F]
    (e : E) (K : E → InfraDist F) (g : F → ℚ) :
    ((InfraDist.pure e).bind K).eval g = (K e).eval g := by
  rw [eval_bind, eval_pure]

/-- **Right Identity (`eval`-equivalence)**: `(Θ.bind pure).eval g = Θ.eval g`. -/
theorem eval_bind_pure_right [Fintype E] [DecidableEq E]
    (Θ : InfraDist E) (g : E → ℚ) :
    (Θ.bind InfraDist.pure).eval g = Θ.eval g := by
  rw [eval_bind]
  congr 1
  funext e
  exact eval_pure e g

/-- **Associativity (`eval`-equivalence)**:
`((Θ.bind K).bind L).eval g = (Θ.bind (fun e => (K e).bind L)).eval g`. -/
theorem eval_bind_assoc [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype G]
    (Θ : InfraDist E) (K : E → InfraDist F) (L : F → InfraDist G) (g : G → ℚ) :
    ((Θ.bind K).bind L).eval g = (Θ.bind (fun e => (K e).bind L)).eval g := by
  rw [eval_bind, eval_bind, eval_bind]
  congr 1
  funext e
  rw [eval_bind]

end InfraDist

end Rati.Cartesian.InfraBayesian

/-! ## §5 Kernel-Verified Concrete Rational Benchmarks -/

namespace Rati.LogicalInduction.TrainableInfra

section Benchmarks

/-- Two-point Knightian first-stage coin `P(true) ∈ [1/4, 3/4]`. -/
def benchStage1 : InfraDist Bool where
  Idx := Bool
  idxFintype := inferInstance
  idxNonempty := ⟨true⟩
  val
    | false =>
        { m := fun b => if b then 1 / 4 else 3 / 4
          b := 0
          m_nonneg := fun b => by cases b <;> norm_num }
    | true =>
        { m := fun b => if b then 3 / 4 else 1 / 4
          b := 0
          m_nonneg := fun b => by cases b <;> norm_num }

/-- State-contingent Knightian `sa`-measure transition kernel `K : Bool → InfraDist Bool`:
* From `true`: crisp transitions with `P(true | true) ∈ [1/2, 1]`.
* From `false`: affine `sa`-measures with `P(true | false) ∈ [0, 1/2]` and nonzero offset
  `b = 1/10`, testing both Knightian ambiguity and affine offsets simultaneously! -/
def benchKernel : Bool → InfraDist Bool
  | true =>
      { Idx := Bool
        idxFintype := inferInstance
        idxNonempty := ⟨true⟩
        val := fun
          | false =>
              { m := fun b => if b then 1 / 2 else 1 / 2
                b := 0
                m_nonneg := fun b => by cases b <;> norm_num }
          | true =>
              { m := fun b => if b then 1 else 0
                b := 0
                m_nonneg := fun b => by cases b <;> norm_num } }
  | false =>
      { Idx := Bool
        idxFintype := inferInstance
        idxNonempty := ⟨true⟩
        val := fun
          | false =>
              { m := fun b => if b then 0 else 1
                b := 1 / 10
                m_nonneg := fun b => by cases b <;> norm_num }
          | true =>
              { m := fun b => if b then 1 / 2 else 1 / 2
                b := 1 / 10
                m_nonneg := fun b => by cases b <;> norm_num } }

/-- **Kernel-Verified 2-Step Knightian Transition Monad Benchmark (`bench_infraDist_eval_bind`)**:
Verifies exact Bellman dynamic consistency `(benchStage1.bind benchKernel).eval g =
benchStage1.eval (fun e => (benchKernel e).eval g)` on BOTH payoffs `g₁ = 𝟙_{true}` (`= 1/5`) and
`g₂ = 𝟙_{false}` (`= 3/20`), where Murphy flips from `P(true) = 1/4` to `P(true) = 3/4`! -/
theorem bench_infraDist_eval_bind :
    let g₁ : Bool → ℚ := fun b => if b then 1 else 0
    let g₂ : Bool → ℚ := fun b => if b then 0 else 1
    (benchStage1.bind benchKernel).eval g₁ = 1 / 5 ∧
    (benchStage1.bind benchKernel).eval g₂ = 3 / 20 := by
  intro g₁ g₂
  rw [InfraDist.eval_bind, InfraDist.eval_bind]
  constructor <;>
    simp only [InfraDist.eval, AMeasure.eval, benchStage1, benchKernel, finMin_bool,
      Fintype.sum_bool, g₁, g₂, ↓reduceIte, Bool.false_eq_true] <;>
    norm_num

/-- **Kernel-Verified Bid-Ask Online Trainer Benchmark (`bench_bidAsk_trainer`)**:
Runs 2 steps of `bidAskTrainQuote` with constant context `ctx = 1`, decaying spread
`Δ t = 1 / (t + 2)`, and outcomes `y = [1, 0]`, confirming valid `[0, 1]` intervals, exact initial
centered quote `[1/4, 3/4]` at `t = 0` (`A = B = 0`), and active upper Blackwell steering to
`[2/3, 1]` at `t = 1` (`S_up = 1/4 > 0`, `S_lo = -3/4`, so `B = 0 < 1/4 = A`)! -/
theorem bench_bidAsk_trainer :
    let ctx : Unit → ℕ → ℚ := fun _ _ => 1
    let Δ : ℕ → ℚ := fun t => 1 / ((t : ℚ) + 2)
    let y : ℕ → ℚ := fun t => if t = 0 then 1 else 0
    bidAskTrainQuote ctx Δ y 0 = (1 / 4, 3 / 4) ∧
    bidAskTrainQuote ctx Δ y 1 = (2 / 3, 1) ∧
    (∀ t, ValidInterval (bidAskTrainQuote ctx Δ y t).1
      (bidAskTrainQuote ctx Δ y t).2) := by
  intro ctx Δ y
  have hΔ : ∀ t, 0 ≤ Δ t ∧ Δ t ≤ 1 := fun t => by
    dsimp only [Δ]
    have hpos : (0 : ℚ) < (t : ℚ) + 2 := by positivity
    refine ⟨div_nonneg zero_le_one hpos.le, ?_⟩
    rw [div_le_one hpos]
    linarith [Nat.cast_nonneg (α := ℚ) t]
  refine ⟨?_, ?_, fun t => bidAskTrain_valid_interval ctx hΔ y t⟩
  · simp only [bidAskTrainQuote, bidAskTrainAdaptiveQuote, bidAskTrainAdaptiveState,
      bidAskPredict, upperPressure, lowerPressure, Fintype.sum_unique, ctx, Δ]
    norm_num
  · simp only [bidAskTrainQuote, bidAskTrainAdaptiveQuote, bidAskTrainAdaptiveState,
      bidAskTrainStep, bidAskPredict, upperPressure, lowerPressure, Fintype.sum_unique,
      ctx, Δ, y]
    norm_num

end Benchmarks

end Rati.LogicalInduction.TrainableInfra
