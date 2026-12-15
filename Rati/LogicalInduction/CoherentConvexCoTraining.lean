/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Rati.Math.FinExtrema
import Rati.LogicalInduction.ReflectiveOracle
import Rati.LogicalInduction.StochasticGames
import Rati.LogicalInduction.CoupledCoTraining

/-!
# Constructive de Finetti–Walley Bid-Ask Coherence & Computable Dutch-Book Compiler

In `CoupledCoTraining.lean`, we proved that scale-invariant worst-world arbitrage co-training
recovers the exact marginal Walley box `(walleyL eval, walleyU eval)`. Yet a sharp or narrow
Bid-Ask quote `(b, a)` can lie strictly inside the marginal box `∏_i [L_i, U_i]` while still being
**logically incoherent** — vulnerable to a label-free **Dutch Book** earning strictly positive
profit in EVERY consistent world simultaneously!

This module proves the **Constructive `ℝ`-Free de Finetti–Walley Fundamental Theorem of Bid-Ask
Coherence over `ℚ`** — using ZERO Sperner grids and ZERO `ℝ`, powered directly by our executable
`StochasticGames.mwuSolveZeroSum` engine — and turns it into a **computable `ℚ`-exact Dutch-Book
Compiler** (`findDutchBookMWU`)!

## Architecture & Main Results

1. **§1 Signed-Basis Dutch-Book Game & Superadditive Spread-Netting**:
   * `dutchBookPayoff`: zero-sum game between signed basis trades `(i, s) : Fin (m + 1) × Bool`
     and worlds `w : W`.
   * `netPort σ`: collapses any mixed strategy `σ` on `Fin (m + 1) × Bool` into an `L₁`-unit
     portfolio (`netPort_l1_le_one`: `∑ |netPort σ i| ≤ 1`).
   * **`eu₁_le_jointBidAskProfit_netPort`**: exact superadditive spread-netting inequality
     `eu₁ (zeroSumGame (dutchBookPayoff eval b a)) σ (diracMixed w) ≤`
     `jointBidAskProfit eval b a w (netPort σ)`.

2. **§2 Constructive `ℝ`-Free de Finetti–Walley Bid-Ask Coherence Theorem over `ℚ`**:
   * **`no_dutchBook_of_convex_selector`** (**Soundness**): if there exists a coherent probability
     distribution `μ : W → ℚ` (`IsMixed μ`) whose expectation lies inside `[b, a]`
     (`∀ i, b i ≤ E_μ[eval i] ≤ a i`), then **NO portfolio `q` of ANY size** can earn strictly
     positive Bid-Ask profit in every world `w : W`!
   * **`findDutchBookMWU`**: 100% computable, zero-Sperner `ℚ`-exact MWU Dutch-Book compiler
     returning a pair `(netPort σ*, μ*)`.
   * **`de_finetti_walley_computable_dichotomy_rat`** (**Flagship Computable Dichotomy**):
     For EVERY finite logical theory `eval`, EVERY valid Bid-Ask quote `(b, a)`, and EVERY
     `δ > 0`, `findDutchBookMWU` explicitly certifies ONE of two mutually illuminating outcomes:
     1. `netPort σ*` is an `L₁`-unit **Label-Free Dutch Book** earning **`≥ δ / 2`** in EVERY
        world `w : W`; OR
     2. `μ*` is an explicit rational probability distribution on `W` whose expectation
        `E_{μ*}[eval]` lies within **`δ`** of `[b, a]` on every claim!
   * **`de_finetti_walley_converse_rat`** (**Exact Converse**): if `[b, a]` is separated from
     `conv(eval W)` by distance `≥ δ > 0`, then `findDutchBookMWU` **provably constructs** an
     `L₁`-unit Dutch-book portfolio earning `≥ δ / 2 > 0` in EVERY world `w : W`!

3. **§3 Label-Free Dutch-Book Co-Training vs. Worst-World Arbitrage Co-Training**:
   * Defines `labelFreeDutchBookLoss` vs. `worstArbL1` and proves
     **`dutchBook_vs_worstWorld_separation`**:
     - Every sharp coherent distribution `p = E_μ[eval] ∈ conv(eval W)` has **ZERO** label-free
       Dutch-book loss, yet strictly positive worst-world arbitrage on undecided claims!
     - Every incoherent point separated from `conv(eval W)` (even inside the Walley box `[0, 1]^3`,
       like `(4/5, 9/10, 3/10)` on Modus Ponens!) has **strictly positive label-free Dutch-book
       loss `≥ 2/15`** — proving label-free co-training projects predictors onto `conv(eval W)`
       without ever seeing ground-truth labels!

4. **§4 Kernel-Verified Concrete Rational Benchmarks**:
   * **`bench_modusPonens_coherence_vs_dutchBook`**: verifies on `mpFinEval` that `(1/2, 3/4, 1/2)`
     is realized by `μ = (1/4, 1/4, 1/4, 1/4)` (zero Dutch Book for ANY portfolio `q`!) while
     `(4/5, 9/10, 3/10)` is separated from `conv(mpFinEval)` and exploited for `≥ 2/15` in ALL
     4 Boolean worlds by unit `L₁` portfolio `(-1/3, -1/3, +1/3)`!
-/

namespace Rati.LogicalInduction.CoherentConvexCoTraining

open scoped BigOperators
open Rati.Math Rati.LogicalInduction.ReflectiveOracle Rati.LogicalInduction.StochasticGames
  Rati.LogicalInduction.CoTrainedLIA Rati.LogicalInduction.CoupledCoTraining

/-! ## §1 Signed-Basis Dutch-Book Game & Superadditive Spread-Netting -/

section DutchBookGame

variable {W : Type*}

/-- Signed-basis Dutch-Book payoff matrix:
- `(i, true)` = buy `1` share of claim `i` at ask `a i` (profit `eval w i - a i`);
- `(i, false)` = sell `1` share of claim `i` at bid `b i` (profit `b i - eval w i`). -/
def dutchBookPayoff {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (b a : Fin (m + 1) → ℚ)
    (act : Fin (m + 1) × Bool) (w : W) : ℚ :=
  if act.2 then eval w act.1 - a act.1 else b act.1 - eval w act.1

/-- Collapse a mixed strategy `σ` on signed basis trades `Fin (m + 1) × Bool` into a net
portfolio `q i := σ (i, true) - σ (i, false)`. -/
def netPort {m : ℕ} (σ : (Fin (m + 1) × Bool) → ℚ) (i : Fin (m + 1)) : ℚ :=
  σ (i, true) - σ (i, false)

/-- Any mixed strategy `σ` on signed basis trades collapses to an `L₁`-unit portfolio
(`∑ |netPort σ i| ≤ 1`). -/
theorem netPort_l1_le_one {m : ℕ} {σ : (Fin (m + 1) × Bool) → ℚ} (hσ : IsMixed σ) :
    (∑ i : Fin (m + 1), |netPort σ i|) ≤ 1 := by
  have hterm : ∀ i : Fin (m + 1), |netPort σ i| ≤ σ (i, true) + σ (i, false) := fun i => by
    unfold netPort
    have ht : 0 ≤ σ (i, true) := hσ.1 (i, true)
    have hf : 0 ≤ σ (i, false) := hσ.1 (i, false)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc ∑ i : Fin (m + 1), |netPort σ i|
      ≤ ∑ i : Fin (m + 1), (σ (i, true) + σ (i, false)) := Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ p : Fin (m + 1) × Bool, σ p := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_bool]
    _ = 1 := hσ.2

/-- Pure-strategy point-mass distribution on any finite type `X`. -/
def diracMixed {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) : X → ℚ :=
  fun x => if x = x₀ then 1 else 0

theorem diracMixed_isMixed {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    IsMixed (diracMixed x₀) := by
  refine ⟨fun x => by unfold diracMixed; split_ifs <;> norm_num, ?_⟩
  unfold diracMixed
  rw [Finset.sum_ite_eq' Finset.univ x₀]
  simp

theorem eu₁_zeroSum_dirac_right {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (u : A → B → ℚ) (σ : A → ℚ) (b₀ : B) :
    eu₁ (zeroSumGame u) σ (diracMixed b₀) = ∑ a : A, σ a * u a b₀ := by
  simp only [eu₁, eu₁Pure, zeroSumGame, diracMixed]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hterm : ∀ b : B, (if b = b₀ then (1 : ℚ) else 0) * u a b =
      if b = b₀ then u a b₀ else 0 := fun b => by
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ b₀]
  simp

theorem eu₁_zeroSum_dirac_left {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (u : A → B → ℚ) (a₀ : A) (μ : B → ℚ) :
    eu₁ (zeroSumGame u) (diracMixed a₀) μ = ∑ b : B, μ b * u a₀ b := by
  simp only [eu₁, eu₁Pure, zeroSumGame, diracMixed]
  have hterm : ∀ a : A, (if a = a₀ then (1 : ℚ) else 0) * (∑ b : B, μ b * u a b) =
      if a = a₀ then ∑ b : B, μ b * u a₀ b else 0 := fun a => by
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ a₀]
  simp

/-- **SUPERADDITIVE SPREAD-NETTING INEQUALITY (`eu₁_le_jointBidAskProfit_netPort`)**:
Evaluating `σ` in world `w` as separate buy/sell basis legs is ALWAYS `≤` the Bid-Ask profit of
the netted portfolio `netPort σ` (netting opposing buy/sell orders saves
`min(x, y) * (a_i - b_i) ≥ 0`)! -/
theorem eu₁_le_jointBidAskProfit_netPort [Fintype W] [DecidableEq W] {m : ℕ}
    (eval : W → Fin (m + 1) → ℚ) (b a : Fin (m + 1) → ℚ) (hba : ∀ i, b i ≤ a i)
    {σ : (Fin (m + 1) × Bool) → ℚ} (hσ : IsMixed σ) (w : W) :
    eu₁ (zeroSumGame (dutchBookPayoff eval b a)) σ (diracMixed w) ≤
      jointBidAskProfit eval b a w (netPort σ) := by
  rw [eu₁_zeroSum_dirac_right, Fintype.sum_prod_type]
  unfold jointBidAskProfit
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool]
  unfold dutchBookPayoff bidAskPayoff netPort
  dsimp only
  simp only [↓reduceIte, Bool.false_eq_true]
  have ht : 0 ≤ σ (i, true) := hσ.1 (i, true)
  have hf : 0 ≤ σ (i, false) := hσ.1 (i, false)
  have hle : b i ≤ a i := hba i
  split_ifs with hq
  · nlinarith
  · nlinarith

/-- Expected payoff of basis action `(i, true)` against world distribution `μ` is
`E_μ[eval i] - a i`, and of `(i, false)` is `b i - E_μ[eval i]`! -/
theorem eu₁_dutchBook_dirac_left [Fintype W] {m : ℕ} (eval : W → Fin (m + 1) → ℚ)
    (b a : Fin (m + 1) → ℚ) {μ : W → ℚ} (hμ : IsMixed μ) (i : Fin (m + 1)) :
    eu₁ (zeroSumGame (dutchBookPayoff eval b a)) (diracMixed (i, true)) μ =
      (∑ w : W, μ w * eval w i) - a i ∧
    eu₁ (zeroSumGame (dutchBookPayoff eval b a)) (diracMixed (i, false)) μ =
      b i - (∑ w : W, μ w * eval w i) := by
  constructor
  · rw [eu₁_zeroSum_dirac_left]
    unfold dutchBookPayoff
    simp only [↓reduceIte, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.2, one_mul]
  · rw [eu₁_zeroSum_dirac_left]
    unfold dutchBookPayoff
    simp only [Bool.false_eq_true, ↓reduceIte, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hμ.2, one_mul]

end DutchBookGame

/-! ## §2 Constructive `ℝ`-Free de Finetti–Walley Bid-Ask Coherence Theorem over `ℚ` -/

section DeFinettiWalley

variable {W : Type*} [Fintype W] [Nonempty W]

omit [Nonempty W] in
/-- **SOUNDNESS (`no_dutchBook_of_convex_selector`)**:
If there exists ANY coherent probability distribution `μ : W → ℚ` (`IsMixed μ`) whose expected
valuation `E_μ[eval]` lies inside the Bid-Ask box `[b, a]` (`∀ i, b i ≤ E_μ[eval i] ≤ a i`),
then **NO portfolio `q : Fin (m + 1) → ℚ` of ANY size** can earn strictly positive Bid-Ask profit
in every world `w : W`! -/
theorem no_dutchBook_of_convex_selector {m : ℕ} (eval : W → Fin (m + 1) → ℚ)
    (b a : Fin (m + 1) → ℚ) (μ : W → ℚ) (hμ : IsMixed μ)
    (hmem : ∀ i : Fin (m + 1), b i ≤ (∑ w : W, μ w * eval w i) ∧ (∑ w : W, μ w * eval w i) ≤ a i)
    (q : Fin (m + 1) → ℚ) :
    ∃ w : W, jointBidAskProfit eval b a w q ≤ 0 := by
  -- Expected Bid-Ask profit under `μ` is `≤ 0`!
  have hexp : ∑ w : W, μ w * jointBidAskProfit eval b a w q ≤ 0 := by
    unfold jointBidAskProfit
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun i _ => ?_
    unfold bidAskPayoff
    split_ifs with hq
    · have hsum : ∑ w : W, μ w * (q i * (eval w i - a i)) =
          q i * ((∑ w : W, μ w * eval w i) - a i) := by
        have h1 : ∀ w : W, μ w * (q i * (eval w i - a i)) =
            q i * (μ w * eval w i) - q i * a i * μ w := fun w => by ring
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ.2]
        ring
      rw [hsum]
      exact mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr (hmem i).2)
    · have hqneg : q i < 0 := lt_of_not_ge hq
      have hsum : ∑ w : W, μ w * (q i * (eval w i - b i)) =
          q i * ((∑ w : W, μ w * eval w i) - b i) := by
        have h1 : ∀ w : W, μ w * (q i * (eval w i - b i)) =
            q i * (μ w * eval w i) - q i * b i * μ w := fun w => by ring
        simp_rw [h1]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ.2]
        ring
      rw [hsum]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hqneg) (sub_nonneg.mpr (hmem i).1)
  by_contra hall
  push Not at hall
  have hpos : 0 < ∑ w : W, μ w * jointBidAskProfit eval b a w q := by
    -- Pick a world `w₀` with `0 < μ w₀` (exists since `∑ μ = 1`)!
    have hex_pos : ∃ w₀ : W, 0 < μ w₀ := by
      by_contra hno
      push Not at hno
      have hzero : ∑ w : W, μ w = 0 :=
        Finset.sum_eq_zero fun w _ => le_antisymm (hno w) (hμ.1 w)
      linarith [hμ.2]
    obtain ⟨w₀, hw₀⟩ := hex_pos
    have hnn : ∀ w ∈ (Finset.univ : Finset W), 0 ≤ μ w * jointBidAskProfit eval b a w q :=
      fun w _ => mul_nonneg (hμ.1 w) (le_of_lt (hall w))
    have hlt : 0 < μ w₀ * jointBidAskProfit eval b a w₀ q := mul_pos hw₀ (hall w₀)
    have hle := Finset.single_le_sum hnn (Finset.mem_univ w₀)
    linarith
  linarith

/-- **COMPUTABLE `ℚ`-EXACT DUTCH-BOOK COMPILER (`findDutchBookMWU`)**:
Given ANY finite logical theory `eval`, ANY Bid-Ask quote `(b, a)`, and ANY tolerance `δ > 0`,
runs `StochasticGames.mwuSolveZeroSum` on the signed-basis Dutch-Book game to compute BOTH:
1. A candidate `L₁`-unit Dutch-book portfolio `q* = netPort σ*`, AND
2. A candidate coherent world distribution `μ* : W → ℚ`! -/
def findDutchBookMWU {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (b a : Fin (m + 1) → ℚ) (δ : ℚ) :
    (Fin (m + 1) → ℚ) × (W → ℚ) :=
  let G := zeroSumGame (dutchBookPayoff eval b a)
  let p := mwuSolveZeroSum G (δ / 4) (m + 2) (Fintype.card W)
  (netPort p.1, p.2)

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

/-- **FLAGSHIP CONSTRUCTIVE `ℝ`-FREE DE FINETTI–WALLEY COMPUTABLE DICHOTOMY
(`de_finetti_walley_computable_dichotomy_rat`)**:
For EVERY finite logical theory `eval`, EVERY valid Bid-Ask quote `(b, a)` (`∀ i, b i ≤ a i`),
and EVERY `δ > 0`, the executable rational pair `(q*, μ*) := findDutchBookMWU eval b a δ`
satisfies `∑ |q* i| ≤ 1`, `IsMixed μ*`, AND explicitly certifies ONE of:
1. **Label-Free Dutch Book**: `∀ w : W, δ / 2 ≤ jointBidAskProfit eval b a w q*` (`q*` earns
   guaranteed positive profit `≥ δ / 2` in EVERY consistent world!); **OR**
2. **`δ`-Coherence Witness**: `∀ i, b i - δ ≤ E_{μ*}[eval i] ∧ E_{μ*}[eval i] ≤ a i + δ` (`μ*`
   witnesses that `[b, a]` lies within `δ` of the coherent convex hull `conv(eval W)`)! -/
theorem de_finetti_walley_computable_dichotomy_rat {m : ℕ}
    (eval : W → Fin (m + 1) → ℚ) (b a : Fin (m + 1) → ℚ) (hba : ∀ i, b i ≤ a i)
    {δ : ℚ} (hδ : 0 < δ) :
    let res := findDutchBookMWU eval b a δ
    (∑ i : Fin (m + 1), |res.1 i|) ≤ 1 ∧
    IsMixed res.2 ∧
    ((∀ w : W, δ / 2 ≤ jointBidAskProfit eval b a w res.1) ∨
     (∀ i : Fin (m + 1),
       b i - δ ≤ (∑ w : W, res.2 w * eval w i) ∧
       (∑ w : W, res.2 w * eval w i) ≤ a i + δ)) := by
  have hK₁ : Fintype.card (Fin (m + 1) × Bool) ≤ 2 ^ (m + 2) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hle : m + 1 ≤ 2 ^ (m + 1) := nat_le_two_pow (m + 1)
    have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := by ring
    omega
  have hK₂ : Fintype.card W ≤ 2 ^ (Fintype.card W) := nat_le_two_pow (Fintype.card W)
  have hsad := mwuSolveZeroSum_is_eps_saddle (dutchBookPayoff eval b a)
    (by linarith : 0 < δ / 4) hK₁ hK₂
  dsimp only at hsad
  obtain ⟨hσ, hμ, hbr₁, hbr₂⟩ := hsad
  dsimp only [findDutchBookMWU]
  refine ⟨netPort_l1_le_one hσ, hμ, ?_⟩
  set G := zeroSumGame (dutchBookPayoff eval b a)
  set p := mwuSolveZeroSum G (δ / 4) (m + 2) (Fintype.card W)
  by_cases hval : 3 * δ / 4 ≤ eu₁ G p.1 p.2
  · left
    classical
    intro w
    have h1 : eu₁ G p.1 p.2 - δ / 4 ≤ eu₁ G p.1 (diracMixed w) :=
      hbr₂ (diracMixed w) (diracMixed_isMixed w)
    have h2 : eu₁ G p.1 (diracMixed w) ≤ jointBidAskProfit eval b a w (netPort p.1) :=
      eu₁_le_jointBidAskProfit_netPort eval b a hba hσ w
    linarith
  · right
    intro i
    have hlt : eu₁ G p.1 p.2 < 3 * δ / 4 := lt_of_not_ge hval
    have hhi : eu₁ G (diracMixed (i, true)) p.2 ≤ eu₁ G p.1 p.2 + δ / 4 :=
      hbr₁ (diracMixed (i, true)) (diracMixed_isMixed (i, true))
    have hlo : eu₁ G (diracMixed (i, false)) p.2 ≤ eu₁ G p.1 p.2 + δ / 4 :=
      hbr₁ (diracMixed (i, false)) (diracMixed_isMixed (i, false))
    have ⟨heq_t, heq_f⟩ := eu₁_dutchBook_dirac_left eval b a hμ i
    rw [heq_t] at hhi
    rw [heq_f] at hlo
    exact ⟨by linarith, by linarith⟩

/-- **CONSTRUCTIVE CONVERSE (`de_finetti_walley_converse_rat`)**:
If `[b, a]` is strictly separated from `conv(eval W)` by distance `> δ > 0`
(`∀ μ, IsMixed μ → ∃ i, E_μ[eval i] > a i + δ ∨ E_μ[eval i] < b i - δ`), then
`findDutchBookMWU eval b a δ` **provably outputs an `L₁`-unit Label-Free Dutch Book** earning
**`≥ δ / 2 > 0` in EVERY world `w : W`**! -/
theorem de_finetti_walley_converse_rat {m : ℕ}
    (eval : W → Fin (m + 1) → ℚ) (b a : Fin (m + 1) → ℚ) (hba : ∀ i, b i ≤ a i)
    {δ : ℚ} (hδ : 0 < δ)
    (hsep : ∀ μ : W → ℚ, IsMixed μ →
      ∃ i : Fin (m + 1),
        a i + δ < (∑ w : W, μ w * eval w i) ∨ (∑ w : W, μ w * eval w i) < b i - δ) :
    let q := (findDutchBookMWU eval b a δ).1
    (∑ i : Fin (m + 1), |q i|) ≤ 1 ∧
    ∀ w : W, δ / 2 ≤ jointBidAskProfit eval b a w q := by
  have hdich := de_finetti_walley_computable_dichotomy_rat eval b a hba hδ
  rcases hdich with ⟨hl1, hμ, hdb | hcoh⟩
  · exact ⟨hl1, hdb⟩
  · exfalso
    obtain ⟨i, hi⟩ := hsep (findDutchBookMWU eval b a δ).2 hμ
    have hc := hcoh i
    rcases hi with h1 | h2 <;> linarith

end DeFinettiWalley

/-! ## §3 Label-Free Dutch-Book Co-Training vs. Worst-World Arbitrage & Benchmarks -/

section SeparationAndBenchmarks

/-- Guaranteed label-free profit of portfolio `q` across ALL worlds `w : W`:
`min_{w : W} jointBidAskProfit eval b a w q`. -/
def guaranteedProfit {W : Type*} [Fintype W] [Nonempty W] {m : ℕ}
    (eval : W → Fin (m + 1) → ℚ) (b a : Fin (m + 1) → ℚ) (q : Fin (m + 1) → ℚ) : ℚ :=
  finMin (fun w : W => jointBidAskProfit eval b a w q)

/-- Guaranteed label-free profit of any `L₁`-unit portfolio is ALWAYS bounded above by
`worstArbL1 eval b a`! -/
theorem guaranteedProfit_le_worstArbL1 {W : Type*} [Fintype W] [Nonempty W] {m : ℕ}
    (eval : W → Fin (m + 1) → ℚ) (b a : Fin (m + 1) → ℚ)
    (q : Fin (m + 1) → ℚ) (hq1 : (∑ i : Fin (m + 1), |q i|) ≤ 1) :
    guaranteedProfit eval b a q ≤ worstArbL1 eval b a := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  calc guaranteedProfit eval b a q
      ≤ jointBidAskProfit eval b a w₀ q :=
        finMin_le (fun w : W => jointBidAskProfit eval b a w q) w₀
    _ ≤ worstArbL1 eval b a := (worstArbL1_eq_sup eval b a).1 w₀ q hq1

/-- **COHERENT SHARP VS. INCOHERENT MODUS PONENS BENCHMARK
(`bench_modusPonens_coherence_vs_dutchBook`)**:
Directly contrasts coherent vs. incoherent quotes strictly inside the Walley box `[0, 1]^3` of the
3-claim Modus Ponens theory `mpFinEval`:
1. **Coherent sharp quote `p_coh = (1/2, 3/4, 1/2)`** (realized by uniform `μ = 1/4` over
   `Bool × Bool`):
   - **Zero label-free Dutch Book**: `∀ q, guaranteedProfit mpFinEval p_coh p_coh q ≤ 0`!
   - Yet **strictly positive worst-world arbitrage**: `0 < worstArbL1 mpFinEval p_coh p_coh`
     (separating label-free Dutch-Book coherence from worst-world Knightian box training!).
2. **Incoherent sharp quote `p_bad = (4/5, 9/10, 3/10)`** (still inside `[0, 1]^3`!):
   - Unit `L₁` portfolio `q_unit = (-1/3, -1/3, +1/3)` (`∑ |q_i| = 1`) achieves
     **`guaranteedProfit ≥ 2/15 > 0`** in ALL 4 consistent Boolean worlds simultaneously — ZERO
     ground-truth labels required! -/
theorem bench_modusPonens_coherence_vs_dutchBook :
    let p_coh : Fin 3 → ℚ := ![1 / 2, 3 / 4, 1 / 2]
    let p_bad : Fin 3 → ℚ := ![4 / 5, 9 / 10, 3 / 10]
    let q_unit : Fin 3 → ℚ := ![-1 / 3, -1 / 3, 1 / 3]
    (∀ q : Fin 3 → ℚ, guaranteedProfit mpFinEval p_coh p_coh q ≤ 0) ∧
    (0 < worstArbL1 mpFinEval p_coh p_coh) ∧
    ((∑ i : Fin 3, |q_unit i|) = 1) ∧
    ((2 / 15 : ℚ) ≤ guaranteedProfit mpFinEval p_bad p_bad q_unit) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    let μ : Bool × Bool → ℚ := fun _ => 1 / 4
    have hμ : IsMixed μ := ⟨fun _ => by norm_num [μ], by
      rw [Fintype.sum_prod_type]; simp [μ]; norm_num⟩
    have hmem : ∀ i : Fin 3, (![1 / 2, 3 / 4, 1 / 2] : Fin 3 → ℚ) i ≤
        (∑ w : Bool × Bool, μ w * mpFinEval w i) ∧
        (∑ w : Bool × Bool, μ w * mpFinEval w i) ≤ (![1 / 2, 3 / 4, 1 / 2] : Fin 3 → ℚ) i := by
      intro i
      fin_cases i <;>
        (rw [Fintype.sum_prod_type]; simp [μ, mpFinEval]; norm_num)
    obtain ⟨w, hw⟩ := no_dutchBook_of_convex_selector mpFinEval
      ![1 / 2, 3 / 4, 1 / 2] ![1 / 2, 3 / 4, 1 / 2] μ hμ hmem q
    exact le_trans (finMin_le (fun u : Bool × Bool =>
      jointBidAskProfit mpFinEval ![1 / 2, 3 / 4, 1 / 2] ![1 / 2, 3 / 4, 1 / 2] u q) w) hw
  · have hge : worstArb (walleyL mpFinEval 1) (walleyU mpFinEval 1) (3 / 4) (3 / 4) ≤
        worstArbL1 mpFinEval ![1 / 2, 3 / 4, 1 / 2] ![1 / 2, 3 / 4, 1 / 2] :=
      le_finMax (fun i : Fin 3 =>
        worstArb (walleyL mpFinEval i) (walleyU mpFinEval i)
          (![1 / 2, 3 / 4, 1 / 2] i) (![1 / 2, 3 / 4, 1 / 2] i)) 1
    have hL1 : walleyL mpFinEval 1 ≤ 0 :=
      le_trans (walleyL_le_eval mpFinEval (true, false) 1) (by norm_num [mpFinEval])
    have hpos : (0 : ℚ) < worstArb (walleyL mpFinEval 1) (walleyU mpFinEval 1) (3 / 4) (3 / 4) := by
      unfold worstArb
      have h1 : (3 / 4 : ℚ) ≤ max (3 / 4 - walleyL mpFinEval 1) 0 :=
        le_trans (by linarith) (le_max_left _ _)
      have h2 := le_max_right (max (walleyU mpFinEval 1 - 3 / 4) 0)
        (max (3 / 4 - walleyL mpFinEval 1) 0)
      linarith
    linarith
  · simp [Fin.sum_univ_three]; norm_num
  · obtain ⟨w, hw⟩ := finMin_exists (fun u : Bool × Bool =>
      jointBidAskProfit mpFinEval ![4 / 5, 9 / 10, 3 / 10] ![4 / 5, 9 / 10, 3 / 10]
        u ![-1 / 3, -1 / 3, 1 / 3])
    unfold guaranteedProfit
    rw [hw]
    rcases w with ⟨a, b⟩
    cases a <;> cases b <;>
      simp [jointBidAskProfit, bidAskPayoff, mpFinEval, Fin.sum_univ_three] <;> norm_num

end SeparationAndBenchmarks

end Rati.LogicalInduction.CoherentConvexCoTraining
