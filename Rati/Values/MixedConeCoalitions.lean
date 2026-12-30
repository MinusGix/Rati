/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.NConeROSE
import Rati.Bargaining.Timing3
import Rati.Bargaining.MixedROSE

/-!
# Mixed-Strategy Incomplete-Cone ROSE, Coalitional `α`-Cores, & `n ≥ 3` Endogenous Timing

Extends `Rati.Values.NConeROSE` along two major axes:

* **Sections §1–§3 (`ℝ`-free over arbitrary `[Field R] [LinearOrder R] [IsStrictOrderedRing R]`):**
  incomplete-cone coalitional `α`-maximin & `α`-cores (including the sharp `n = 2` vs. `n = 3`
  constant-surplus universal `α`-core dichotomy), prefix- vs. suffix-protected `N`-player
  incomplete-cone ROSE (`SuffixROSE` + `block2Val`), Kingmaker & foreign-coalition side-trade
  obstructions, and endogenous timing under incomplete cones (`n = 2` reflective fixed point vs.
  value-uncertainty timing flip vs. `n = 3` universal breakdown and TU timing collusion).
* **Section §4 (over `ℝ` via `CompactGame` / `MixedROSE`):**
  mixed-strategy `N`-player incomplete-cone ROSE (`mixedCautiousGame`, `mixedCautiousRoseVal`,
  `mixedConeRoseLower`/`Upper`), proving completion-specific threat-resistance & parallel-game
  Walley super/subadditivity even with correlated mixtures, the **three-way strict hedging-tax
  hierarchy (`0 = pure cautious < 5 = mixed cautious < 10 = ex-post mixed`)**, and persistent
  two-way incomparability between ex-ante mixed cautious ROSE and ex-post mixed completionwise ROSE.

## Core Results

1. **Incomplete-Cone `α`-Maximin & the `n = 2` vs. `n = 3` Universal `α`-Core Dichotomy (§1):**
   * `cautiousAlphaMaximin`, `coneAlphaMaximinLower`, `coneAlphaMaximinUpper`,
     `InCautiousAlphaCore`, `InUniversalAlphaCore`.
   * `cautiousAlphaMaximin_le_coneAlphaMaximinLower`: **universal inequality**
     `cautiousAlphaMaximin G S ≤ coneAlphaMaximinLower G S` for every `NPlayerConeGame n R` and
     every coalition `S ⊆ Fin n` (contrasting with ROSE values, which are two-way incomparable!).
   * `coneAlphaMaximin_completion_clone_inv` & `coneAlphaMaximin_narrow_cone`: completion-cloning
     invariance and monotone tightening under cone narrowing.
   * `cautiousAlphaCore_blocked_in_every_completion`: strict gap (`0 < 10`) where an allocation
     inside `InCautiousAlphaCore` is blocked by coalition `{1}` in **every** completion `κ`.
   * **`universalAlphaCore_nonempty_of_two_constant_surplus`** (`n = 2` positive theorem):
     for EVERY 2-player `NPlayerConeGame 2 R` with constant grand-coalition surplus `M` across
     completions, `InUniversalAlphaCore G` is ALWAYS nonempty!
   * **`universalAlphaCore_empty_three_constant_surplus`** (`n = 3` sharp collapse):
     even with constant grand-coalition surplus `10` AND **only one incomplete player** (`Fin 2`,
     while players `0` and `1` are sharp!), completion `0` has unique `α`-core `![0, 10, 0]`
     (player `1` is Kingmaker) while completion `1` has unique `α`-core `![10, 0, 0]` (player `0`
     is Kingmaker) — shattering `InUniversalAlphaCore G` into the empty set!

2. **Prefix- vs. Suffix-Protected Incomplete-Cone ROSE & Coalition Obstructions (§2, `ℝ`-free):**
   * `cautiousInitVal_prefix_ge_alphaMaximin` & `cautiousSuffixInitVal_suffix_ge_alphaMaximin`:
     universal all-prefix (Chain-ROSE) and all-suffix (Suffix-ROSE) coalitional `α`-maximin
     guarantees for arbitrary `n`-player incomplete-cone games.
   * `coneSuffixRose_cone_threat_resistant`, `coneSuffixRose_completion_clone_inv`, &
     `coneSuffixRose_pareto_sandwich`: completion-specific threat-resistance, clone invariance,
     and exact Pareto sum sandwiching for ex-post Suffix-Protected Cone-ROSE.
   * `cautiousBlock2Val_both_blocks_ge_alphaMaximin` &
     `coneBlock2_both_blocks_ge_completion_alphaMaximin`: for every 3-player cone game and every
     proper 2-block partition `(E, univ \ E)`, both blocks clear their `α`-maximin (both ex-ante
     cautious and completionwise ex-post).
   * `cone_kingmaker_no_alphaCore_with_subMax`: incomplete-cone Kingmaker obstruction (no rule
     satisfying Sub-Max can always select from `InCautiousAlphaCore` / `InUniversalAlphaCore`).
   * `foreign_coalition_blocks_cautious_rose_and_separates_suffix`: lifting `chainFrictionGame`
     with a genuinely incomplete passive human cone, foreign coalition `{1, 2}` has a profitable
     side-trade (`10 > 28/3`) blocking `cautiousRoseVal` even though `![0, 5, 5]` lies in
     `InCautiousAlphaCore`, and `cautiousSuffixRoseVal` strictly separates from `cautiousRoseVal`
     (`4/3 < 8/3`).

3. **Endogenous Timing Under Incomplete Cones: `n = 2` vs. `n = 3` (§3, `ℝ`-free):**
   * `twoPlayer_timingMetaGameN_fixedPoint`: for EVERY `G : NPlayerGame 2 R`,
     `roseVal (timingMetaGameN G) i = roseVal G i`.
   * `twoPlayer_cone_timing_fixedPoint`: for EVERY 2-player `NPlayerConeGame 2 R`, BOTH ex-ante
     `cautiousRoseVal` AND ex-post `[coneRoseLower, coneRoseUpper]` satisfy exact reflective
     timing stability!
   * `cone_timing_preference_flip`: even at `n = 2`, uncertainty between a Battle-of-the-Sexes
     completion (`Λ = +10 > 0`) and a Matching-Pennies completion (`Λ = -2 < 0`) flips the
     strictly dominant endogenous timing choice across a single player's unresolved cone!
   * `threePlayer_cone_timing_universal_breakdown`: on a genuinely incomplete 3-player cone lift
     of `bosMpGame`, BOTH ex-ante `cautiousRoseVal` AND ex-post `[coneRoseLower, coneRoseUpper]`
     break reflective timing stability under BOTH Chain-ROSE (`timingMetaGameN`) and Suffix-ROSE
     (`blockTimingMetaGame3`), while exhibiting TU Timing Collusion (`11 > 10`).

4. **Mixed-Strategy `NPlayerConeGame` & Three-Way Hedging-Tax Hierarchy (§4, over `ℝ`):**
   * `NPlayerConeGame.mixedCautiousGame : CompactGame n`, `mixedCautiousRoseVal`,
     `mixedConeRoseLower`, `mixedConeRoseUpper`.
   * `mixedCautiousRoseVal_core_axioms`: Pareto efficiency over mixed cautious payoffs, Mixed
     Cautious Maximin Dominance, and Sub-Max.
   * `mixedCautiousRoseVal_threat_resistant`: uniform destructive-button threat-resistance even
     with correlated mixtures over product action sets.
   * `mixedConeRose_cone_threat_resistant`, `mixedConeRose_money_redundant`,
     `mixedConeRose_parallelAdd`, `mixedConeRose_pareto_sandwich`, `mixedConeRose_narrow_cone`,
     `mixedConeRoseLower_ge_min_mixedMaximin`.
   * `mixed_cautious_three_way_hedging_hierarchy`: strict three-way hierarchy
     `0 = pure cautiousRoseVal < 5 = mixedCautiousRoseVal < 10 = mixedConeRoseLower` — mixing
     halves the pure-action hedging tax (`0 → 5`) without eliminating the irreducible ex-ante vs.
     ex-post gap (`5 < 10`) under incompatible completions.
   * `mixedConeRoseLower_lt_mixedCautiousRose`: reverse strict separation (`0 < 10`), proving
     ex-ante mixed cautious ROSE and ex-post mixed completionwise ROSE remain two-way incomparable
     even with full randomization.
-/

namespace Rati.Values

open BigOperators Rati.Math Rati.Bargaining

/-! ### §1. Incomplete-Cone `α`-Maximin & the `n = 2` vs. `n = 3` Universal `α`-Core Dichotomy -/

section IncompleteConeAlphaCore

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Ex-Ante Cautious Coalitional `α`-Maximin (`cautiousAlphaMaximin`):**
coalition `S`'s `α`-maximin value in the cautious game `G.cautiousGame`. -/
def cautiousAlphaMaximin (G : NPlayerConeGame n R) (S : Finset (Fin n)) : R :=
  alphaMaximin G.cautiousGame S

/-- **Ex-Post Guaranteed (Lower) Coalitional `α`-Maximin (`coneAlphaMaximinLower`):**
worst-case `alphaMaximin (G.atCompletion κ) S` across all completion profiles `κ`. -/
def coneAlphaMaximinLower (G : NPlayerConeGame n R) (S : Finset (Fin n)) : R :=
  finMin (fun κ : ∀ j : Fin n, G.ι j => alphaMaximin (G.atCompletion κ) S)

/-- **Ex-Post Ceiling (Upper) Coalitional `α`-Maximin (`coneAlphaMaximinUpper`):**
strongest coalitional objection `alphaMaximin (G.atCompletion κ) S` across all profiles `κ`. -/
def coneAlphaMaximinUpper (G : NPlayerConeGame n R) (S : Finset (Fin n)) : R :=
  finMax (fun κ : ∀ j : Fin n, G.ι j => alphaMaximin (G.atCompletion κ) S)

/-- **Ex-Ante Cautious `α`-Core:** allocations lying in `InAlphaCore G.cautiousGame`. -/
def InCautiousAlphaCore (G : NPlayerConeGame n R) (pay : Fin n → R) : Prop :=
  InAlphaCore G.cautiousGame pay

/-- **Universal Ex-Post `α`-Core:** allocations lying simultaneously in `InAlphaCore` of EVERY
completion profile `G.atCompletion κ`. -/
def InUniversalAlphaCore (G : NPlayerConeGame n R) (pay : Fin n → R) : Prop :=
  ∀ κ : ∀ j : Fin n, G.ι j, InAlphaCore (G.atCompletion κ) pay

/-- Helper: pointwise monotonicity of `alphaMaximin` in game payoffs. -/
private lemma alphaMaximin_mono_U {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → R) (hle : ∀ x i, U₁ x i ≤ U₂ x i) (S : Finset (Fin n)) :
    alphaMaximin ⟨A, U₁⟩ S ≤ alphaMaximin ⟨A, U₂⟩ S := by
  unfold alphaMaximin
  rw [finMax_le_iff]
  intro xS
  refine le_trans ?_ (le_finMax _ xS)
  rw [le_finMin_iff]
  intro xC
  refine le_trans (finMin_le _ xC) ?_
  exact Finset.sum_le_sum fun i _ => hle _ i

/-- **Universal Inequality (`cautiousAlphaMaximin ≤ coneAlphaMaximinLower`):**
For EVERY `NPlayerConeGame n R` and EVERY coalition `S ⊆ Fin n`, ex-ante cautious coalitional
security is ALWAYS at most ex-post guaranteed completionwise coalitional security!
(Contrasts sharply with ROSE values in `NConeROSE`, which are two-way incomparable.) -/
theorem cautiousAlphaMaximin_le_coneAlphaMaximinLower (G : NPlayerConeGame n R)
    (S : Finset (Fin n)) :
    cautiousAlphaMaximin G S ≤ coneAlphaMaximinLower G S := by
  unfold cautiousAlphaMaximin coneAlphaMaximinLower
  rw [le_finMin_iff]
  intro κ
  exact alphaMaximin_mono_U G.cautiousGame.U (G.atCompletion κ).U
    (fun x i => finMin_le (fun k => G.U i k x) (κ i)) S

omit [IsStrictOrderedRing R] in
/-- **Completion-Cloning Invariance of Both Ex-Ante & Ex-Post Coalitional `α`-Maximin:** -/
theorem coneAlphaMaximin_completion_clone_inv (G : NPlayerConeGame n R)
    (ι' : Fin n → Type*) [∀ i, Fintype (ι' i)] [∀ i, Nonempty (ι' i)]
    (f : ∀ i : Fin n, ι' i → G.ι i) (hf : ∀ i, Function.Surjective (f i))
    (S : Finset (Fin n)) :
    cautiousAlphaMaximin (G.reindexCones ι' f) S = cautiousAlphaMaximin G S ∧
    coneAlphaMaximinLower (G.reindexCones ι' f) S = coneAlphaMaximinLower G S ∧
    coneAlphaMaximinUpper (G.reindexCones ι' f) S = coneAlphaMaximinUpper G S := by
  have hcaut : (G.reindexCones ι' f).cautiousGame = G.cautiousGame := by
    cases G with
    | mk A ι U =>
      simp only [NPlayerConeGame.reindexCones, NPlayerConeGame.cautiousGame]
      congr 1; funext x j
      exact finMin_comp_surj (fun k => U j k x) (hf j)
  let Fκ : (∀ j : Fin n, ι' j) → (∀ j : Fin n, G.ι j) := fun κ' j => f j (κ' j)
  have hFκ_surj : Function.Surjective Fκ := fun κ => by
    choose g hg using fun j => hf j (κ j)
    exact ⟨g, funext hg⟩
  refine ⟨by rw [cautiousAlphaMaximin, cautiousAlphaMaximin, hcaut], ?_, ?_⟩
  · unfold coneAlphaMaximinLower
    exact finMin_comp_surj (fun κ => alphaMaximin (G.atCompletion κ) S) hFκ_surj
  · unfold coneAlphaMaximinUpper
    exact finMax_comp_surj (fun κ => alphaMaximin (G.atCompletion κ) S) hFκ_surj

/-- **Cone-Narrowing Monotonicity of Coalitional `α`-Maximin:**
clarifying/narrowing players' cones (`ι' j → G.ι j`) monotonically raises ex-ante
`cautiousAlphaMaximin` AND tightens the ex-post interval
`[coneAlphaMaximinLower, coneAlphaMaximinUpper]` for every coalition `S ⊆ Fin n`! -/
theorem coneAlphaMaximin_narrow_cone (G : NPlayerConeGame n R)
    (ι' : Fin n → Type*) [∀ i, Fintype (ι' i)] [∀ i, Nonempty (ι' i)]
    (f : ∀ i : Fin n, ι' i → G.ι i) (S : Finset (Fin n)) :
    cautiousAlphaMaximin G S ≤ cautiousAlphaMaximin (G.reindexCones ι' f) S ∧
    coneAlphaMaximinLower G S ≤ coneAlphaMaximinLower (G.reindexCones ι' f) S ∧
    coneAlphaMaximinUpper (G.reindexCones ι' f) S ≤ coneAlphaMaximinUpper G S := by
  refine ⟨?_, ?_, ?_⟩
  · exact alphaMaximin_mono_U G.cautiousGame.U (G.reindexCones ι' f).cautiousGame.U
      (fun x i => le_finMin_iff.mpr fun k' => finMin_le (fun k => G.U i k x) (f i k')) S
  · unfold coneAlphaMaximinLower
    rw [le_finMin_iff]; intro κ'
    exact finMin_le (fun κ => alphaMaximin (G.atCompletion κ) S) (fun j => f j (κ' j))
  · unfold coneAlphaMaximinUpper
    rw [finMax_le_iff]; intro κ'
    exact le_finMax (fun κ => alphaMaximin (G.atCompletion κ) S) (fun j => f j (κ' j))

/-- **Strict Gap (`cautiousAlphaMaximin < coneAlphaMaximinLower`) & Every-Completion Blocking
of `InCautiousAlphaCore`:**
On the 2-player incompatible-completions game (`U_A = 0`, `U_B 0 = (10, 0)`, `U_B 1 = (0, 10)`):
1. `cautiousAlphaMaximin G {1} = 0 < 10 = coneAlphaMaximinLower G {1}`.
2. `![0, 0]` lies in `InCautiousAlphaCore G`, yet coalition `{1}` strictly blocks `![0, 0]` in
   **every single completion profile `κ`** (`alphaMaximin (G.atCompletion κ) {1} = 10 > 0`)! -/
theorem cautiousAlphaCore_blocked_in_every_completion :
    ∃ G : NPlayerConeGame.{_, 0, 0} 2 R,
      cautiousAlphaMaximin G {1} = 0 ∧
      coneAlphaMaximinLower G {1} = 10 ∧
      cautiousAlphaMaximin G {1} < coneAlphaMaximinLower G {1} ∧
      InCautiousAlphaCore G ![0, 0] ∧
      ∀ κ : ∀ j : Fin 2, G.ι j, (0 : R) < alphaMaximin (G.atCompletion κ) {1} := by
  let G : NPlayerConeGame.{_, 0, 0} 2 R :=
    { A := fun _ => Bool
      ι := fun _ => Fin 2
      U := fun i k x =>
        if i = 0 then 0
        else if k = 0 then (if x 1 = true then 10 else 0) else (if x 1 = true then 0 else 10) }
  have hcaut0 : ∀ x i, G.cautiousGame.U x i = 0 := fun x i => by
    fin_cases i
    · dsimp only [NPlayerConeGame.cautiousGame, G]; simp [finMin_const]
    · dsimp only [NPlayerConeGame.cautiousGame, G]
      apply le_antisymm
      · cases hb : (x 1 : Bool)
        · exact (finMin_le _ (0 : Fin 2)).trans (by simp)
        · exact (finMin_le _ (1 : Fin 2)).trans (by simp)
      · rw [le_finMin_iff]; intro k; fin_cases k <;> cases (x 1 : Bool) <;> norm_num
  have hcm0 : cautiousAlphaMaximin G {1} = 0 := by
    unfold cautiousAlphaMaximin
    rw [alphaMaximin_singleton]
    unfold maximinVal
    simp only [hcaut0, finMin_const, finMax_const]
  have hcomp10 : ∀ κ : ∀ j : Fin 2, G.ι j, alphaMaximin (G.atCompletion κ) {1} = 10 := fun κ => by
    rw [alphaMaximin_singleton]
    unfold maximinVal
    apply le_antisymm
    · rw [finMax_le_iff]; intro a
      refine le_trans (finMin_le _ (fun _ => a)) ?_
      dsimp only [NPlayerConeGame.atCompletion, G]
      generalize (κ 1 : Fin 2) = k1
      fin_cases k1 <;> split_ifs <;> norm_num
    · let a₀ : (G.atCompletion κ).A 1 := decide ((κ 1 : Fin 2) = 0)
      refine le_trans ?_ (le_finMax _ a₀)
      rw [le_finMin_iff]; intro x
      dsimp only [NPlayerConeGame.atCompletion, G, a₀]
      simp only [Function.update]
      generalize (κ 1 : Fin 2) = k1
      fin_cases k1 <;> simp
  have hlo10 : coneAlphaMaximinLower G {1} = 10 := by
    unfold coneAlphaMaximinLower; simp_rw [hcomp10]; exact finMin_const 10
  have hcore : InCautiousAlphaCore G ![0, 0] := by
    constructor
    · simp only [Fin.sum_univ_two, hcaut0, add_zero, finMax_const, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · intro S
      unfold alphaMaximin
      simp only [hcaut0, Finset.sum_const_zero, finMin_const, finMax_const]
      have h0 : ∑ i ∈ S, (![0, 0] : Fin 2 → R) i = 0 :=
        Finset.sum_eq_zero fun i _ => by fin_cases i <;> rfl
      rw [h0]
  refine ⟨G, hcm0, hlo10, by rw [hcm0, hlo10]; norm_num, hcore, fun κ => by
    rw [hcomp10 κ]; norm_num⟩

/-- **Positive `n = 2` Constant-Surplus Universal `α`-Core Theorem:**
In **EVERY** 2-player `NPlayerConeGame 2 R` whose grand-coalition surplus is constant (`M`)
across all completion profiles `κ`, the universal `α`-core `InUniversalAlphaCore G` is
**ALWAYS NONEMPTY**! (Explicit witness: `![m₀*, M - m₀*]` where `m₀* = max_{k₀} maximin_0(k₀)`.)
Contrasts sharply with `n = 3` (`universalAlphaCore_empty_three_constant_surplus`)! -/
theorem universalAlphaCore_nonempty_of_two_constant_surplus (G : NPlayerConeGame 2 R) (M : R)
    (hM : ∀ κ : ∀ j : Fin 2, G.ι j,
      finMax (fun x : ∀ j, (G.atCompletion κ).A j => ∑ j : Fin 2, (G.atCompletion κ).U x j) = M) :
    ∃ pay : Fin 2 → R, InUniversalAlphaCore G pay := by
  let m0 : G.ι 0 → R := fun k₀ =>
    finMax (fun a : G.A 0 => finMin (fun x : ∀ j, G.A j => G.U 0 k₀ (Function.update x 0 a)))
  let m1 : G.ι 1 → R := fun k₁ =>
    finMax (fun b : G.A 1 => finMin (fun x : ∀ j, G.A j => G.U 1 k₁ (Function.update x 1 b)))
  obtain ⟨k₀, hk₀⟩ := finMax_exists m0
  obtain ⟨k₁, hk₁⟩ := finMax_exists m1
  let κstar : ∀ j : Fin 2, G.ι j := fun j => match j with | ⟨0, _⟩ => k₀ | ⟨1, _⟩ => k₁
  obtain ⟨astar, hastar⟩ :=
    finMax_exists (fun a : G.A 0 => finMin (fun x : ∀ j, G.A j => G.U 0 k₀ (Function.update x 0 a)))
  obtain ⟨bstar, hbstar⟩ :=
    finMax_exists (fun b : G.A 1 => finMin (fun x : ∀ j, G.A j => G.U 1 k₁ (Function.update x 1 b)))
  let xstar : ∀ j : Fin 2, G.A j := fun j => match j with | ⟨0, _⟩ => astar | ⟨1, _⟩ => bstar
  have hx0 : Function.update xstar 0 astar = xstar := by
    funext j; fin_cases j <;> simp [xstar]
  have hx1 : Function.update xstar 1 bstar = xstar := by
    funext j; fin_cases j <;> simp [xstar]
  have hm0_le : finMax m0 ≤ G.U 0 k₀ xstar := by
    rw [hk₀]; dsimp only [m0]; rw [hastar]
    simpa [hx0] using finMin_le (fun x : ∀ j, G.A j => G.U 0 k₀ (Function.update x 0 astar)) xstar
  have hm1_le : finMax m1 ≤ G.U 1 k₁ xstar := by
    rw [hk₁]; dsimp only [m1]; rw [hbstar]
    simpa [hx1] using finMin_le (fun x : ∀ j, G.A j => G.U 1 k₁ (Function.update x 1 bstar)) xstar
  have hsum_le_M : finMax m0 + finMax m1 ≤ M := by
    have hle := le_finMax (fun x : ∀ j, (G.atCompletion κstar).A j =>
      ∑ j : Fin 2, (G.atCompletion κstar).U x j) xstar
    rw [hM κstar, Fin.sum_univ_two] at hle
    change G.U 0 k₀ xstar + G.U 1 k₁ xstar ≤ M at hle
    linarith
  refine ⟨![finMax m0, M - finMax m0], fun κ => ⟨?_, ?_⟩⟩
  · rw [hM κ, Fin.sum_univ_two]; simp
  · intro S
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = Finset.univ := by ext j; fin_cases j <;> simp [h0, h1]
      rw [hS, alphaMaximin_univ, hM κ, Fin.sum_univ_two]; simp
    · have hS : S = {0} := by ext j; fin_cases j <;> simp [h0, h1]
      rw [hS, alphaMaximin_singleton, Finset.sum_singleton]
      exact le_finMax m0 (κ 0)
    · have hS : S = {1} := by ext j; fin_cases j <;> simp [h0, h1]
      rw [hS, alphaMaximin_singleton, Finset.sum_singleton]
      have h1le : m1 (κ 1) ≤ finMax m1 := le_finMax m1 (κ 1)
      change m1 (κ 1) ≤ M - finMax m0
      linarith
    · have hS : S = ∅ := by ext j; fin_cases j <;> simp [h0, h1]
      rw [hS, alphaMaximin_empty, Finset.sum_empty]

/-- Action types for the 3-player **Uncertain-Kingmaker Game**:
Player `0` plays `Bool`, Player `1` plays `Fin 3`, Player `2` is passive (`PUnit`). -/
def unkKingAct : Fin 3 → Type
  | ⟨0, _⟩ => Bool
  | ⟨1, _⟩ => Fin 3
  | ⟨2, _⟩ => PUnit

instance (i : Fin 3) : Fintype (unkKingAct i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype Bool)
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨2, _⟩ => inferInstanceAs (Fintype PUnit)

instance (i : Fin 3) : Nonempty (unkKingAct i) :=
  match i with
  | ⟨0, _⟩ => ⟨true⟩
  | ⟨1, _⟩ => ⟨(0 : Fin 3)⟩
  | ⟨2, _⟩ => ⟨PUnit.unit⟩

/-- Payoff table for the 3-player **Uncertain-Kingmaker Game** (`k₂ : Fin 2` is Player 2's
unresolved completion; Players `0` and `1` are completely sharp!). -/
def unkKingPay {R : Type*} [Field R] (b : Bool) (c : Fin 3) (k₂ : Fin 2) : Fin 3 → R
  | ⟨0, _⟩ => if b = true ∧ c = 0 then 10 else 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ =>
    if k₂ = 0 then (if c = 1 then 10 else 0)
    else (if b = true ∧ c ≠ 0 then 10 else 0)

private lemma unkKingPay_sum_le {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (b : Bool) (c : Fin 3) (k₂ : Fin 2) :
    ∑ j : Fin 3, unkKingPay (R := R) b c k₂ j ≤ 10 := by
  rw [Fin.sum_univ_three]
  cases b <;> fin_cases c <;> fin_cases k₂ <;> norm_num [unkKingPay]

private lemma unkKingPay_nonneg {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (b : Bool) (c : Fin 3) (k₂ : Fin 2) (i : Fin 3) :
    0 ≤ unkKingPay (R := R) b c k₂ i := by
  cases b <;> fin_cases c <;> fin_cases k₂ <;> fin_cases i <;> norm_num [unkKingPay]

/-- **Sharp `n = 3` Constant-Surplus Universal `α`-Core Collapse (Only ONE Incomplete Player!):**
In a 3-player game where Players `0` and `1` are **100% sharp** (`Fin 1`) and **ONLY Player `2`**
has an incomplete cone (`Fin 2`), with grand-coalition surplus **identically `10`** in EVERY
completion:
1. At completion `k = 0`, `![0, 10, 0]` is in `InAlphaCore` (and is forced: Player `1` is
   Kingmaker because `v_α({0, 1}) = 10` and `v_α({1, 2}) = 10`!).
2. At completion `k = 1`, `![10, 0, 0]` is in `InAlphaCore` (and is forced: Player `0` is
   Kingmaker because `v_α({0, 1}) = 10` and `v_α({0, 2}) = 10`!).
3. Consequently EVERY completion has a nonempty `α`-core with constant surplus `10`, yet
   **`InUniversalAlphaCore G` is COMPLETELY EMPTY**! -/
theorem universalAlphaCore_empty_three_constant_surplus :
    ∃ G : NPlayerConeGame.{_, 0, 0} 3 R,
      (∀ κ : ∀ j : Fin 3, G.ι j,
        finMax (fun x : ∀ j, (G.atCompletion κ).A j =>
          ∑ j : Fin 3, (G.atCompletion κ).U x j) = 10) ∧
      (∀ κ : ∀ j : Fin 3, G.ι j, ∃ pay : Fin 3 → R, InAlphaCore (G.atCompletion κ) pay) ∧
      ¬ ∃ pay : Fin 3 → R, InUniversalAlphaCore G pay := by
  let ι : Fin 3 → Type := fun i =>
    match i with | ⟨0, _⟩ => Fin 1 | ⟨1, _⟩ => Fin 1 | ⟨2, _⟩ => Fin 2
  have hFin : ∀ i, Fintype (ι i) := fun i => match i with
    | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 1))
    | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 1))
    | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin 2))
  have hNon : ∀ i, Nonempty (ι i) := fun i => match i with
    | ⟨0, _⟩ => inferInstanceAs (Nonempty (Fin 1))
    | ⟨1, _⟩ => inferInstanceAs (Nonempty (Fin 1))
    | ⟨2, _⟩ => inferInstanceAs (Nonempty (Fin 2))
  let U : ∀ i : Fin 3, ι i → (∀ j, unkKingAct j) → R := fun i k x =>
    match i, k with
    | ⟨0, _⟩, _ => unkKingPay (x 0) (x 1) 0 0
    | ⟨1, _⟩, _ => unkKingPay (x 0) (x 1) 0 1
    | ⟨2, _⟩, k₂ => unkKingPay (x 0) (x 1) k₂ 2
  let G : NPlayerConeGame.{_, 0, 0} 3 R :=
    { A := unkKingAct, ι := ι, instFinI := hFin, instNonI := hNon, U := U }
  let mkP : Bool → Fin 3 → (∀ j, unkKingAct j) := fun b c j =>
    match j with | ⟨0, _⟩ => b | ⟨1, _⟩ => c | ⟨2, _⟩ => PUnit.unit
  have hU_eq : ∀ (κ : ∀ j : Fin 3, G.ι j) (x : ∀ j, unkKingAct j) (j : Fin 3),
      (G.atCompletion κ).U x j = unkKingPay (x 0) (x 1) (κ 2) j := by
    intro κ x j; fin_cases j <;> rfl
  have hsum_le : ∀ (κ : ∀ j : Fin 3, G.ι j) (x : ∀ j, unkKingAct j),
      ∑ j : Fin 3, (G.atCompletion κ).U x j ≤ 10 := fun κ x => by
    have hfun : (fun j : Fin 3 => (G.atCompletion κ).U x j) =
        fun j : Fin 3 => unkKingPay (x 0) (x 1) (κ 2) j := funext (hU_eq κ x)
    rw [hfun]
    exact unkKingPay_sum_le (x 0) (x 1) (κ 2)
  have hM : ∀ κ : ∀ j : Fin 3, G.ι j,
      finMax (fun x : ∀ j, (G.atCompletion κ).A j =>
        ∑ j : Fin 3, (G.atCompletion κ).U x j) = 10 := by
    intro κ
    apply le_antisymm
    · exact finMax_le_iff.mpr (hsum_le κ)
    · have hle := le_finMax (fun x : ∀ j, (G.atCompletion κ).A j =>
        ∑ j : Fin 3, (G.atCompletion κ).U x j) (mkP true 0)
      have hval : ∑ j : Fin 3, (G.atCompletion κ).U (mkP true 0) j = 10 := by
        rw [Fin.sum_univ_three, hU_eq, hU_eq, hU_eq]
        generalize (κ 2 : Fin 2) = k2
        fin_cases k2 <;> simp [unkKingPay, mkP]
      linarith
  have hv01 : ∀ κ : ∀ j : Fin 3, G.ι j,
      (10 : R) ≤ alphaMaximin (G.atCompletion κ) {0, 1} := fun κ => by
    let xS : ∀ j : {l : Fin 3 // l ∈ ({0, 1} : Finset (Fin 3))}, (G.atCompletion κ).A j.1 :=
      fun j => mkP true 0 j.1
    refine le_trans ?_ (le_finMax _ xS)
    rw [le_finMin_iff]; intro xC
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    let p01 := combineProfile (G.atCompletion κ) {0, 1} xS xC
    have h0 : (p01 0 : Bool) = true := by
      unfold p01 combineProfile
      simp only [show (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide, ↓reduceDIte]; rfl
    have h1 : (p01 1 : Fin 3) = (0 : Fin 3) := by
      unfold p01 combineProfile
      simp only [show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide, ↓reduceDIte]; rfl
    change (10 : R) ≤ unkKingPay (R := R) (p01 0) (p01 1) (κ 2) 0 +
      unkKingPay (R := R) (p01 0) (p01 1) (κ 2) 1
    rw [h0, h1]; norm_num [unkKingPay]
  have hnonneg_U : ∀ (κ : ∀ j : Fin 3, G.ι j) (x : ∀ j, unkKingAct j) (i : Fin 3),
      0 ≤ (G.atCompletion κ).U x i := fun κ x i => by
    rw [hU_eq]; exact unkKingPay_nonneg (x 0) (x 1) (κ 2) i
  have hcore_k0 : ∀ κ : ∀ j : Fin 3, G.ι j, (κ 2 : Fin 2) = 0 →
      InAlphaCore (G.atCompletion κ) ![0, 10, 0] := by
    intro κ hk0
    refine ⟨by rw [hM κ, Fin.sum_univ_three]; norm_num, fun S => ?_⟩
    unfold alphaMaximin
    let xC0 : ∀ j : {l : Fin 3 // l ∉ S}, (G.atCompletion κ).A j.1 := fun j => mkP false 2 j.1
    by_cases h1 : (1 : Fin 3) ∈ S
    · rw [finMax_le_iff]; intro xS
      refine le_trans (finMin_le _ xC0) ?_
      have hge10 : (10 : R) ≤ ∑ i ∈ S, (![0, 10, 0] : Fin 3 → R) i := by
        have hsing : (![0, 10, 0] : Fin 3 → R) 1 ≤ ∑ i ∈ S, (![0, 10, 0] : Fin 3 → R) i :=
          Finset.single_le_sum (fun i _ => by fin_cases i <;> norm_num) h1
        simpa using hsing
      have hle10 : ∑ i ∈ S, (G.atCompletion κ).U (combineProfile (G.atCompletion κ) S xS xC0) i ≤
          10 :=
        le_trans (Finset.sum_le_univ_sum_of_nonneg (hnonneg_U κ _)) (hsum_le κ _)
      linarith
    · rw [finMax_le_iff]; intro xS
      refine le_trans (finMin_le _ xC0) ?_
      let p := combineProfile (G.atCompletion κ) S xS xC0
      have hx1 : (p 1 : Fin 3) = (2 : Fin 3) := by
        unfold p combineProfile; simp only [h1, ↓reduceDIte]; rfl
      have h0sum : ∑ i ∈ S, (G.atCompletion κ).U p i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hU_eq κ p i, hx1, hk0]; fin_cases i <;> simp [unkKingPay]
      rw [h0sum]
      exact Finset.sum_nonneg fun i _ => by fin_cases i <;> norm_num
  have hcore_k1 : ∀ κ : ∀ j : Fin 3, G.ι j, (κ 2 : Fin 2) = 1 →
      InAlphaCore (G.atCompletion κ) ![10, 0, 0] := by
    intro κ hk1
    refine ⟨by rw [hM κ, Fin.sum_univ_three]; norm_num, fun S => ?_⟩
    unfold alphaMaximin
    let xC0 : ∀ j : {l : Fin 3 // l ∉ S}, (G.atCompletion κ).A j.1 := fun j => mkP false 2 j.1
    by_cases h0 : (0 : Fin 3) ∈ S
    · rw [finMax_le_iff]; intro xS
      refine le_trans (finMin_le _ xC0) ?_
      have hge10 : (10 : R) ≤ ∑ i ∈ S, (![10, 0, 0] : Fin 3 → R) i := by
        have hsing : (![10, 0, 0] : Fin 3 → R) 0 ≤ ∑ i ∈ S, (![10, 0, 0] : Fin 3 → R) i :=
          Finset.single_le_sum (fun i _ => by fin_cases i <;> norm_num) h0
        simpa using hsing
      have hle10 : ∑ i ∈ S, (G.atCompletion κ).U (combineProfile (G.atCompletion κ) S xS xC0) i ≤
          10 :=
        le_trans (Finset.sum_le_univ_sum_of_nonneg (hnonneg_U κ _)) (hsum_le κ _)
      linarith
    · rw [finMax_le_iff]; intro xS
      refine le_trans (finMin_le _ xC0) ?_
      let p := combineProfile (G.atCompletion κ) S xS xC0
      have hx0 : (p 0 : Bool) = false := by
        unfold p combineProfile; simp only [h0, ↓reduceDIte]; rfl
      have h0sum : ∑ i ∈ S, (G.atCompletion κ).U p i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hU_eq κ p i, hx0, hk1]; fin_cases i <;> simp [unkKingPay]
      rw [h0sum]
      exact Finset.sum_nonneg fun i _ => by fin_cases i <;> norm_num
  refine ⟨G, hM, fun κ => ?_, ?_⟩
  · have h2 : (κ 2 : Fin 2) = 0 ∨ (κ 2 : Fin 2) = 1 := by
      have hall2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
      exact hall2 (κ 2)
    rcases h2 with h | h
    · exact ⟨![0, 10, 0], hcore_k0 κ h⟩
    · exact ⟨![10, 0, 0], hcore_k1 κ h⟩
  · rintro ⟨pay, hall⟩
    let κ0 : ∀ j : Fin 3, G.ι j := fun j =>
      match j with | ⟨0, _⟩ => (0 : Fin 1) | ⟨1, _⟩ => (0 : Fin 1) | ⟨2, _⟩ => (0 : Fin 2)
    let κ1 : ∀ j : Fin 3, G.ι j := fun j =>
      match j with | ⟨0, _⟩ => (0 : Fin 1) | ⟨1, _⟩ => (0 : Fin 1) | ⟨2, _⟩ => (1 : Fin 2)
    have hpar := (hall κ0).1
    rw [hM κ0, Fin.sum_univ_three] at hpar
    have h01 := le_trans (hv01 κ0) ((hall κ0).2 {0, 1})
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at h01
    have h12_ge : (10 : R) ≤ alphaMaximin (G.atCompletion κ0) {1, 2} := by
      let xS : ∀ j : {l : Fin 3 // l ∈ ({1, 2} : Finset (Fin 3))}, (G.atCompletion κ0).A j.1 :=
        fun j => mkP false 1 j.1
      refine le_trans ?_ (le_finMax _ xS)
      rw [le_finMin_iff]; intro xC
      rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      let p12 := combineProfile (G.atCompletion κ0) {1, 2} xS xC
      have h1 : (p12 1 : Fin 3) = (1 : Fin 3) := by
        unfold p12 combineProfile
        simp only [show (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) by decide, ↓reduceDIte]
        rfl
      change (10 : R) ≤ unkKingPay (R := R) (p12 0) (p12 1) (κ0 2) 1 +
        unkKingPay (R := R) (p12 0) (p12 1) (κ0 2) 2
      rw [h1]; norm_num [unkKingPay, κ0]
    have h12 := le_trans h12_ge ((hall κ0).2 {1, 2})
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at h12
    have h02_ge : (10 : R) ≤ alphaMaximin (G.atCompletion κ1) {0, 2} := by
      let xS : ∀ j : {l : Fin 3 // l ∈ ({0, 2} : Finset (Fin 3))}, (G.atCompletion κ1).A j.1 :=
        fun j => mkP true 0 j.1
      refine le_trans ?_ (le_finMax _ xS)
      rw [le_finMin_iff]; intro xC
      rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      let p02 := combineProfile (G.atCompletion κ1) {0, 2} xS xC
      have h0 : (p02 0 : Bool) = true := by
        unfold p02 combineProfile
        simp only [show (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) by decide, ↓reduceDIte]
        rfl
      let c1 : Fin 3 := p02 1
      change (10 : R) ≤ unkKingPay (R := R) (p02 0) c1 (κ1 2) 0 +
        unkKingPay (R := R) (p02 0) c1 (κ1 2) 2
      rw [h0]
      by_cases hc : c1 = 0 <;> simp [unkKingPay, κ1, hc]
    have h02 := le_trans h02_ge ((hall κ1).2 {0, 2})
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] at h02
    linarith

end IncompleteConeAlphaCore

/-! ### §2. Prefix- vs. Suffix-Protected Incomplete-Cone ROSE & Coalition Obstructions (`ℝ`-free) -/

section SuffixConeROSE

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Ex-ante cautious Chain-ROSE initiative value `initVal G.cautiousGame σ b`. -/
def cautiousInitVal (G : NPlayerConeGame n R) (σ : Equiv.Perm (Fin n)) (b : Fin n) : R :=
  initVal G.cautiousGame σ b

/-- Ex-ante cautious Suffix-Protected ROSE initiative value `suffixInitVal G.cautiousGame σ b`. -/
def cautiousSuffixInitVal (G : NPlayerConeGame n R) (σ : Equiv.Perm (Fin n)) (b : Fin n) : R :=
  suffixInitVal G.cautiousGame σ b

/-- Ex-ante cautious Suffix-Protected `N`-player ROSE value `suffixRoseVal G.cautiousGame i`. -/
def cautiousSuffixRoseVal (G : NPlayerConeGame n R) (i : Fin n) : R :=
  suffixRoseVal G.cautiousGame i

/-- Ex-post completionwise Suffix-Protected ROSE lower bound. -/
def coneSuffixRoseLower (G : NPlayerConeGame n R) (i : Fin n) : R :=
  finMin (fun κ : ∀ j : Fin n, G.ι j => suffixRoseVal (G.atCompletion κ) i)

/-- Ex-post completionwise Suffix-Protected ROSE upper bound. -/
def coneSuffixRoseUpper (G : NPlayerConeGame n R) (i : Fin n) : R :=
  finMax (fun κ : ∀ j : Fin n, G.ι j => suffixRoseVal (G.atCompletion κ) i)

/-- Ex-ante cautious 3-player ordered-2-block evaluation `block2Val G.cautiousGame E i`. -/
def cautiousBlock2Val (G : NPlayerConeGame 3 R) (E : Finset (Fin 3)) (i : Fin 3) : R :=
  block2Val G.cautiousGame E i

/-- **All-Prefix Coalitional `α`-Maximin for Ex-Ante Cautious Chain-ROSE:**
for every `NPlayerConeGame n R`, ordering `σ`, and prefix length `k ≤ n`, the prefix coalition
`prefixSet σ k` receives at least `cautiousAlphaMaximin G (prefixSet σ k)`! -/
theorem cautiousInitVal_prefix_ge_alphaMaximin (G : NPlayerConeGame n R) (σ : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k ≤ n) :
    cautiousAlphaMaximin G (prefixSet σ k) ≤
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => b.val < k), cautiousInitVal G σ b :=
  initVal_prefix_ge_alphaMaximin G.cautiousGame σ k hk

/-- **All-Suffix Coalitional `α`-Maximin for Ex-Ante Cautious Suffix-ROSE:**
for every `NPlayerConeGame n R`, ordering `σ`, and suffix start `k ≤ n`, the suffix coalition
`suffixSet σ k` receives at least `cautiousAlphaMaximin G (suffixSet σ k)`! -/
theorem cautiousSuffixInitVal_suffix_ge_alphaMaximin (G : NPlayerConeGame n R)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    cautiousAlphaMaximin G (suffixSet σ k) ≤
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => k ≤ b.val), cautiousSuffixInitVal G σ b :=
  suffixInitVal_suffix_ge_alphaMaximin G.cautiousGame σ k hk

/-- **Completion-Specific Threat-Resistance of Ex-Post Suffix-Protected Cone-ROSE:**
even arbitrary non-uniform completion-specific destructive buttons `δ i d j k ≤ 0` leave BOTH
`coneSuffixRoseLower` AND `coneSuffixRoseUpper` 100% invariant! -/
theorem coneSuffixRose_cone_threat_resistant.{uR, uA, uI}
    {R : Type uR} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : NPlayerConeGame.{uR, uA, uI} n R)
    (D : Fin n → Type uA) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ (i : Fin n), D i → ∀ (j : Fin n), G.ι j → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j k, δ i d₀ j k = 0)
    (hdestr : ∀ i d j k, δ i d j k ≤ 0) (i : Fin n) :
    coneSuffixRoseLower (G.addConePerturb D δ) i = coneSuffixRoseLower G i ∧
    coneSuffixRoseUpper (G.addConePerturb D δ) i = coneSuffixRoseUpper G i := by
  have hpt : ∀ κ : ∀ j : Fin n, G.ι j,
      suffixRoseVal ((G.addConePerturb D δ).atCompletion κ) i =
        suffixRoseVal (G.atCompletion κ) i := fun κ => by
    have hcomp : (G.addConePerturb D δ).atCompletion κ =
        (G.atCompletion κ).addPerturb D (fun k d j => δ k d j (κ j)) := rfl
    rw [hcomp]
    exact suffixRoseVal_threat_resistant (G.atCompletion κ) D (fun k d j => δ k d j (κ j))
      (fun k => let ⟨d₀, hd₀⟩ := hzero k; ⟨d₀, fun j => hd₀ j (κ j)⟩)
      (fun k d j => hdestr k d j (κ j)) i
  constructor
  · unfold coneSuffixRoseLower; congr 1; funext κ; exact hpt κ
  · unfold coneSuffixRoseUpper; congr 1; funext κ; exact hpt κ

omit [IsStrictOrderedRing R] in
/-- **Completion-Cloning Invariance of Ex-Ante & Ex-Post Suffix-Protected Cone-ROSE:** -/
theorem coneSuffixRose_completion_clone_inv (G : NPlayerConeGame n R)
    (ι' : Fin n → Type*) [∀ i, Fintype (ι' i)] [∀ i, Nonempty (ι' i)]
    (f : ∀ i : Fin n, ι' i → G.ι i) (hf : ∀ i, Function.Surjective (f i)) (i : Fin n) :
    cautiousSuffixRoseVal (G.reindexCones ι' f) i = cautiousSuffixRoseVal G i ∧
    coneSuffixRoseLower (G.reindexCones ι' f) i = coneSuffixRoseLower G i ∧
    coneSuffixRoseUpper (G.reindexCones ι' f) i = coneSuffixRoseUpper G i := by
  have hcaut : (G.reindexCones ι' f).cautiousGame = G.cautiousGame := by
    cases G with
    | mk A ι U =>
      simp only [NPlayerConeGame.reindexCones, NPlayerConeGame.cautiousGame]
      congr 1; funext x j
      exact finMin_comp_surj (fun k => U j k x) (hf j)
  let Fκ : (∀ j : Fin n, ι' j) → (∀ j : Fin n, G.ι j) := fun κ' j => f j (κ' j)
  have hFκ_surj : Function.Surjective Fκ := fun κ => by
    choose g hg using fun j => hf j (κ j)
    exact ⟨g, funext hg⟩
  refine ⟨by rw [cautiousSuffixRoseVal, cautiousSuffixRoseVal, hcaut], ?_, ?_⟩
  · unfold coneSuffixRoseLower
    exact finMin_comp_surj (fun κ => suffixRoseVal (G.atCompletion κ) i) hFκ_surj
  · unfold coneSuffixRoseUpper
    exact finMax_comp_surj (fun κ => suffixRoseVal (G.atCompletion κ) i) hFκ_surj

/-- **Exact Pareto Sum Sandwich for Ex-Post Suffix-Protected Cone-ROSE:** -/
theorem coneSuffixRose_pareto_sandwich (G : NPlayerConeGame n R) (hn : 0 < n) :
    ∑ i : Fin n, coneSuffixRoseLower G i ≤
      finMin (fun κ : ∀ j : Fin n, G.ι j =>
        finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, (G.atCompletion κ).U x j)) ∧
    finMax (fun κ : ∀ j : Fin n, G.ι j =>
        finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, (G.atCompletion κ).U x j)) ≤
      ∑ i : Fin n, coneSuffixRoseUpper G i := by
  constructor
  · rw [le_finMin_iff]; intro κ
    calc ∑ i : Fin n, coneSuffixRoseLower G i
        ≤ ∑ i : Fin n, suffixRoseVal (G.atCompletion κ) i :=
          Finset.sum_le_sum fun i _ => finMin_le _ κ
      _ = finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, (G.atCompletion κ).U x j) :=
          suffixRoseVal_pareto (G.atCompletion κ) hn
  · rw [finMax_le_iff]; intro κ
    calc finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, (G.atCompletion κ).U x j)
        = ∑ i : Fin n, suffixRoseVal (G.atCompletion κ) i :=
          (suffixRoseVal_pareto (G.atCompletion κ) hn).symm
      _ ≤ ∑ i : Fin n, coneSuffixRoseUpper G i :=
          Finset.sum_le_sum fun i _ => le_finMax (fun κ' => suffixRoseVal (G.atCompletion κ') i) κ

/-- **Both-Blocks Coalitional `α`-Maximin for 3-Player Incomplete-Cone Games (Ex-Ante & Ex-Post):**
For EVERY 3-player `NPlayerConeGame 3 R` and EVERY proper 2-block partition `(E, univ \ E)`:
1. Under ex-ante `cautiousBlock2Val`, BOTH `E` and `univ \ E` clear `cautiousAlphaMaximin`.
2. At EVERY completion profile `κ`, under `block2Val (G.atCompletion κ) E`, BOTH `E` and `univ \ E`
   clear `alphaMaximin (G.atCompletion κ)`. -/
theorem coneBlock2_both_blocks_ge_alphaMaximin (G : NPlayerConeGame 3 R)
    (E : Finset (Fin 3)) (hproper : E.card = 1 ∨ E.card = 2) :
    (cautiousAlphaMaximin G E ≤ ∑ i ∈ E, cautiousBlock2Val G E i ∧
     cautiousAlphaMaximin G (Finset.univ \ E) ≤
       ∑ i ∈ Finset.univ \ E, cautiousBlock2Val G E i) ∧
    (∀ κ : ∀ j : Fin 3, G.ι j,
      alphaMaximin (G.atCompletion κ) E ≤ ∑ i ∈ E, block2Val (G.atCompletion κ) E i ∧
      alphaMaximin (G.atCompletion κ) (Finset.univ \ E) ≤
        ∑ i ∈ Finset.univ \ E, block2Val (G.atCompletion κ) E i) :=
  ⟨block2Val_both_blocks_ge_alphaMaximin G.cautiousGame E hproper,
   fun κ => block2Val_both_blocks_ge_alphaMaximin (G.atCompletion κ) E hproper⟩

private lemma nplayerGame_ext_U {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    (H : NPlayerGame n R) (U' : (∀ i, H.A i) → Fin n → R)
    (h : ∀ x i, U' x i = H.U x i) :
    ({ A := H.A, U := U' } : NPlayerGame n R) = H := by
  cases H
  congr 1; funext x i; exact h x i

private lemma toConeGame_cautiousGame {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    (H : NPlayerGame n R) : (toConeGame H).cautiousGame = H :=
  nplayerGame_ext_U H _ (fun x i => finMin_const (H.U x i))

private lemma toConeGame_atCompletion {n : ℕ} {R : Type*} [Field R] [LinearOrder R]
    (H : NPlayerGame n R) (κ : ∀ j : Fin n, (toConeGame H).ι j) :
    (toConeGame H).atCompletion κ = H :=
  nplayerGame_ext_U H _ (fun _ _ => rfl)

/-- **Incomplete-Cone Kingmaker Obstruction:**
NO incomplete-cone bargaining rule `Φ` satisfying Sub-Max (`Φ G i ≤ maxPayoff G.cautiousGame i`)
can always select from `InCautiousAlphaCore` (or `InUniversalAlphaCore`) whenever nonempty! -/
theorem cone_kingmaker_no_alphaCore_with_subMax
    (Φ : NPlayerConeGame.{0, 0, 0} 3 ℚ → Fin 3 → ℚ)
    (hSubMax : ∀ (G : NPlayerConeGame.{0, 0, 0} 3 ℚ) (i : Fin 3),
      Φ G i ≤ maxPayoff G.cautiousGame i) :
    ∃ G : NPlayerConeGame.{0, 0, 0} 3 ℚ,
      (∃ pay, InCautiousAlphaCore G pay ∧ InUniversalAlphaCore G pay) ∧
      ¬ InCautiousAlphaCore G (Φ G) ∧ ¬ InUniversalAlphaCore G (Φ G) := by
  let G : NPlayerConeGame.{0, 0, 0} 3 ℚ := toConeGame kingmakerGame
  have hcaut : G.cautiousGame = kingmakerGame := toConeGame_cautiousGame kingmakerGame
  have hat : ∀ κ : ∀ j : Fin 3, G.ι j, G.atCompletion κ = kingmakerGame :=
    toConeGame_atCompletion kingmakerGame
  have hcore_ex : InCautiousAlphaCore G ![0, 10, 0] ∧ InUniversalAlphaCore G ![0, 10, 0] := by
    have hk := kingmakerGame_alphaCore_unique.1
    exact ⟨by unfold InCautiousAlphaCore; rw [hcaut]; exact hk,
           fun κ => by rw [hat κ]; exact hk⟩
  have hnot : ¬ InAlphaCore kingmakerGame (Φ G) := by
    intro hcore
    have hge10 := kingmakerGame_alphaCore_unique.2 (Φ G) hcore
    have h1 := hSubMax G 1
    rw [hcaut, kingmakerGame_maxPayoff1] at h1
    linarith
  refine ⟨G, ⟨![0, 10, 0], hcore_ex⟩, ?_, ?_⟩
  · unfold InCautiousAlphaCore; rw [hcaut]; exact hnot
  · intro hall
    have h0 := hall (fun j => Classical.arbitrary (G.ι j))
    rw [hat] at h0
    exact hnot h0

/-- **Foreign-Coalition Side-Trade Defection & Prefix-vs-Suffix Cone-ROSE Separation:**
Lifting `chainFrictionGame` so that passive human player `0` has a genuinely incomplete cone
(`Fin 2`: completion `0` pays `4` on `false`, completion `1` pays `6` on `false`; foreign
coalition `{1, 2}` plays the friction game):
1. `![0, 5, 5]` lies in `InCautiousAlphaCore G` (coalitionally stable allocation exists!).
2. Yet Chain-ROSE `cautiousRoseVal` gives foreign coalition `{1, 2}` strictly less than its
   `cautiousAlphaMaximin` (`≤ 28/3 < 10`), creating a profitable foreign-coalition side-trade!
3. Meanwhile `cautiousSuffixRoseVal G 0 < cautiousRoseVal G 0` (`4/3 < 8/3`), proving Chain-ROSE
   and Suffix-ROSE remain distinct canonical `N`-player incomplete-cone rules! -/
theorem foreign_coalition_blocks_cautious_rose_and_separates_suffix :
    ∃ G : NPlayerConeGame.{0, 0, 0} 3 ℚ,
      InCautiousAlphaCore G ![0, 5, 5] ∧
      cautiousRoseVal G 1 + cautiousRoseVal G 2 < cautiousAlphaMaximin G {1, 2} ∧
      cautiousSuffixRoseVal G 0 < cautiousRoseVal G 0 := by
  let G : NPlayerConeGame.{0, 0, 0} 3 ℚ :=
    { A := chainFrictionGame.A
      ι := fun _ => Fin 2
      U := fun i k x => chainFrictionGame.U x i + (if i = 0 ∧ k = 1 then 2 else 0) }
  have hcaut : G.cautiousGame = chainFrictionGame :=
    nplayerGame_ext_U chainFrictionGame _ fun x i => by
      apply le_antisymm
      · exact (finMin_le _ (0 : Fin 2)).trans (by simp [G])
      · rw [le_finMin_iff]; intro k; fin_cases k <;> fin_cases i <;> norm_num [G]
  have hcore : InCautiousAlphaCore G ![0, 5, 5] := by
    unfold InCautiousAlphaCore; rw [hcaut]; exact chainFrictionGame_alphaCore_nonempty
  have hviol : cautiousRoseVal G 1 + cautiousRoseVal G 2 < cautiousAlphaMaximin G {1, 2} := by
    unfold cautiousRoseVal cautiousAlphaMaximin
    rw [hcaut]
    exact chainFrictionGame_roseVal_violates_alphaCore.2.1
  have hsep : cautiousSuffixRoseVal G 0 < cautiousRoseVal G 0 := by
    unfold cautiousSuffixRoseVal cautiousRoseVal
    rw [hcaut]
    exact roseVal_ne_suffixRoseVal.1
  exact ⟨G, hcore, hviol, hsep⟩

end SuffixConeROSE

/-! ### §3. Endogenous Timing Under Incomplete Cones: `n = 2` vs. `n = 3` (`ℝ`-free) -/

section ConeEndogenousTiming

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Universal `n = 2` Reflective Timing Fixed Point for `timingMetaGameN`:**
For EVERY 2-player game `G : NPlayerGame 2 R`, the `N`-player linear-extension timing meta-game
`timingMetaGameN G` has the **exact same ROSE value** as `G`! -/
theorem twoPlayer_timingMetaGameN_fixedPoint (G : NPlayerGame.{_, u} 2 R) (i : Fin 2) :
    roseVal (timingMetaGameN G) i = roseVal G i := by
  let fromPair : G.A 0 → G.A 1 → (∀ j : Fin 2, G.A j) := fun a b j =>
    match j with | ⟨0, _⟩ => a | ⟨1, _⟩ => b
  let G2 : TwoPlayerGame (G.A 0) (G.A 1) R :=
    { u₁ := fun a b => G.U (fromPair a b) 0
      u₂ := fun a b => G.U (fromPair a b) 1 }
  let toAct : ∀ j : Fin 2, G2.toNPlayer.A j → G.A j := fun j =>
    match j with | ⟨0, _⟩ => id | ⟨1, _⟩ => id
  have htoAct_surj : ∀ j : Fin 2, Function.Surjective (toAct j) := fun j => by
    fin_cases j <;> exact Function.surjective_id
  have hU_eq : ∀ (x : ∀ j, G2.toNPlayer.A j) (k : Fin 2),
      G2.toNPlayer.U x k = G.U (fun j => toAct j (x j)) k := fun x k => by
    have hx : (fun j => toAct j (x j)) = fromPair (x 0) (x 1) := by
      funext j; fin_cases j <;> rfl
    rw [hx]; fin_cases k <;> rfl
  have hinit_eq : ∀ (σ : Equiv.Perm (Fin 2)) (b : Fin 2),
      initVal G2.toNPlayer σ b = initVal G σ b := fun σ b =>
    initVal_surjective_invariance G G2.toNPlayer toAct htoAct_surj hU_eq σ b
  have hrose_eq : ∀ j : Fin 2, roseVal G2.toNPlayer j = roseVal G j := fun j =>
    roseVal_surjective_invariance G G2.toNPlayer toAct htoAct_surj hU_eq j
  have htim_eq : timingMetaGameN G2.toNPlayer = timingMetaGameN G := by
    unfold timingMetaGameN
    congr 1; funext t j
    congr 1; refine Finset.sum_congr rfl fun σ _ => hinit_eq σ (σ.symm j)
  -- Now compare `timingMetaGameN G2.toNPlayer` with `(timingMetaGame G2).toNPlayer`!
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hM : finMax (fun x : ∀ j, G2.toNPlayer.A j => ∑ j : Fin 2, G2.toNPlayer.U x j) =
      maxSurplus G2 := by
    unfold maxSurplus
    let toP : (∀ j, G2.toNPlayer.A j) → G.A 0 × G.A 1 := fun x => (x 0, x 1)
    have hs : Function.Surjective toP := fun p =>
      ⟨fun j => match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2, rfl⟩
    rw [← finMax_comp_surj _ hs]; congr 1; funext x; rw [Fin.sum_univ_two]; rfl
  have hf0 : Finset.univ.filter (fun k : Fin 2 => 0 ≤ k.val) = {0, 1} := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 2 => 1 ≤ k.val) = {1} := by decide
  have h1_0 : initVal G2.toNPlayer 1 0 = initROSE₁ G2 := by
    let x₀ : ∀ j, G2.toNPlayer.A j := Classical.arbitrary _
    change initVal G2.toNPlayer 1 ⟨0, by omega⟩ = initROSE₁ G2
    rw [initVal_zero_eq G2.toNPlayer (by omega) 1 x₀]
    change contextValAux G2.toNPlayer 1 0 1 (by omega) x₀ = initROSE₁ G2
    unfold contextValAux initROSE₁ extractSurp₁
    change finMax (fun a : G.A 0 =>
        finMax (fun b : G.A 1 => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 0 ≤ k.val),
          G2.toNPlayer.U (Function.update (Function.update x₀ 0 a) 1 b) k) -
        finMax (fun b : G.A 1 => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 1 ≤ k.val),
          G2.toNPlayer.U (Function.update (Function.update x₀ 0 a) 1 b) k)) = _
    simp only [hf0, hf1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton]
    rfl
  have h1_1 : initVal G2.toNPlayer 1 1 = yieldROSE₂ G2 := by
    have hp := initVal_pareto G2.toNPlayer 1 (by omega)
    rw [Fin.sum_univ_two, h1_0, hM] at hp
    unfold yieldROSE₂; linarith
  have hsw_0 : initVal G2.toNPlayer sw 0 = initROSE₂ G2 := by
    let x₀ : ∀ j, G2.toNPlayer.A j := Classical.arbitrary _
    change initVal G2.toNPlayer sw ⟨0, by omega⟩ = initROSE₂ G2
    rw [initVal_zero_eq G2.toNPlayer (by omega) sw x₀]
    change contextValAux G2.toNPlayer sw 0 1 (by omega) x₀ = initROSE₂ G2
    unfold contextValAux initROSE₂ extractSurp₂
    have hsw0 : sw 0 = 1 := by decide
    have hsw1 : sw 1 = 0 := by decide
    change finMax (fun b : G.A 1 =>
        finMax (fun a : G.A 0 => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 0 ≤ k.val),
          G2.toNPlayer.U (Function.update (Function.update x₀ 1 b) 0 a) (sw k)) -
        finMax (fun a : G.A 0 => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 1 ≤ k.val),
          G2.toNPlayer.U (Function.update (Function.update x₀ 1 b) 0 a) (sw k))) = _
    simp only [hf0, hf1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton,
      hsw0, hsw1]
    congr 1; funext b; congr 1; congr 1; funext a; exact add_comm _ _
  have hsw_1 : initVal G2.toNPlayer sw 1 = yieldROSE₁ G2 := by
    have hp := initVal_pareto G2.toNPlayer sw (by omega)
    rw [Fin.sum_univ_two, hsw_0, hM] at hp
    unfold yieldROSE₁; linarith
  let toTim : ∀ j : Fin 2, (timingMetaGame G2).toNPlayer.A j → (timingMetaGameN G2.toNPlayer).A j :=
    fun j => match j with | ⟨0, _⟩ => id | ⟨1, _⟩ => id
  have htoTim_surj : ∀ j : Fin 2, Function.Surjective (toTim j) := fun j => by
    fin_cases j <;> exact Function.surjective_id
  have htim_U : ∀ (t : ∀ j, (timingMetaGame G2).toNPlayer.A j) (k : Fin 2),
      (timingMetaGame G2).toNPlayer.U t k =
        (timingMetaGameN G2.toNPlayer).U (fun j => toTim j (t j)) k := by
    intro t k
    let t0 : TimingAction := t 0
    let t1 : TimingAction := t 1
    have ht01 : (fun j => toTim j (t j)) = ![t0, t1] := by funext j; fin_cases j <;> rfl
    have hL0 : (timingMetaGame G2).toNPlayer.U t 0 = (timingMetaGame G2).u₁ t0 t1 := rfl
    have hL1 : (timingMetaGame G2).toNPlayer.U t 1 = (timingMetaGame G2).u₂ t0 t1 := rfl
    rw [ht01]
    cases ht0 : t0 <;> cases ht1 : t1
    · have hcp : compatiblePerms (![TimingAction.commitEarly, TimingAction.commitEarly]) =
          {1, sw} := by decide
      have hcard : (compatiblePerms (![TimingAction.commitEarly, TimingAction.commitEarly])).card =
          2 := by decide
      fin_cases k
      · dsimp only [Fin.zero_eta, Fin.isValue]
        rw [hL0, ht0, ht1]
        dsimp only [timingMetaGameN]
        rw [hcard, hcp, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ sw)]
        have hs0 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := by decide
        have hs1 : sw.symm 0 = 1 := by decide
        rw [hs0, hs1, h1_0, hsw_1]; simp [timingMetaGame, rose2₁]
      · dsimp only [Fin.mk_one, Fin.isValue]
        rw [hL1, ht0, ht1]
        dsimp only [timingMetaGameN]
        rw [hcard, hcp, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ sw)]
        have hs0 : (1 : Equiv.Perm (Fin 2)).symm 1 = 1 := by decide
        have hs1 : sw.symm 1 = 0 := by decide
        rw [hs0, hs1, h1_1, hsw_0]; simp [timingMetaGame, rose2₂]; ring
    · have hcp : compatiblePerms (![TimingAction.commitEarly, TimingAction.wait]) = {1} := by decide
      have hcard : (compatiblePerms (![TimingAction.commitEarly, TimingAction.wait])).card = 1 := by
        decide
      fin_cases k
      · dsimp only [Fin.zero_eta, Fin.isValue]
        rw [hL0, ht0, ht1]
        dsimp only [timingMetaGameN]
        rw [hcard, hcp, Finset.sum_singleton]
        have hs0 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := by decide
        rw [hs0, h1_0]; simp [timingMetaGame]
      · dsimp only [Fin.mk_one, Fin.isValue]
        rw [hL1, ht0, ht1]
        dsimp only [timingMetaGameN]
        rw [hcard, hcp, Finset.sum_singleton]
        have hs0 : (1 : Equiv.Perm (Fin 2)).symm 1 = 1 := by decide
        rw [hs0, h1_1]; simp [timingMetaGame]
    · have hcp : compatiblePerms (![TimingAction.wait, TimingAction.commitEarly]) = {sw} := by
        decide
      have hcard : (compatiblePerms (![TimingAction.wait, TimingAction.commitEarly])).card = 1 := by
        decide
      fin_cases k
      · dsimp only [Fin.zero_eta, Fin.isValue]
        rw [hL0, ht0, ht1]
        dsimp only [timingMetaGameN]
        rw [hcard, hcp, Finset.sum_singleton]
        have hs1 : sw.symm 0 = 1 := by decide
        rw [hs1, hsw_1]; simp [timingMetaGame]
      · dsimp only [Fin.mk_one, Fin.isValue]
        rw [hL1, ht0, ht1]
        dsimp only [timingMetaGameN]
        rw [hcard, hcp, Finset.sum_singleton]
        have hs1 : sw.symm 1 = 0 := by decide
        rw [hs1, hsw_0]; simp [timingMetaGame]
    · have hcp : compatiblePerms (![TimingAction.wait, TimingAction.wait]) = {1, sw} := by decide
      have hcard : (compatiblePerms (![TimingAction.wait, TimingAction.wait])).card = 2 := by decide
      fin_cases k
      · dsimp only [Fin.zero_eta, Fin.isValue]
        rw [hL0, ht0, ht1]
        dsimp only [timingMetaGameN]
        rw [hcard, hcp, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ sw)]
        have hs0 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := by decide
        have hs1 : sw.symm 0 = 1 := by decide
        rw [hs0, hs1, h1_0, hsw_1]; simp [timingMetaGame, rose2₁]
      · dsimp only [Fin.mk_one, Fin.isValue]
        rw [hL1, ht0, ht1]
        dsimp only [timingMetaGameN]
        rw [hcard, hcp, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ sw)]
        have hs0 : (1 : Equiv.Perm (Fin 2)).symm 1 = 1 := by decide
        have hs1 : sw.symm 1 = 0 := by decide
        rw [hs0, hs1, h1_1, hsw_0]; simp [timingMetaGame, rose2₂]; ring
  have hrose_tim := roseVal_surjective_invariance (timingMetaGameN G2.toNPlayer)
    (timingMetaGame G2).toNPlayer toTim htoTim_surj htim_U i
  rw [← htim_eq, ← hrose_tim, ← hrose_eq i]
  have hfp := rose2_timingMetaGame_fixedPoint G2
  have h2a := roseVal_two_eq_rose2 (timingMetaGame G2)
  have h2b := roseVal_two_eq_rose2 G2
  fin_cases i
  · dsimp; rw [h2a.1, h2b.1, hfp.1]
  · dsimp; rw [h2a.2, h2b.2, hfp.2]

/-- Ex-ante cautious `N`-player linear-extension timing meta-game. -/
def cautiousTimingMetaGame {n : ℕ} (G : NPlayerConeGame n R) : NPlayerGame n R :=
  timingMetaGameN G.cautiousGame

/-- Ex-post completionwise `N`-player timing meta-game lower ROSE bound. -/
def coneTimingRoseLower {n : ℕ} (G : NPlayerConeGame n R) (i : Fin n) : R :=
  finMin (fun κ : ∀ j : Fin n, G.ι j => roseVal (timingMetaGameN (G.atCompletion κ)) i)

/-- Ex-post completionwise `N`-player timing meta-game upper ROSE bound. -/
def coneTimingRoseUpper {n : ℕ} (G : NPlayerConeGame n R) (i : Fin n) : R :=
  finMax (fun κ : ∀ j : Fin n, G.ι j => roseVal (timingMetaGameN (G.atCompletion κ)) i)

/-- Ex-post completionwise 3-player ordered-2-block timing meta-game lower Suffix-ROSE bound. -/
def coneBlockTimingRoseLower (G : NPlayerConeGame 3 R) (i : Fin 3) : R :=
  finMin (fun κ : ∀ j : Fin 3, G.ι j =>
    suffixRoseVal (blockTimingMetaGame3 (G.atCompletion κ)) i)

/-- Ex-post completionwise 3-player ordered-2-block timing meta-game upper Suffix-ROSE bound. -/
def coneBlockTimingRoseUpper (G : NPlayerConeGame 3 R) (i : Fin 3) : R :=
  finMax (fun κ : ∀ j : Fin 3, G.ι j =>
    suffixRoseVal (blockTimingMetaGame3 (G.atCompletion κ)) i)

/-- **Universal `n = 2` Incomplete-Cone Reflective Timing Fixed Point (Ex-Ante & Ex-Post!):**
For EVERY 2-player `NPlayerConeGame 2 R`, BOTH ex-ante `cautiousRoseVal` AND ex-post
`[coneRoseLower, coneRoseUpper]` are **exact reflective timing fixed points**! -/
theorem twoPlayer_cone_timing_fixedPoint (G : NPlayerConeGame 2 R) (i : Fin 2) :
    roseVal (cautiousTimingMetaGame G) i = cautiousRoseVal G i ∧
    coneTimingRoseLower G i = coneRoseLower G i ∧
    coneTimingRoseUpper G i = coneRoseUpper G i := by
  refine ⟨twoPlayer_timingMetaGameN_fixedPoint G.cautiousGame i, ?_, ?_⟩
  · unfold coneTimingRoseLower coneRoseLower
    congr 1; funext κ; exact twoPlayer_timingMetaGameN_fixedPoint (G.atCompletion κ) i
  · unfold coneTimingRoseUpper coneRoseUpper
    congr 1; funext κ; exact twoPlayer_timingMetaGameN_fixedPoint (G.atCompletion κ) i

/-- **2-Player Completion-Induced Endogenous Timing Flip (`cone_timing_preference_flip`):**
Even though 2-player incomplete-cone ROSE values are reflective-timing-invariant, uncertainty
across two completions — Battle of the Sexes (`Λ = +10 > 0`) vs. Matching Pennies (`Λ = -2 < 0`) —
**reverses** the strictly dominant endogenous timing choice across the agent's own cone:
* At completion `0` (BoS): `commitEarly` strictly dominates `wait` for both players!
* At completion `1` (MP): `wait` strictly dominates `commitEarly` for both players! -/
theorem cone_timing_preference_flip :
    ∃ G : Fin 2 → TwoPlayerGame Bool Bool R,
      (∀ t₂, (timingMetaGame (G 0)).u₁ .wait t₂ < (timingMetaGame (G 0)).u₁ .commitEarly t₂) ∧
      (∀ t₂, (timingMetaGame (G 1)).u₁ .commitEarly t₂ < (timingMetaGame (G 1)).u₁ .wait t₂) := by
  let bos : TwoPlayerGame Bool Bool R :=
    { u₁ := fun a b => if a = true ∧ b = true then 10 else if a = false ∧ b = false then 2 else 0
      u₂ := fun a b => if a = true ∧ b = true then 2 else if a = false ∧ b = false then 10 else 0 }
  let mp : TwoPlayerGame Bool Bool R :=
    { u₁ := fun a b => if a = b then 2 else 0
      u₂ := fun a b => if a = b then 0 else 2 }
  have hbos_M : maxSurplus bos = 12 := by
    unfold maxSurplus
    apply le_antisymm
    · rw [finMax_le_iff]; rintro ⟨a, b⟩; cases a <;> cases b <;> norm_num [bos]
    · have h := le_finMax (fun p : Bool × Bool => bos.u₁ p.1 p.2 + bos.u₂ p.1 p.2) (true, true)
      have hv : bos.u₁ true true + bos.u₂ true true = 12 := by norm_num [bos]
      linarith
  have hbos_i1 : initROSE₁ bos = 10 := by
    unfold initROSE₁ extractSurp₁
    apply le_antisymm
    · rw [finMax_le_iff]; intro a
      have h1 : finMax (fun b : Bool => bos.u₁ a b + bos.u₂ a b) = 12 := by
        apply le_antisymm
        · rw [finMax_le_iff]; intro b; cases a <;> cases b <;> norm_num [bos]
        · cases a
          · exact (le_finMax _ false).trans' (by norm_num [bos])
          · exact (le_finMax _ true).trans' (by norm_num [bos])
      have h2 : (2 : R) ≤ finMax (fun b : Bool => bos.u₂ a b) := by
        cases a
        · exact (le_finMax _ false).trans' (by norm_num [bos])
        · exact (le_finMax _ true).trans' (by norm_num [bos])
      linarith
    · refine le_trans ?_ (le_finMax _ true)
      have h1 : finMax (fun b : Bool => bos.u₁ true b + bos.u₂ true b) = 12 := by
        apply le_antisymm
        · rw [finMax_le_iff]; intro b; cases b <;> norm_num [bos]
        · exact (le_finMax _ true).trans' (by norm_num [bos])
      have h2 : finMax (fun b : Bool => bos.u₂ true b) = 2 := by
        apply le_antisymm
        · rw [finMax_le_iff]; intro b; cases b <;> norm_num [bos]
        · exact (le_finMax _ true).trans' (by norm_num [bos])
      linarith
  have hbos_i2 : initROSE₂ bos = 10 := by
    unfold initROSE₂ extractSurp₂
    apply le_antisymm
    · rw [finMax_le_iff]; intro b
      have h1 : finMax (fun a : Bool => bos.u₁ a b + bos.u₂ a b) = 12 := by
        apply le_antisymm
        · rw [finMax_le_iff]; intro a; cases a <;> cases b <;> norm_num [bos]
        · cases b
          · exact (le_finMax _ false).trans' (by norm_num [bos])
          · exact (le_finMax _ true).trans' (by norm_num [bos])
      have h2 : (2 : R) ≤ finMax (fun a : Bool => bos.u₁ a b) := by
        cases b
        · exact (le_finMax _ false).trans' (by norm_num [bos])
        · exact (le_finMax _ true).trans' (by norm_num [bos])
      linarith
    · refine le_trans ?_ (le_finMax _ false)
      have h1 : finMax (fun a : Bool => bos.u₁ a false + bos.u₂ a false) = 12 := by
        apply le_antisymm
        · rw [finMax_le_iff]; intro a; cases a <;> norm_num [bos]
        · exact (le_finMax _ false).trans' (by norm_num [bos])
      have h2 : finMax (fun a : Bool => bos.u₁ a false) = 2 := by
        apply le_antisymm
        · rw [finMax_le_iff]; intro a; cases a <;> norm_num [bos]
        · exact (le_finMax _ false).trans' (by norm_num [bos])
      linarith
  have hmp_M : maxSurplus mp = 2 := by
    unfold maxSurplus
    have h2 : ∀ p : Bool × Bool, mp.u₁ p.1 p.2 + mp.u₂ p.1 p.2 = 2 := by
      rintro ⟨a, b⟩; cases a <;> cases b <;> norm_num [mp]
    simp_rw [h2, finMax_const]
  have hmp_i1 : initROSE₁ mp = 0 := by
    unfold initROSE₁ extractSurp₁
    have h0 : ∀ a : Bool, finMax (fun b : Bool => mp.u₁ a b + mp.u₂ a b) -
        finMax (fun b : Bool => mp.u₂ a b) = 0 := fun a => by
      have h1 : finMax (fun b : Bool => mp.u₁ a b + mp.u₂ a b) = 2 := by
        have h : ∀ b : Bool, mp.u₁ a b + mp.u₂ a b = 2 := fun b => by
          cases a <;> cases b <;> norm_num [mp]
        simp_rw [h, finMax_const]
      have h2 : finMax (fun b : Bool => mp.u₂ a b) = 2 := by
        apply le_antisymm
        · rw [finMax_le_iff]; intro b; cases a <;> cases b <;> norm_num [mp]
        · cases a
          · exact (le_finMax _ true).trans' (by norm_num [mp])
          · exact (le_finMax _ false).trans' (by norm_num [mp])
      linarith
    simp_rw [h0, finMax_const]
  have hmp_i2 : initROSE₂ mp = 0 := by
    unfold initROSE₂ extractSurp₂
    have h0 : ∀ b : Bool, finMax (fun a : Bool => mp.u₁ a b + mp.u₂ a b) -
        finMax (fun a : Bool => mp.u₁ a b) = 0 := fun b => by
      have h1 : finMax (fun a : Bool => mp.u₁ a b + mp.u₂ a b) = 2 := by
        have h : ∀ a : Bool, mp.u₁ a b + mp.u₂ a b = 2 := fun a => by
          cases a <;> cases b <;> norm_num [mp]
        simp_rw [h, finMax_const]
      have h2 : finMax (fun a : Bool => mp.u₁ a b) = 2 := by
        apply le_antisymm
        · rw [finMax_le_iff]; intro a; cases a <;> cases b <;> norm_num [mp]
        · cases b
          · exact (le_finMax _ false).trans' (by norm_num [mp])
          · exact (le_finMax _ true).trans' (by norm_num [mp])
      linarith
    simp_rw [h0, finMax_const]
  refine ⟨fun k => if k = 0 then bos else mp, ?_, ?_⟩
  · intro t₂
    have hpos : 0 < commitmentPremium bos := by
      unfold commitmentPremium; rw [hbos_i1, hbos_i2, hbos_M]; norm_num
    exact (timingMetaGame_dominant_early_strict bos hpos).1 t₂
  · intro t₂
    have hneg : commitmentPremium mp < 0 := by
      unfold commitmentPremium; rw [hmp_i1, hmp_i2, hmp_M]; norm_num
    exact (timingMetaGame_dominant_wait_strict mp hneg).1 t₂

private lemma timingMetaGameN_shift {n : ℕ} (G : NPlayerGame.{_, u} n R) (c : Fin n → R) :
    timingMetaGameN (G.shift c) = (timingMetaGameN G).shift c := by
  unfold timingMetaGameN NPlayerGame.shift
  congr 1; funext t i
  have hpt : ∀ σ : Equiv.Perm (Fin n),
      initVal ⟨G.A, fun x j => G.U x j + c j⟩ σ (σ.symm i) =
        initVal G σ (σ.symm i) + c i := fun σ => by
    have h := initVal_shift G c σ (σ.symm i)
    simpa [NPlayerGame.shift] using h
  have hpos : (0 : R) < ((compatiblePerms t).card : R) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (compatiblePerms_nonempty t))
  rw [Finset.sum_congr rfl fun σ _ => hpt σ, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hpos.ne']

private lemma blockTimingMetaGame3_shift (G : NPlayerGame.{_, u} 3 R) (c : Fin 3 → R) :
    blockTimingMetaGame3 (G.shift c) = (blockTimingMetaGame3 G).shift c := by
  have hsuf_init_shift : ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3),
      suffixInitVal (G.shift c) σ (σ.symm i) = suffixInitVal G σ (σ.symm i) + c i := fun σ i => by
    unfold suffixInitVal
    have hperm : (G.shift c).permute σ = (G.permute σ).shift (fun b => c (σ b)) := rfl
    rw [hperm, suffixInitId_shift]
    simp
  have hblock_shift : ∀ (E : Finset (Fin 3)) (i : Fin 3),
      block2Val (G.shift c) E i = block2Val G E i + c i := fun E i => by
    unfold block2Val
    split_ifs with h2 h1
    · have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 2 ∉ E)).card = 2 := by
        have hall : ∀ F : Finset (Fin 3), F.card = 2 →
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 2 ∉ F)).card = 2 := by decide
        exact hall E h2
      have hpt : ∀ σ : Equiv.Perm (Fin 3),
          initVal (G.shift c) σ (σ.symm i) = initVal G σ (σ.symm i) + c i := fun σ => by
        simpa using initVal_shift G c σ (σ.symm i)
      rw [Finset.sum_congr rfl fun σ _ => hpt σ, Finset.sum_add_distrib, Finset.sum_const, hcard,
        nsmul_eq_mul, add_div]
      ring
    · have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 ∈ E)).card = 2 := by
        have hall : ∀ F : Finset (Fin 3), F.card = 1 →
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 ∈ F)).card = 2 := by decide
        exact hall E h1
      rw [Finset.sum_congr rfl fun σ _ => hsuf_init_shift σ i, Finset.sum_add_distrib,
        Finset.sum_const, hcard, nsmul_eq_mul, add_div]
      ring
    · rw [roseVal_shift, suffixRoseVal_shift]; ring
  exact nplayerGame_ext_U ((blockTimingMetaGame3 G).shift c) _ fun t i => hblock_shift _ i

/-- **Universal `n = 3` Incomplete-Cone Reflective Timing Breakdown (Ex-Ante & Ex-Post, Chain &
Suffix, plus TU Timing Collusion):**
On a genuinely incomplete 3-player cone lift of `bosMpGame` (every player's cone spans shifts
`{0, 4}`, so `cautiousGame = bosMpGame` and completions vary across `{0, 4}` shifts):
1. **Ex-ante `cautiousRoseVal` breaks reflective timing stability** under BOTH `timingMetaGameN`
   and `blockTimingMetaGame3` (`11/2 ≠ 5` for player `0`)!
2. **Ex-post `[coneRoseLower, coneRoseUpper]` ALSO breaks reflective timing stability** under BOTH
   `timingMetaGameN` and `blockTimingMetaGame3` (`coneTimingRoseLower G 0 = 11/2 ≠ 5 =
   coneRoseLower G 0` and `coneTimingRoseUpper G 0 = 19/2 ≠ 9 = coneRoseUpper G 0`)!
3. **TU Timing Collusion:** Coalition `{0, 1}` achieves `alphaMaximin = 11 > 10` in the timing
   meta-game by breaking player `1`'s individually strictly dominant `commitEarly` strategy! -/
theorem threePlayer_cone_timing_universal_breakdown :
    ∃ G : NPlayerConeGame.{0, 0, 0} 3 ℚ,
      roseVal (cautiousTimingMetaGame G) 0 ≠ cautiousRoseVal G 0 ∧
      coneTimingRoseLower G 0 ≠ coneRoseLower G 0 ∧
      coneTimingRoseUpper G 0 ≠ coneRoseUpper G 0 ∧
      coneBlockTimingRoseLower G 0 ≠ coneSuffixRoseLower G 0 ∧
      coneBlockTimingRoseUpper G 0 ≠ coneSuffixRoseUpper G 0 ∧
      (10 : ℚ) < alphaMaximin (cautiousTimingMetaGame G) {0, 1} := by
  let G : NPlayerConeGame.{0, 0, 0} 3 ℚ :=
    { A := bosMpGame.A
      ι := fun _ => Fin 2
      U := fun i k x => bosMpGame.U x i + (if k = 0 then 0 else 4) }
  have hcaut : G.cautiousGame = bosMpGame :=
    nplayerGame_ext_U bosMpGame _ fun x i => by
      apply le_antisymm
      · exact (finMin_le _ (0 : Fin 2)).trans (by simp [G])
      · rw [le_finMin_iff]; intro k; fin_cases k <;> norm_num [G]
  have hat : ∀ κ : ∀ j : Fin 3, G.ι j,
      G.atCompletion κ = bosMpGame.shift (fun i => if κ i = 0 then 0 else 4) := fun _ => rfl
  have hbase_C : roseVal bosMpGame 0 = 5 := by
    have h := congrFun bosMpGame_base_values.1 0; simpa using h
  have hbase_S : suffixRoseVal bosMpGame 0 = 5 := by
    have h := congrFun bosMpGame_base_values.2 0; simpa using h
  have htim_C : roseVal (timingMetaGameN bosMpGame) 0 = 11 / 2 := by
    have h := congrFun timing3_chain_breaks_fixedPoint.1 0; simpa using h
  have htim_S : suffixRoseVal (blockTimingMetaGame3 bosMpGame) 0 = 11 / 2 := by
    have h := congrFun timing3_suffix_breaks_fixedPoint.1 0; simpa using h
  have hmin_shift : ∀ v : ℚ,
      finMin (fun κ : ∀ j : Fin 3, Fin 2 => v + (if κ 0 = 0 then (0 : ℚ) else 4)) = v := fun v => by
    apply le_antisymm
    · exact (finMin_le _ (fun _ => 0)).trans (by simp)
    · rw [le_finMin_iff]; intro κ; generalize (κ 0 : Fin 2) = k0; fin_cases k0 <;> norm_num
  have hmax_shift : ∀ v : ℚ,
      finMax (fun κ : ∀ j : Fin 3, Fin 2 => v + (if κ 0 = 0 then (0 : ℚ) else 4)) = v + 4 := by
    intro v
    apply le_antisymm
    · rw [finMax_le_iff]; intro κ; generalize (κ 0 : Fin 2) = k0; fin_cases k0 <;> norm_num
    · exact (le_finMax _ (fun _ => 1)).trans' (by simp)
  have hC_lo : coneRoseLower G 0 = 5 := by
    unfold coneRoseLower
    have hpt : ∀ κ : ∀ j : Fin 3, G.ι j,
        roseVal (G.atCompletion κ) 0 = 5 + (if κ 0 = 0 then (0 : ℚ) else 4) := fun κ => by
      rw [hat κ, roseVal_shift, hbase_C]
    simp_rw [hpt]; exact hmin_shift 5
  have hC_hi : coneRoseUpper G 0 = 9 := by
    unfold coneRoseUpper
    have hpt : ∀ κ : ∀ j : Fin 3, G.ι j,
        roseVal (G.atCompletion κ) 0 = 5 + (if κ 0 = 0 then (0 : ℚ) else 4) := fun κ => by
      rw [hat κ, roseVal_shift, hbase_C]
    simp_rw [hpt]; rw [hmax_shift 5]; norm_num
  have hCT_lo : coneTimingRoseLower G 0 = 11 / 2 := by
    unfold coneTimingRoseLower
    have hpt : ∀ κ : ∀ j : Fin 3, G.ι j,
        roseVal (timingMetaGameN (G.atCompletion κ)) 0 =
          11 / 2 + (if κ 0 = 0 then (0 : ℚ) else 4) := fun κ => by
      rw [hat κ, timingMetaGameN_shift, roseVal_shift, htim_C]
    simp_rw [hpt]; exact hmin_shift (11 / 2)
  have hCT_hi : coneTimingRoseUpper G 0 = 19 / 2 := by
    unfold coneTimingRoseUpper
    have hpt : ∀ κ : ∀ j : Fin 3, G.ι j,
        roseVal (timingMetaGameN (G.atCompletion κ)) 0 =
          11 / 2 + (if κ 0 = 0 then (0 : ℚ) else 4) := fun κ => by
      rw [hat κ, timingMetaGameN_shift, roseVal_shift, htim_C]
    simp_rw [hpt]; rw [hmax_shift (11 / 2)]; norm_num
  have hS_lo : coneSuffixRoseLower G 0 = 5 := by
    unfold coneSuffixRoseLower
    have hpt : ∀ κ : ∀ j : Fin 3, G.ι j,
        suffixRoseVal (G.atCompletion κ) 0 = 5 + (if κ 0 = 0 then (0 : ℚ) else 4) := fun κ => by
      rw [hat κ, suffixRoseVal_shift, hbase_S]
    simp_rw [hpt]; exact hmin_shift 5
  have hS_hi : coneSuffixRoseUpper G 0 = 9 := by
    unfold coneSuffixRoseUpper
    have hpt : ∀ κ : ∀ j : Fin 3, G.ι j,
        suffixRoseVal (G.atCompletion κ) 0 = 5 + (if κ 0 = 0 then (0 : ℚ) else 4) := fun κ => by
      rw [hat κ, suffixRoseVal_shift, hbase_S]
    simp_rw [hpt]; rw [hmax_shift 5]; norm_num
  have hST_lo : coneBlockTimingRoseLower G 0 = 11 / 2 := by
    unfold coneBlockTimingRoseLower
    have hpt : ∀ κ : ∀ j : Fin 3, G.ι j,
        suffixRoseVal (blockTimingMetaGame3 (G.atCompletion κ)) 0 =
          11 / 2 + (if κ 0 = 0 then (0 : ℚ) else 4) := fun κ => by
      rw [hat κ, blockTimingMetaGame3_shift, suffixRoseVal_shift, htim_S]
    simp_rw [hpt]; exact hmin_shift (11 / 2)
  have hST_hi : coneBlockTimingRoseUpper G 0 = 19 / 2 := by
    unfold coneBlockTimingRoseUpper
    have hpt : ∀ κ : ∀ j : Fin 3, G.ι j,
        suffixRoseVal (blockTimingMetaGame3 (G.atCompletion κ)) 0 =
          11 / 2 + (if κ 0 = 0 then (0 : ℚ) else 4) := fun κ => by
      rw [hat κ, blockTimingMetaGame3_shift, suffixRoseVal_shift, htim_S]
    simp_rw [hpt]; rw [hmax_shift (11 / 2)]; norm_num
  refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cautiousTimingMetaGame cautiousRoseVal; rw [hcaut, htim_C, hbase_C]; norm_num
  · rw [hCT_lo, hC_lo]; norm_num
  · rw [hCT_hi, hC_hi]; norm_num
  · rw [hST_lo, hS_lo]; norm_num
  · rw [hST_hi, hS_hi]; norm_num
  · unfold cautiousTimingMetaGame; rw [hcaut]
    have hcol := timing3_tu_collusion_gap
    linarith [hcol.1]

end ConeEndogenousTiming

/-! ### §4. Mixed-Strategy `NPlayerConeGame` & Three-Way Hedging-Tax Hierarchy (over `ℝ`) -/

section MixedConeROSE

/-- Continuity of the finite minimum `x ↦ finMin (fun k => f k x)` of continuous real functions. -/
private theorem continuous_finMin {X ι : Type*} [TopologicalSpace X] [Fintype ι] [Nonempty ι]
    (f : ι → X → ℝ) (hf : ∀ k, Continuous (f k)) :
    Continuous (fun x : X => finMin (fun k : ι => f k x)) := by
  have haux : ∀ (s : Finset ι) (hs : s.Nonempty),
      Continuous (fun x : X => s.inf' hs (fun k => f k x)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | cons a t ha ih =>
      intro hs
      by_cases ht : t.Nonempty
      · have hfun : (fun x : X => (Finset.cons a t ha).inf' hs (fun k => f k x)) =
            fun x => min (f a x) (t.inf' ht (fun k => f k x)) := by
          funext x; exact Finset.inf'_cons (f := fun k => f k x) ht
        rw [hfun]
        exact (hf a).min (ih ht)
      · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        subst hte
        have hfun : (fun x : X => (Finset.cons a ∅ ha).inf' hs (fun k => f k x)) = f a := by
          funext x; simp
        rw [hfun]
        exact hf a
  exact haux Finset.univ Finset.univ_nonempty

variable {n : ℕ}

/-- **Ex-Ante Mixed Cautious Strategic Cone Game (`G.mixedCautiousGame : CompactGame n`):**
each player `i : Fin n` chooses a mixed strategy `μ i : Simplex (G.A i)`, and evaluates profile
`μ` by their worst-case expected utility across their unresolved cone:
`finMin (fun k : G.ι i => ∑ x, (∏ j, (μ j).1 (x j)) * G.U i k x)`. -/
noncomputable def NPlayerConeGame.mixedCautiousGame (G : NPlayerConeGame n ℝ) : CompactGame n where
  S i := Simplex (G.A i)
  U μ i := finMin (fun k : G.ι i =>
    expectedPayoff ⟨G.A, fun x _ => G.U i k x⟩ μ i)
  continuousU i :=
    continuous_finMin (X := ∀ j, Simplex (G.A j)) (ι := G.ι i)
      (fun k μ => expectedPayoff ⟨G.A, fun x _ => G.U i k x⟩ μ i)
      (fun k => continuous_expectedPayoff ⟨G.A, fun x _ => G.U i k x⟩ i)

/-- **Ex-Ante Mixed Cautious Recursive `N`-Player Cone-ROSE (`mixedCautiousRoseVal`):** -/
noncomputable def mixedCautiousRoseVal (G : NPlayerConeGame n ℝ) (i : Fin n) : ℝ :=
  compactRoseVal G.mixedCautiousGame i

/-- **Ex-Post Mixed Completionwise Cone-ROSE Lower Bound (`mixedConeRoseLower`):** -/
noncomputable def mixedConeRoseLower (G : NPlayerConeGame n ℝ) (i : Fin n) : ℝ :=
  finMin (fun κ : ∀ j : Fin n, G.ι j => mixedRoseVal (G.atCompletion κ) i)

/-- **Ex-Post Mixed Completionwise Cone-ROSE Upper Bound (`mixedConeRoseUpper`):** -/
noncomputable def mixedConeRoseUpper (G : NPlayerConeGame n ℝ) (i : Fin n) : ℝ :=
  finMax (fun κ : ∀ j : Fin n, G.ι j => mixedRoseVal (G.atCompletion κ) i)

/-- **Core Axioms of Ex-Ante Mixed Cautious Cone-ROSE (Pareto, Mixed Maximin, Sub-Max):** -/
theorem mixedCautiousRoseVal_core_axioms (G : NPlayerConeGame n ℝ) (hn : 0 < n) (i : Fin n) :
    (∑ j : Fin n, mixedCautiousRoseVal G j =
      cMax (fun μ : ∀ j, Simplex (G.A j) => ∑ j : Fin n, G.mixedCautiousGame.U μ j)) ∧
    compactMaximinVal G.mixedCautiousGame i ≤ mixedCautiousRoseVal G i ∧
    mixedCautiousRoseVal G i ≤ compactMaxPayoff G.mixedCautiousGame i :=
  ⟨compactRoseVal_pareto G.mixedCautiousGame hn,
   compactRoseVal_ge_maximin G.mixedCautiousGame i,
   compactRoseVal_le_max G.mixedCautiousGame i⟩

/-- **Exact Singleton Reduction of Mixed-Strategy Incomplete-Cone ROSE:**
on any sharp game `toConeGame G`, `mixedCautiousRoseVal`, `mixedConeRoseLower`, and
`mixedConeRoseUpper` all collapse identically to `mixedRoseVal G`! -/
theorem mixedConeRose_of_singletons (G : NPlayerGame n ℝ) (i : Fin n) :
    mixedCautiousRoseVal (toConeGame G) i = mixedRoseVal G i ∧
    mixedConeRoseLower (toConeGame G) i = mixedRoseVal G i ∧
    mixedConeRoseUpper (toConeGame G) i = mixedRoseVal G i := by
  have hat : ∀ κ : ∀ j : Fin n, (toConeGame G).ι j, (toConeGame G).atCompletion κ = G := fun _ => by
    cases G; rfl
  have hcaut : mixedCautiousRoseVal (toConeGame G) i = mixedRoseVal G i := by
    refine compactRoseVal_surjective_invariance G.mixed (toConeGame G).mixedCautiousGame
      (fun _ => id) (fun _ => Function.surjective_id) (fun μ k => ?_) i
    change finMin (fun _ : (toConeGame G).ι k => expectedPayoff G μ k) = expectedPayoff G μ k
    exact finMin_const _
  refine ⟨hcaut, ?_, ?_⟩
  · unfold mixedConeRoseLower; simp_rw [hat]; exact finMin_const _
  · unfold mixedConeRoseUpper; simp_rw [hat]; exact finMax_const _

/-- **Completion-Cloning Invariance of Both Ex-Ante & Ex-Post Mixed Cone-ROSE:** -/
theorem mixedConeRose_completion_clone_inv (G : NPlayerConeGame n ℝ)
    (ι' : Fin n → Type*) [∀ i, Fintype (ι' i)] [∀ i, Nonempty (ι' i)]
    (f : ∀ i : Fin n, ι' i → G.ι i) (hf : ∀ i, Function.Surjective (f i)) (i : Fin n) :
    mixedCautiousRoseVal (G.reindexCones ι' f) i = mixedCautiousRoseVal G i ∧
    mixedConeRoseLower (G.reindexCones ι' f) i = mixedConeRoseLower G i ∧
    mixedConeRoseUpper (G.reindexCones ι' f) i = mixedConeRoseUpper G i := by
  have hcaut : mixedCautiousRoseVal (G.reindexCones ι' f) i = mixedCautiousRoseVal G i := by
    refine compactRoseVal_surjective_invariance G.mixedCautiousGame
      (G.reindexCones ι' f).mixedCautiousGame (fun _ => id) (fun _ => Function.surjective_id)
      (fun μ k => ?_) i
    exact finMin_comp_surj
      (fun r : G.ι k => ∑ x : ∀ j, G.A j, (∏ j : Fin n, (μ j).1 (x j)) * G.U k r x) (hf k)
  let Fκ : (∀ j : Fin n, ι' j) → (∀ j : Fin n, G.ι j) := fun κ' j => f j (κ' j)
  have hFκ_surj : Function.Surjective Fκ := fun κ => by
    choose g hg using fun j => hf j (κ j)
    exact ⟨g, funext hg⟩
  refine ⟨hcaut, ?_, ?_⟩
  · unfold mixedConeRoseLower
    exact finMin_comp_surj (fun κ => mixedRoseVal (G.atCompletion κ) i) hFκ_surj
  · unfold mixedConeRoseUpper
    exact finMax_comp_surj (fun κ => mixedRoseVal (G.atCompletion κ) i) hFκ_surj

/-- **Threat-Resistance of Ex-Ante Mixed Cautious Cone-ROSE (Even with Correlated Mixtures!):**
adding uniform destructive buttons `δ i d j ≤ 0` leaves `mixedCautiousRoseVal` 100% invariant
even when players correlate their mixed strategies across base actions and threat buttons! -/
theorem mixedCautiousRoseVal_threat_resistant (G : NPlayerConeGame n ℝ)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → ℝ)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hburn : ∀ i d j, δ i d j ≤ 0) (i : Fin n) :
    mixedCautiousRoseVal (G.addConePerturb D (fun k d j _ => δ k d j)) i =
      mixedCautiousRoseVal G i := by
  let δm : ∀ j, Simplex (D j) → Fin n → ℝ := fun j q k => ∑ d : D j, q.1 d * δ j d k
  have hδm : ∀ j k, Continuous (fun q : Simplex (D j) => δm j q k) := fun j k =>
    continuous_finsetSum Finset.univ fun d _ => (continuous_simplex_apply d).mul continuous_const
  have hsurj := compactRoseVal_surjective_invariance
    (G.mixedCautiousGame.addPerturb (fun j => Simplex (D j)) δm hδm)
    (G.addConePerturb D (fun k d j _ => δ k d j)).mixedCautiousGame
    (fun _ p => (p.marg₁, p.marg₂))
    (fun _ => Simplex.margPair_surjective)
    (fun μ k => by
      let μ' : ∀ j, Simplex (G.A j × D j) := μ
      have hterm : ∀ r : G.ι k,
          (∑ x : ∀ j, G.A j × D j, (∏ j : Fin n, (μ' j).1 (x j)) *
            (G.U k r (fun j => (x j).1) + ∑ m : Fin n, δ m (x m).2 k)) =
          (∑ a : ∀ j, G.A j, (∏ j : Fin n, (μ' j).marg₁.1 (a j)) * G.U k r a) +
            ∑ m : Fin n, δm m (μ' m).marg₂ k := fun r => by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · exact sum_prod_simplex_fst μ' (fun a => G.U k r a)
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [sum_prod_simplex_coord μ' m (fun ad => δ m ad.2 k)]
          change ∑ ad : G.A m × D m, (μ' m).1 ad * δ m ad.2 k =
            ∑ d : D m, (∑ a : G.A m, (μ' m).1 (a, d)) * δ m d k
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun d _ => by rw [Finset.sum_mul]
      change finMin (fun r : G.ι k => ∑ x : ∀ j, G.A j × D j, (∏ j : Fin n, (μ' j).1 (x j)) *
          (G.U k r (fun j => (x j).1) + ∑ m : Fin n, δ m (x m).2 k)) =
        finMin (fun r : G.ι k => ∑ a : ∀ j, G.A j, (∏ j : Fin n, (μ' j).marg₁.1 (a j)) *
          G.U k r a) + ∑ m : Fin n, δm m (μ' m).marg₂ k
      simp_rw [hterm]
      exact finMin_add_const _ _) i
  have hzero_m : ∀ j, ∃ q₀ : Simplex (D j), ∀ k, δm j q₀ k = 0 := by
    classical
    intro j
    rcases hzero j with ⟨d₀, hd₀⟩
    refine ⟨pureStrat d₀, fun k => ?_⟩
    change ∑ d : D j, (pureStrat d₀).1 d * δ j d k = 0
    rw [Finset.sum_eq_single d₀]
    · simp [hd₀ k]
    · intro d _ hd; simp [hd]
    · intro h; exact absurd (Finset.mem_univ d₀) h
  have hburn_m : ∀ j q k, δm j q k ≤ 0 := fun j q k =>
    Finset.sum_nonpos fun d _ => mul_nonpos_of_nonneg_of_nonpos (q.2.1 d) (hburn j d k)
  unfold mixedCautiousRoseVal
  rw [hsurj, compactRoseVal_threat_resistant G.mixedCautiousGame (fun j => Simplex (D j)) δm hδm
    hzero_m hburn_m i]

/-- **Completion-Specific Threat-Resistance of Ex-Post Mixed Cone-ROSE (Correlated Mixtures!):**
arbitrary non-uniform completion-specific destructive buttons `δ i d j k ≤ 0` leave BOTH
`mixedConeRoseLower` AND `mixedConeRoseUpper` 100% invariant even with correlated mixtures! -/
theorem mixedConeRose_cone_threat_resistant (G : NPlayerConeGame n ℝ)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ (i : Fin n), D i → ∀ (j : Fin n), G.ι j → ℝ)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j k, δ i d₀ j k = 0)
    (hburn : ∀ i d j k, δ i d j k ≤ 0) (i : Fin n) :
    mixedConeRoseLower (G.addConePerturb D δ) i = mixedConeRoseLower G i ∧
    mixedConeRoseUpper (G.addConePerturb D δ) i = mixedConeRoseUpper G i := by
  have hpt : ∀ κ : ∀ j : Fin n, G.ι j,
      mixedRoseVal ((G.addConePerturb D δ).atCompletion κ) i =
        mixedRoseVal (G.atCompletion κ) i := fun κ => by
    have hcomp : (G.addConePerturb D δ).atCompletion κ =
        (G.atCompletion κ).addPerturb D (fun k d j => δ k d j (κ j)) := rfl
    rw [hcomp]
    exact mixedRoseVal_threat_resistant (G.atCompletion κ) D (fun k d j => δ k d j (κ j))
      (fun k => let ⟨d₀, hd₀⟩ := hzero k; ⟨d₀, fun j => hd₀ j (κ j)⟩)
      (fun k d j => hburn k d j (κ j)) i
  constructor
  · unfold mixedConeRoseLower; congr 1; funext κ; exact hpt κ
  · unfold mixedConeRoseUpper; congr 1; funext κ; exact hpt κ

/-- **Completion-Specific Money-Redundancy of Ex-Post Mixed Cone-ROSE:** -/
theorem mixedConeRose_money_redundant (G : NPlayerConeGame n ℝ)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ (i : Fin n), D i → ∀ (j : Fin n), G.ι j → ℝ)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j k, δ i d₀ j k = 0)
    (hbal : ∀ (κ : ∀ j : Fin n, G.ι j) (i : Fin n) (d : D i), ∑ j : Fin n, δ i d j (κ j) = 0)
    (hpay : ∀ i d j k, j ≠ i → 0 ≤ δ i d j k) (i : Fin n) :
    mixedConeRoseLower (G.addConePerturb D δ) i = mixedConeRoseLower G i ∧
    mixedConeRoseUpper (G.addConePerturb D δ) i = mixedConeRoseUpper G i := by
  have hpt : ∀ κ : ∀ j : Fin n, G.ι j,
      mixedRoseVal ((G.addConePerturb D δ).atCompletion κ) i =
        mixedRoseVal (G.atCompletion κ) i := fun κ => by
    have hcomp : (G.addConePerturb D δ).atCompletion κ =
        (G.atCompletion κ).addPerturb D (fun k d j => δ k d j (κ j)) := rfl
    rw [hcomp]
    exact mixedRoseVal_money_redundant (G.atCompletion κ) D (fun k d j => δ k d j (κ j))
      (fun k => let ⟨d₀, hd₀⟩ := hzero k; ⟨d₀, fun j => hd₀ j (κ j)⟩)
      (hbal κ) (fun k d j hne => hpay k d j (κ j) hne) i
  constructor
  · unfold mixedConeRoseLower; congr 1; funext κ; exact hpt κ
  · unfold mixedConeRoseUpper; congr 1; funext κ; exact hpt κ

/-- **Walley Superadditivity & Subadditivity on Parallel Games with Correlated Mixtures:** -/
theorem mixedConeRose_parallelAdd {ι : Fin n → Type*} [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (A₁ A₂ : Fin n → Type*) [∀ i, Fintype (A₁ i)] [∀ i, Nonempty (A₁ i)]
    [∀ i, Fintype (A₂ i)] [∀ i, Nonempty (A₂ i)]
    (U₁ : ∀ i : Fin n, ι i → (∀ j, A₁ j) → ℝ)
    (U₂ : ∀ i : Fin n, ι i → (∀ j, A₂ j) → ℝ) (i : Fin n) :
    let G : NPlayerConeGame n ℝ := ⟨A₁, ι, U₁⟩
    let H : NPlayerConeGame n ℝ := ⟨A₂, ι, U₂⟩
    let GH : NPlayerConeGame n ℝ := NPlayerConeGame.parallelAdd A₁ A₂ U₁ U₂
    mixedConeRoseLower G i + mixedConeRoseLower H i ≤ mixedConeRoseLower GH i ∧
    mixedConeRoseUpper GH i ≤ mixedConeRoseUpper G i + mixedConeRoseUpper H i := by
  intro G H GH
  have hat : ∀ κ : ∀ j : Fin n, ι j,
      GH.atCompletion κ = (G.atCompletion κ).parallelAdd (H.atCompletion κ) := fun _ => rfl
  constructor
  · unfold mixedConeRoseLower
    rw [le_finMin_iff]; intro κ
    rw [hat κ, mixedRoseVal_parallelAdd]
    exact add_le_add (finMin_le (fun κ' => mixedRoseVal (G.atCompletion κ') i) κ)
      (finMin_le (fun κ' => mixedRoseVal (H.atCompletion κ') i) κ)
  · unfold mixedConeRoseUpper
    rw [finMax_le_iff]; intro κ
    rw [hat κ, mixedRoseVal_parallelAdd]
    exact add_le_add (le_finMax (fun κ' => mixedRoseVal (G.atCompletion κ') i) κ)
      (le_finMax (fun κ' => mixedRoseVal (H.atCompletion κ') i) κ)

/-- **Exact Pareto Sum Sandwich, Mixed Maximin Floor, & Cone-Narrowing Monotonicity for Ex-Post
Mixed Cone-ROSE:** -/
theorem mixedConeRose_pareto_maximin_and_narrow (G : NPlayerConeGame n ℝ) (hn : 0 < n) (i : Fin n) :
    (∑ j : Fin n, mixedConeRoseLower G j ≤
      finMin (fun κ : ∀ j : Fin n, G.ι j =>
        finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, (G.atCompletion κ).U x j)) ∧
     finMax (fun κ : ∀ j : Fin n, G.ι j =>
        finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, (G.atCompletion κ).U x j)) ≤
      ∑ j : Fin n, mixedConeRoseUpper G j) ∧
    finMin (fun κ : ∀ j : Fin n, G.ι j => mixedMaximinVal (G.atCompletion κ) i) ≤
      mixedConeRoseLower G i := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [le_finMin_iff]; intro κ
    calc ∑ j : Fin n, mixedConeRoseLower G j
        ≤ ∑ j : Fin n, mixedRoseVal (G.atCompletion κ) j :=
          Finset.sum_le_sum fun j _ => finMin_le _ κ
      _ = finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, (G.atCompletion κ).U x j) :=
          mixedRoseVal_pareto (G.atCompletion κ) hn
  · rw [finMax_le_iff]; intro κ
    calc finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, (G.atCompletion κ).U x j)
        = ∑ j : Fin n, mixedRoseVal (G.atCompletion κ) j :=
          (mixedRoseVal_pareto (G.atCompletion κ) hn).symm
      _ ≤ ∑ j : Fin n, mixedConeRoseUpper G j :=
          Finset.sum_le_sum fun j _ => le_finMax (fun κ' => mixedRoseVal (G.atCompletion κ') j) κ
  · unfold mixedConeRoseLower
    rw [le_finMin_iff]; intro κ
    exact le_trans (finMin_le (fun κ' => mixedMaximinVal (G.atCompletion κ') i) κ)
      (mixedRoseVal_ge_mixedMaximin (G.atCompletion κ) i)

/-- **Cone-Clarification Monotonicity for Ex-Post Mixed Cone-ROSE:** -/
theorem mixedConeRose_narrow_cone (G : NPlayerConeGame n ℝ)
    (ι' : Fin n → Type*) [∀ i, Fintype (ι' i)] [∀ i, Nonempty (ι' i)]
    (f : ∀ i : Fin n, ι' i → G.ι i) (i : Fin n) :
    mixedConeRoseLower G i ≤ mixedConeRoseLower (G.reindexCones ι' f) i ∧
    mixedConeRoseUpper (G.reindexCones ι' f) i ≤ mixedConeRoseUpper G i := by
  constructor
  · unfold mixedConeRoseLower; rw [le_finMin_iff]; intro κ'
    exact finMin_le (fun κ => mixedRoseVal (G.atCompletion κ) i) (fun j => f j (κ' j))
  · unfold mixedConeRoseUpper; rw [finMax_le_iff]; intro κ'
    exact le_finMax (fun κ => mixedRoseVal (G.atCompletion κ) i) (fun j => f j (κ' j))

/-- **Three-Way Strict Hedging-Tax Hierarchy (`0 < 5 < 10`):**
On the exact 2-player incompatible-completions game (`U_A = 0`, `U_B 0 = (10, 0)`,
`U_B 1 = (0, 10)`):
1. Pure-action ex-ante cautious ROSE: `cautiousRoseVal G 1 = 0` (100% pure hedging paralysis!).
2. **Mixed-strategy ex-ante cautious ROSE: `mixedCautiousRoseVal G 1 = 5`** (50/50 mixing cuts
   the hedging tax in half: `0 < 5`!).
3. **Ex-post mixed completionwise ROSE: `mixedConeRoseLower G 1 = 10`** (strictly above mixed
   ex-ante `5 < 10`: incompatible completions leave an irreducible ex-ante vs. ex-post gap even
   with full randomization!). -/
theorem mixed_cautious_three_way_hedging_hierarchy :
    ∃ G : NPlayerConeGame.{0, 0, 0} 2 ℝ,
      cautiousRoseVal G 1 = 0 ∧
      mixedCautiousRoseVal G 1 = 5 ∧
      mixedConeRoseLower G 1 = 10 ∧
      cautiousRoseVal G 1 < mixedCautiousRoseVal G 1 ∧
      mixedCautiousRoseVal G 1 < mixedConeRoseLower G 1 := by
  let G : NPlayerConeGame.{0, 0, 0} 2 ℝ :=
    { A := fun _ => Bool
      ι := fun _ => Fin 2
      U := fun i k x =>
        if i = 0 then 0
        else if k = 0 then (if x 1 = true then 10 else 0) else (if x 1 = true then 0 else 10) }
  have hcaut0 : ∀ x, G.cautiousGame.U x 1 = 0 := fun x => by
    dsimp only [NPlayerConeGame.cautiousGame, G]
    apply le_antisymm
    · cases hb : (x 1 : Bool)
      · exact (finMin_le _ (0 : Fin 2)).trans (by simp)
      · exact (finMin_le _ (1 : Fin 2)).trans (by simp)
    · rw [le_finMin_iff]; intro k; fin_cases k <;> cases (x 1 : Bool) <;> norm_num
  have hPure : cautiousRoseVal G 1 = 0 := roseVal_nullPlayer G.cautiousGame 1 hcaut0
  have hMixedA0 : mixedCautiousRoseVal G 0 = 0 := by
    refine compactRoseVal_nullPlayer G.mixedCautiousGame 0 fun μ => ?_
    change finMin (fun _ : Fin 2 => ∑ x : ∀ j : Fin 2, Bool,
      (∏ j : Fin 2, (μ j).1 (x j)) * (0 : ℝ)) = 0
    simp [finMin_const]
  have hexp_B : ∀ (μ : ∀ j : Fin 2, Simplex (G.A j)) (k : Fin 2),
      (∑ x : ∀ j : Fin 2, G.A j, (∏ j : Fin 2, (μ j).1 (x j)) * G.U 1 k x) =
        if k = 0 then 10 * (μ 1).1 true else 10 * (μ 1).1 false := fun μ k => by
    have hcoord := sum_prod_simplex_coord μ 1
      (fun b : Bool => if k = 0 then (if b = true then (10 : ℝ) else 0)
        else (if b = true then 0 else 10))
    have hEq : (∑ x : ∀ j : Fin 2, G.A j, (∏ j : Fin 2, (μ j).1 (x j)) * G.U 1 k x) =
        ∑ b : Bool, (μ 1).1 b * (if k = 0 then (if b = true then (10 : ℝ) else 0)
          else (if b = true then 0 else 10)) := by
      simpa [G] using hcoord
    rw [hEq, Fintype.sum_bool]
    fin_cases k <;> simp <;> ring
  have hMixedB5 : mixedCautiousRoseVal G 1 = 5 := by
    have hpar := compactRoseVal_pareto G.mixedCautiousGame (by omega)
    rw [Fin.sum_univ_two, show compactRoseVal G.mixedCautiousGame 0 = 0 from hMixedA0, zero_add]
      at hpar
    change compactRoseVal G.mixedCautiousGame 1 = 5
    rw [hpar]
    have hU0 : ∀ μ, G.mixedCautiousGame.U μ 0 = 0 := fun μ => by
      change finMin (fun _ : Fin 2 => ∑ x : ∀ j : Fin 2, Bool,
        (∏ j : Fin 2, (μ j).1 (x j)) * (0 : ℝ)) = 0
      simp [finMin_const]
    have hcont : Continuous (fun μ : ∀ j : Fin 2, G.mixedCautiousGame.S j =>
        ∑ j : Fin 2, G.mixedCautiousGame.U μ j) :=
      continuous_finsetSum Finset.univ fun j _ => G.mixedCautiousGame.continuousU j
    apply le_antisymm
    · refine (cMax_le_iff hcont).mpr fun μ => ?_
      rw [Fin.sum_univ_two, hU0 μ, zero_add]
      change finMin (fun k : Fin 2 =>
        ∑ x : ∀ j : Fin 2, G.A j, (∏ j : Fin 2, (μ j).1 (x j)) * G.U 1 k x) ≤ 5
      simp_rw [hexp_B μ]
      have h0 : finMin (fun k : Fin 2 => if k = 0 then 10 * (μ 1).1 true else 10 * (μ 1).1 false) ≤
          10 * (μ 1).1 true := (finMin_le _ (0 : Fin 2)).trans (by simp)
      have h1 : finMin (fun k : Fin 2 => if k = 0 then 10 * (μ 1).1 true else 10 * (μ 1).1 false) ≤
          10 * (μ 1).1 false := (finMin_le _ (1 : Fin 2)).trans (by simp)
      have hsum := (μ 1).2.2
      rw [Fintype.sum_bool] at hsum
      linarith
    · let half : Simplex Bool :=
        ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩⟩
      let μ_half : ∀ j : Fin 2, G.mixedCautiousGame.S j := fun _ => half
      have hle := le_cMax hcont μ_half
      rw [Fin.sum_univ_two, hU0 μ_half, zero_add] at hle
      have hval : G.mixedCautiousGame.U μ_half 1 = 5 := by
        change finMin (fun k : Fin 2 =>
          ∑ x : ∀ j : Fin 2, G.A j, (∏ j : Fin 2, (μ_half j).1 (x j)) * G.U 1 k x) = 5
        simp_rw [hexp_B μ_half]
        have hconst : (fun k : Fin 2 =>
            if k = 0 then 10 * (μ_half 1).1 true else 10 * (μ_half 1).1 false) = fun _ => (5 : ℝ) :=
          funext fun k => by fin_cases k <;> norm_num [μ_half, half]
        rw [hconst, finMin_const]
      linarith
  have hExPost10 : mixedConeRoseLower G 1 = 10 := by
    have hcomp : ∀ κ : ∀ j : Fin 2, G.ι j, mixedRoseVal (G.atCompletion κ) 1 = 10 := fun κ => by
      have h0null : ∀ x, (G.atCompletion κ).U x 0 = 0 := fun _ => by
        simp [NPlayerConeGame.atCompletion, G]
      have hA0 : mixedRoseVal (G.atCompletion κ) 0 = 0 :=
        mixedRoseVal_nullPlayer (G.atCompletion κ) 0 h0null
      have hpar := mixedRoseVal_pareto (G.atCompletion κ) (by omega)
      rw [Fin.sum_univ_two, hA0, zero_add] at hpar
      rw [hpar]
      apply le_antisymm
      · rw [finMax_le_iff]; intro x
        rw [Fin.sum_univ_two, h0null x, zero_add]
        dsimp only [NPlayerConeGame.atCompletion, G]
        generalize (κ 1 : Fin 2) = k1
        fin_cases k1 <;> cases (x 1 : Bool) <;> norm_num
      · let x₀ : ∀ j : Fin 2, (G.atCompletion κ).A j := fun _ => decide ((κ 1 : Fin 2) = 0)
        have hle := le_finMax (fun x : ∀ j : Fin 2, (G.atCompletion κ).A j =>
          ∑ j : Fin 2, (G.atCompletion κ).U x j) x₀
        rw [Fin.sum_univ_two, h0null x₀, zero_add] at hle
        have hval : (G.atCompletion κ).U x₀ 1 = 10 := by
          dsimp only [NPlayerConeGame.atCompletion, G, x₀]
          generalize (κ 1 : Fin 2) = k1
          fin_cases k1 <;> simp
        linarith
    unfold mixedConeRoseLower
    simp_rw [hcomp]; exact finMin_const 10
  refine ⟨G, hPure, hMixedB5, hExPost10, ?_, ?_⟩ <;> linarith

/-- **Reverse Separation With Randomization (`mixedConeRoseLower < mixedCautiousRoseVal`):**
On the adversarial-completion externality game (`U_A = (10,0)`, `U_B 0 = (0,10)`, `U_B 1 = (0,0)`):
* `mixedCautiousRoseVal G 0 = 10` (Bob's cautious expected payoff is identically `0` on every
  mixed strategy profile!).
* `mixedConeRoseLower G 0 = 0` (at completion `κ_B = 0`, Bob guarantees `10` by playing `false`!).
Together with `mixed_cautious_three_way_hedging_hierarchy`, ex-ante mixed cautious ROSE and ex-post
mixed completionwise ROSE remain **strictly two-way incomparable** even with full randomization! -/
theorem mixedConeRoseLower_lt_mixedCautiousRose :
    ∃ G : NPlayerConeGame.{0, 0, 0} 2 ℝ,
      mixedConeRoseLower G 0 = 0 ∧
      mixedCautiousRoseVal G 0 = 10 ∧
      mixedConeRoseLower G 0 < mixedCautiousRoseVal G 0 := by
  let G : NPlayerConeGame.{0, 0, 0} 2 ℝ :=
    { A := fun _ => Bool
      ι := fun _ => Fin 2
      U := fun i k x =>
        if i = 0 then (if x 1 = true then 10 else 0)
        else if k = 0 then (if x 1 = true then 0 else 10) else 0 }
  have hUB_caut0 : ∀ μ, G.mixedCautiousGame.U μ 1 = 0 := fun μ => by
    change finMin (fun k : Fin 2 =>
      ∑ x : ∀ j : Fin 2, G.A j, (∏ j : Fin 2, (μ j).1 (x j)) * G.U 1 k x) = 0
    apply le_antisymm
    · refine (finMin_le _ (1 : Fin 2)).trans ?_
      simp [G]
    · rw [le_finMin_iff]; intro k
      refine Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun j _ => (μ j).2.1 _) ?_
      dsimp only [G]; split_ifs <;> norm_num
  have hMixedB0 : mixedCautiousRoseVal G 1 = 0 :=
    compactRoseVal_nullPlayer G.mixedCautiousGame 1 hUB_caut0
  have hMixedA10 : mixedCautiousRoseVal G 0 = 10 := by
    have hpar := compactRoseVal_pareto G.mixedCautiousGame (by omega)
    rw [Fin.sum_univ_two, show compactRoseVal G.mixedCautiousGame 1 = 0 from hMixedB0, add_zero]
      at hpar
    change compactRoseVal G.mixedCautiousGame 0 = 10
    rw [hpar]
    have hcont : Continuous (fun μ : ∀ j : Fin 2, G.mixedCautiousGame.S j =>
        ∑ j : Fin 2, G.mixedCautiousGame.U μ j) :=
      continuous_finsetSum Finset.univ fun j _ => G.mixedCautiousGame.continuousU j
    apply le_antisymm
    · refine (cMax_le_iff hcont).mpr fun μ => ?_
      rw [Fin.sum_univ_two, hUB_caut0 μ, add_zero]
      change finMin (fun k : Fin 2 =>
        ∑ x : ∀ j : Fin 2, G.A j, (∏ j : Fin 2, (μ j).1 (x j)) * G.U 0 k x) ≤ 10
      refine (finMin_le _ (0 : Fin 2)).trans ?_
      have hcoord := sum_prod_simplex_coord μ 1 (fun b : Bool => if b = true then (10 : ℝ) else 0)
      have hEq : (∑ x : ∀ j : Fin 2, G.A j, (∏ j : Fin 2, (μ j).1 (x j)) * G.U 0 0 x) =
          10 * (μ 1).1 true := by
        have h1 : (∑ x : ∀ j : Fin 2, G.A j, (∏ j : Fin 2, (μ j).1 (x j)) * G.U 0 0 x) =
            ∑ b : Bool, (μ 1).1 b * (if b = true then (10 : ℝ) else 0) := by simpa [G] using hcoord
        rw [h1, Fintype.sum_bool]; simp; ring
      rw [hEq]
      have hle1 : (μ 1).1 true ≤ 1 := by
        have hsum := (μ 1).2.2; rw [Fintype.sum_bool] at hsum; linarith [(μ 1).2.1 false]
      linarith
    · let μT : ∀ j : Fin 2, G.mixedCautiousGame.S j := fun _ => pureStrat true
      have hle := le_cMax hcont μT
      rw [Fin.sum_univ_two, hUB_caut0 μT, add_zero] at hle
      have hval : G.mixedCautiousGame.U μT 0 = 10 := by
        change finMin (fun k : Fin 2 =>
          ∑ x : ∀ j : Fin 2, G.A j, (∏ j : Fin 2, (μT j).1 (x j)) * G.U 0 k x) = 10
        have hconst : (fun k : Fin 2 =>
            ∑ x : ∀ j : Fin 2, G.A j, (∏ j : Fin 2, (μT j).1 (x j)) * G.U 0 k x) =
            fun _ => (10 : ℝ) := funext fun k => by
          have hcoord := sum_prod_simplex_coord μT 1
            (fun b : Bool => if b = true then (10 : ℝ) else 0)
          have h1 : (∑ x : ∀ j : Fin 2, G.A j, (∏ j : Fin 2, (μT j).1 (x j)) * G.U 0 k x) =
              ∑ b : Bool, (μT 1).1 b * (if b = true then (10 : ℝ) else 0) := by
            simpa [G] using hcoord
          rw [h1, Fintype.sum_bool]
          simp [μT, pureStrat_apply]
        rw [hconst, finMin_const]
      linarith
  have hExPost0 : mixedConeRoseLower G 0 = 0 := by
    let κ₀ : ∀ j : Fin 2, G.ι j := fun _ => 0
    have hA_nn : ∀ κ : ∀ j : Fin 2, G.ι j, 0 ≤ mixedRoseVal (G.atCompletion κ) 0 := fun κ => by
      refine le_trans ?_ (mixedRoseVal_ge_mixedMaximin (G.atCompletion κ) 0)
      refine le_trans ?_ (pureMaximin_le_mixedMaximin (G.atCompletion κ) 0)
      unfold maximinVal
      refine le_trans ?_ (le_finMax _ (true : (G.atCompletion κ).A 0))
      rw [le_finMin_iff]; intro x
      dsimp only [NPlayerConeGame.atCompletion, G]
      split_ifs <;> norm_num
    have hκ₀_0 : mixedRoseVal (G.atCompletion κ₀) 0 = 0 := by
      have hpar := mixedRoseVal_pareto (G.atCompletion κ₀) (by omega)
      rw [Fin.sum_univ_two] at hpar
      have hsum_le : finMax (fun x : ∀ j : Fin 2, (G.atCompletion κ₀).A j =>
          ∑ j : Fin 2, (G.atCompletion κ₀).U x j) ≤ 10 := by
        rw [finMax_le_iff]; intro x
        rw [Fin.sum_univ_two]
        dsimp only [NPlayerConeGame.atCompletion, G, κ₀]
        cases (x 1 : Bool) <;> norm_num
      have hB_ge : 10 ≤ mixedRoseVal (G.atCompletion κ₀) 1 := by
        refine le_trans ?_ (mixedRoseVal_ge_mixedMaximin (G.atCompletion κ₀) 1)
        refine le_trans ?_ (pureMaximin_le_mixedMaximin (G.atCompletion κ₀) 1)
        unfold maximinVal
        refine le_trans ?_ (le_finMax _ (false : (G.atCompletion κ₀).A 1))
        rw [le_finMin_iff]; intro x
        dsimp only [NPlayerConeGame.atCompletion, G, κ₀]
        simp [Function.update]
      linarith [hA_nn κ₀]
    apply le_antisymm
    · rw [← hκ₀_0]; exact finMin_le _ κ₀
    · exact le_finMin_iff.mpr hA_nn
  exact ⟨G, hExPost0, hMixedA10, by rw [hExPost0, hMixedA10]; norm_num⟩

end MixedConeROSE

end Rati.Values
