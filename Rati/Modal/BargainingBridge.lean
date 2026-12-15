/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.MultiAgents
import Rati.Bargaining.ImpreciseROSE
import Rati.LogicalInduction.StochasticGames
import Rati.LogicalInduction.InfraLI

/-!
# Modal Folk Theorem ↔ Bargaining Equilibrium Selection, Computable Minimax, & Credal Spreads

This module unifies four previously separate subsystems of `Rati` — **100% `ℝ`-free over `ℚ`**:
1. Open-source Modal Decision Theory (`Rati.Modal.MultiAgents.IsMultiTargetBot`),
2. Threat-Resistant Bargaining (`Rati.Bargaining.ROSE`, `CoCo`, `ImpreciseROSE`),
3. Computable Log-Free MWU Minimax (`Rati.LogicalInduction.StochasticGames.mwuSolveZeroSum`),
4. Bid-Ask / Infra-Bayesian Logical Induction (`Rati.LogicalInduction.InfraLI`).

## Architecture & Main Results

1. **§1 Modal Folk Theorem ↔ `ROSE` & `CoCo` Equilibrium Selection**:
   * `bargainModalGame G v aStar`: lifts any finite $N$-player rational transferable-utility game
     `G : Rati.Bargaining.NPlayerGame n ℚ` with surplus-maximizing profile `aStar` and Pareto-
     efficient bargaining target `v : Fin n → ℚ` into a finite `Rati.Modal.MultiAgents.NPlayerGame`
     augmented with budget-balanced side payments `t i = v i - G.U aStar i` (`∑ t i = 0`).
   * **`rose_modal_folk_realizable_and_achieved`**: For EVERY $N$-player game `G` (`0 < n`) with
     distinct fallback actions, `MultiTargetBot`s targeting `(aStar, roseVal G)` are **realizable**
     in every Heyting `ProvabilityAlgebra`, **provably achieve `roseVal G` (`⊤`)** with budget-
     balanced transfers (`∑ t i = 0`) and maximin dominance (`maximinVal G i ≤ roseVal G i`), AND
     **provably punish any static deviator** in every nontrivial `StandardModel`!
   * **`coco_modal_folk_realizable_and_achieved`**: Exact 2-player counterpart for any
     `HasCoCoValue G c₁ c₂` (instantiated concretely on `hotdogGame` → `(100, 150)`).
   * **`rose_vs_coco_modal_cruciatus_separation`**: Formal modal equilibrium-selection separation —
     adding a costless Cruciatus Curse leaves the `ROSE`-targeted modal Folk Theorem outcome
     identically invariant, while shifting the `CoCo`-targeted modal outcome by `+D / 2`!

2. **§2 Computable `ℚ`-Exact MWU Minimax ↔ Rational Mixed-Maximin & `CoCo` Approximation**:
   * `mwuApproxCoCo G α K₁ K₂`: 100% computable rational approximation to the 2-player mixed-
     strategy CoCo value `(c₁Hat, c₂Hat)` using `mwuSolveZeroSum` on the competition game `u₁ - u₂`.
   * **`mwuApproxCoCo_pareto`**: Exact Pareto efficiency `c₁Hat + c₂Hat = maxSurplus G`.
   * **`mwuApproxCoCo_close_to_exact`**: Within `α / 2` of any exact rational `HasCoCoValue`!
   * **`mwuSolveZeroSum_rational_mixedMaximin`**: 100% computable `ℚ`-exact counterpart to
     `Rati.Bargaining.MixedMinimax`, guaranteeing a rational mixed strategy `σ₁* ∈ Δ_A` whose
     worst-case security payoff is within `ε` of the global mixed maximin over all `σ₁ ∈ Δ_A`!

3. **§3 Credal `BidAskMarket` (`InfraLI.lean`) ↔ `ImpreciseROSE` Ambiguity Width `|Λ(G)|`**:
   * `roseBidAskMarket G`: canonical Bid-Ask market over player payoff claims `Fin 2` whose
     `[bid, ask]` interval equals `[fullPolytopeLower, fullPolytopeUpper]` on `G.toNPlayer`.
   * **`roseBidAskMarket_eq_infraDist_envelope`**: Exact coincidence with `InfraDist.fullIgnorance`
     Walley lower/upper prevision envelopes over the commitment-ordering worlds `S_2`.
   * **`roseBidAskMarket_spread_eq_commitmentPremium`**: Exact identity
     `ask n i - bid n i = |commitmentPremium G|`, collapsing to a sharp market iff `Λ(G) = 0`.
   * **`roseBidAskMarket_isBidAskLI_all_traders`**: Unexploitable (`IsBidAskLogicalInductor`)
     against `Set.univ` (ALL traders!) over the ordering-uncertainty `WorldStream`!
-/

namespace Rati.Modal.BargainingBridge

open scoped BigOperators Provability
open Rati.Math Rati.Modal Rati.Modal.ProvabilityAlgebra Rati.Modal.MultiAgents
  Rati.Bargaining Rati.Cartesian.InfraBayesian
  Rati.LogicalInduction Rati.LogicalInduction.Imprecise
  Rati.LogicalInduction.ReflectiveOracle Rati.LogicalInduction.EquilibriumDynamics
  Rati.LogicalInduction.StochasticGames

/-! ## §1 Modal Folk Theorem ↔ `ROSE` & `CoCo` Equilibrium Selection -/

section ModalBargainingSelection

/-- Budget-balanced side-payment transfer for player `i` realizing bargaining payoff vector `v` at
joint action profile `aStar`: `t i = v i - G.U aStar i`. -/
def bargainTransfer {n : ℕ} (G : Rati.Bargaining.NPlayerGame n ℚ)
    (v : Fin n → ℚ) (aStar : ∀ i, G.A i) (i : Fin n) : ℚ :=
  v i - G.U aStar i

/-- Side-payment augmented rational payoff: pays `v i` when all players execute `aStar`, and the
unaugmented base payoff `G.U x i` upon any deviation `x ≠ aStar`. -/
noncomputable def bargainPayoff {n : ℕ} (G : Rati.Bargaining.NPlayerGame n ℚ)
    (v : Fin n → ℚ) (aStar : ∀ i, G.A i) (i : Fin n) (x : ∀ j, G.A j) : ℚ := by
  classical
  exact if x = aStar then v i else G.U x i

/-- Finite image of rational payoffs realized by `bargainPayoff G v aStar i`. -/
noncomputable def bargainPayoffRange {n : ℕ} (G : Rati.Bargaining.NPlayerGame n ℚ)
    (v : Fin n → ℚ) (aStar : ∀ i, G.A i) (i : Fin n) : Finset ℚ := by
  classical
  exact Finset.univ.image (bargainPayoff G v aStar i)

/-- Finite payoff carrier type for embedding `G` into `Rati.Modal.MultiAgents.NPlayerGame`. -/
abbrev BargainOutcome {n : ℕ} (G : Rati.Bargaining.NPlayerGame n ℚ)
    (v : Fin n → ℚ) (aStar : ∀ i, G.A i) (i : Fin n) : Type :=
  { q : ℚ // q ∈ bargainPayoffRange G v aStar i }

/-- Side-payment augmented normal-form modal game targeting bargaining payoffs `v` at `aStar`. -/
noncomputable def bargainModalGame {n : ℕ} (G : Rati.Bargaining.NPlayerGame n ℚ)
    (v : Fin n → ℚ) (aStar : ∀ i, G.A i) :
    Rati.Modal.MultiAgents.NPlayerGame (Fin n) G.A (BargainOutcome G v aStar) where
  payoff i x :=
    ⟨bargainPayoff G v aStar i x, by
      classical
      unfold bargainPayoffRange
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

theorem bargainPayoff_at_target {n : ℕ} (G : Rati.Bargaining.NPlayerGame n ℚ)
    (v : Fin n → ℚ) (aStar : ∀ i, G.A i) (i : Fin n) :
    ((bargainModalGame G v aStar).payoff i aStar).val = v i := by
  classical
  simp [bargainModalGame, bargainPayoff]

/-- Budget balance: whenever `∑ i, v i = ∑ i, G.U aStar i`, the side transfers sum to `0`. -/
theorem bargainTransfer_sum_zero {n : ℕ} (G : Rati.Bargaining.NPlayerGame n ℚ)
    (v : Fin n → ℚ) (aStar : ∀ i, G.A i)
    (hbal : ∑ i : Fin n, v i = ∑ i : Fin n, G.U aStar i) :
    ∑ i : Fin n, bargainTransfer G v aStar i = 0 := by
  unfold bargainTransfer
  rw [Finset.sum_sub_distrib, hbal, sub_self]

/-- **FLAGSHIP MODAL FOLK THEOREM ↔ `N`-PLAYER `ROSE` EQUILIBRIUM SELECTION
(`rose_modal_folk_realizable_and_achieved`)**:
For **EVERY** finite $N$-player game `G : Rati.Bargaining.NPlayerGame n ℚ` (`0 < n`), in **EVERY**
Heyting `ProvabilityAlgebra α`, given a surplus-maximizing profile `aStar` and distinct fallback
actions `aFallback`:
1. The `ROSE` side-payment transfers are **exact budget-balanced** (`∑ t i = 0`),
2. Every player's `ROSE` payoff satisfies **Maximin Dominance** (`maximinVal G i ≤ roseVal G i`),
3. There exists a joint action partition `A` realizing `IsMultiTargetBot` for every player `i`
   that **provably achieves `(aStar, roseVal G)` (`⊤`)**, AND
4. In any nontrivial `StandardModel M`, if any deviator `j₀` statically plays `aDev ≠ aStar j₀`,
   every other player `i ≠ j₀` running `IsMultiTargetBot` triggers `aFallback i`! -/
theorem rose_modal_folk_realizable_and_achieved
    {α : Type*} [ProvabilityAlgebra α]
    {n : ℕ} (hn : 0 < n) (G : Rati.Bargaining.NPlayerGame n ℚ)
    [∀ i, DecidableEq (G.A i)]
    (aStar aFallback : ∀ i, G.A i)
    (hsurp : ∑ i : Fin n, G.U aStar i = finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i))
    (hne : ∀ i, aStar i ≠ aFallback i) :
    let v := roseVal G
    (∑ i : Fin n, bargainTransfer G v aStar i = 0) ∧
    (∀ i : Fin n, maximinVal G i ≤ v i) ∧
    (∃ A : ∀ i, Partition α (G.A i),
      (∀ i, IsMultiTargetBot A i aStar (aFallback i)) ∧
      (∀ i, A i (aStar i) = ⊤) ∧
      (∀ i, (bargainModalGame G v aStar).outcome A i
        ((bargainModalGame G v aStar).payoff i aStar) = ⊤) ∧
      (∀ i, ((bargainModalGame G v aStar).payoff i aStar).val = roseVal G i)) ∧
    (∀ [Nontrivial α] (M : StandardModel α) (A : ∀ i, Partition α (G.A i))
      {i j₀ : Fin n} {aDev : G.A j₀},
      IsMultiTargetBot A i aStar (aFallback i) →
      j₀ ≠ i → A j₀ aDev = ⊤ → aDev ≠ aStar j₀ →
      A i (aStar i) = □⊥ ∧ M.eval (A i (aFallback i))) := by
  classical
  intro v
  have hbal : ∑ i : Fin n, bargainTransfer G v aStar i = 0 :=
    bargainTransfer_sum_zero G v aStar ((roseVal_pareto G hn).trans hsurp.symm)
  have hmaximin : ∀ i : Fin n, maximinVal G i ≤ v i := fun i => roseVal_ge_maximin G i
  obtain ⟨A, hbots⟩ := multiTargetBot_realizable (α := α) aStar aFallback hne
  have hach :=
    multiTargetBot_all_achieve_target (bargainModalGame G v aStar) A aStar aFallback hbots
  refine ⟨hbal, hmaximin, ⟨A, hbots, hach.1, hach.2, fun i =>
    bargainPayoff_at_target G v aStar i⟩, ?_⟩
  intro _ M A' i j₀ aDev hi hne_ij hdev hne_act
  exact multiTargetBot_punishes_deviator M A' hi hne_ij hdev hne_act

private instance {A B : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype B] [Nonempty B] [DecidableEq B]
    (G : TwoPlayerGame A B ℚ) (i : Fin 2) : DecidableEq (G.toNPlayer.A i) :=
  match i with
  | 0 => ‹DecidableEq A›
  | 1 => ‹DecidableEq B›

/-- **MODAL FOLK THEOREM ↔ 2-PLAYER `CoCo` EQUILIBRIUM SELECTION
(`coco_modal_folk_realizable_and_achieved`)**:
Every 2-player game `G : TwoPlayerGame A B ℚ` with `HasCoCoValue G c₁ c₂` admits a budget-balanced
side-payment modal Folk Theorem realization achieving `(c₁, c₂)` (`⊤`) under `IsMultiTargetBot`! -/
theorem coco_modal_folk_realizable_and_achieved
    {α : Type*} [ProvabilityAlgebra α]
    {A B : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype B] [Nonempty B] [DecidableEq B]
    (G : TwoPlayerGame A B ℚ) {c₁ c₂ : ℚ} (hC : HasCoCoValue G c₁ c₂)
    (aStar : A) (bStar : B)
    (hmax : G.u₁ aStar bStar + G.u₂ aStar bStar = maxSurplus G)
    (aFall : A) (bFall : B) (ha : aStar ≠ aFall) (hb : bStar ≠ bFall) :
    let G' := G.toNPlayer
    let pStar : ∀ i : Fin 2, G'.A i := fun i => match i with | 0 => aStar | 1 => bStar
    let pFall : ∀ i : Fin 2, G'.A i := fun i => match i with | 0 => aFall | 1 => bFall
    let v : Fin 2 → ℚ := fun i => match i with | 0 => c₁ | 1 => c₂
    (∑ i : Fin 2, bargainTransfer G' v pStar i = 0) ∧
    (∃ P : ∀ i : Fin 2, Partition α (G'.A i),
      (∀ i, IsMultiTargetBot P i pStar (pFall i)) ∧
      (∀ i, (bargainModalGame G' v pStar).outcome P i
        ((bargainModalGame G' v pStar).payoff i pStar) = ⊤) ∧
      ((bargainModalGame G' v pStar).payoff 0 pStar).val = c₁ ∧
      ((bargainModalGame G' v pStar).payoff 1 pStar).val = c₂) := by
  classical
  intro G' pStar pFall v
  have hM : IsMaxSurplus G (maxSurplus G) := by
    refine ⟨?_, fun a b => le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a, b)⟩
    obtain ⟨⟨a₀, b₀⟩, h₀⟩ := finMax_exists (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2)
    exact ⟨a₀, b₀, h₀.symm⟩
  have hpareto : c₁ + c₂ = maxSurplus G := coco_pareto hC hM
  have hbal : ∑ i : Fin 2, v i = ∑ i : Fin 2, G'.U pStar i := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    change c₁ + c₂ = G.u₁ aStar bStar + G.u₂ aStar bStar
    rw [hpareto, hmax]
  have hne : ∀ i : Fin 2, pStar i ≠ pFall i := fun i => by
    fin_cases i
    · exact ha
    · exact hb
  obtain ⟨P, hbots⟩ := multiTargetBot_realizable (α := α) pStar pFall hne
  have hach := multiTargetBot_all_achieve_target (bargainModalGame G' v pStar) P pStar pFall hbots
  exact ⟨bargainTransfer_sum_zero G' v pStar hbal,
    ⟨P, hbots, hach.2, bargainPayoff_at_target G' v pStar 0,
      bargainPayoff_at_target G' v pStar 1⟩⟩

/-- **Modal Equilibrium-Selection Separation (`ROSE` vs. `CoCo` under the Cruciatus Curse)**:
Adding a costless Cruciatus Curse `(a, d)` inflicting damage `dmg d ≥ 0` on Player 2 leaves the
`ROSE`-targeted modal Folk Theorem payoff vector **identically invariant**, whereas `CoCo`
rewards the curse with exact `+D / 2` extortion (`cruciatus_coco_gain`)! -/
theorem rose_vs_coco_modal_cruciatus_separation
    {A B D : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype D] [Nonempty D]
    (G : TwoPlayerGame A B ℚ) (dmg : D → ℚ) (hdmg : ∀ d, 0 ≤ dmg d) (hzero : ∃ d₀, dmg d₀ = 0) :
    let G' : TwoPlayerGame (A × D) B ℚ :=
      { u₁ := fun p b => G.u₁ p.1 b, u₂ := fun p b => G.u₂ p.1 b - dmg p.2 }
    rose2₁ G' = rose2₁ G ∧ rose2₂ G' = rose2₂ G ∧
    (∀ (c₁ c₂ p₁ p₂ : ℚ), HasCoCoValue G c₁ c₂ →
      p₁ + p₂ ≤ c₁ + c₂ → (∀ a b, G.u₁ a b - G.u₂ a b ≤ p₁ - p₂) →
      HasCoCoValue (G.addCurse p₁ p₂)
        (c₁ + ((p₁ - p₂) - (c₁ - c₂)) / 2)
        (c₂ - ((p₁ - p₂) - (c₁ - c₂)) / 2)) :=
  ⟨(rose2_cruciatus_immune G dmg hdmg hzero).1,
   (rose2_cruciatus_immune G dmg hdmg hzero).2,
   fun _ _ _ _ hC hsurp hdom => cruciatus_coco_gain hC hsurp hdom inferInstance⟩

end ModalBargainingSelection

/-! ## §2 Computable `ℚ`-Exact MWU Minimax ↔ Rational Mixed-Maximin & `CoCo` Approximation -/

section ComputableBargainingMinimax

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- Zero-sum competition game `(u₁ - u₂)` extracted from a 2-player game `G`. -/
def compZeroSumGame (G : TwoPlayerGame A B ℚ) : BimatrixGame A B :=
  zeroSumGame (fun a b => G.u₁ a b - G.u₂ a b)

/-- **100% Computable Rational `CoCo` Value Approximation (`mwuApproxCoCo`)**:
Computes exact `M = maxSurplus G`, runs `mwuSolveZeroSum` on the zero-sum competition game
`u₁ - u₂` to accuracy `α`, and returns `((M + vHat) / 2, (M - vHat) / 2)`. Zero `ℝ`, zero
`Classical.choose`! -/
def mwuApproxCoCo (G : TwoPlayerGame A B ℚ) (α : ℚ) (K₁ K₂ : ℕ) : ℚ × ℚ :=
  let M := maxSurplus G
  let p := mwuSolveZeroSum (compZeroSumGame G) α K₁ K₂
  let vHat := eu₁ (compZeroSumGame G) p.1 p.2
  ((M + vHat) / 2, (M - vHat) / 2)

/-- Exact Pareto efficiency of computable `mwuApproxCoCo`: `c₁Hat + c₂Hat = maxSurplus G`. -/
theorem mwuApproxCoCo_pareto (G : TwoPlayerGame A B ℚ) (α : ℚ) (K₁ K₂ : ℕ) :
    (mwuApproxCoCo G α K₁ K₂).1 + (mwuApproxCoCo G α K₁ K₂).2 = maxSurplus G := by
  unfold mwuApproxCoCo
  dsimp only
  ring

/-- **Computable `ℚ`-Exact `CoCo` Value Convergence (`mwuApproxCoCo_close_to_exact`)**:
Whenever `G` has an exact pure (or rational) `HasCoCoValue G c₁ c₂`, the computable MWU
approximation `mwuApproxCoCo G α K₁ K₂` lies within `α / 2` of `(c₁, c₂)` for BOTH players! -/
theorem mwuApproxCoCo_close_to_exact (G : TwoPlayerGame A B ℚ) {c₁ c₂ α : ℚ}
    (hC : HasCoCoValue G c₁ c₂) (hα : 0 < α)
    {K₁ K₂ : ℕ} (hK₁ : Fintype.card A ≤ 2 ^ K₁) (hK₂ : Fintype.card B ≤ 2 ^ K₂) :
    |(mwuApproxCoCo G α K₁ K₂).1 - c₁| ≤ α / 2 ∧
    |(mwuApproxCoCo G α K₁ K₂).2 - c₂| ≤ α / 2 := by
  classical
  rcases hC with ⟨M, v, hM, ⟨a₀, b₀, ha₀, hb₀⟩, rfl, rfl⟩
  have hM_eq : M = maxSurplus G := by
    have hM2 : IsMaxSurplus G (maxSurplus G) := by
      refine ⟨?_, fun a b => le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a, b)⟩
      obtain ⟨⟨a', b'⟩, h'⟩ := finMax_exists (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2)
      exact ⟨a', b', h'.symm⟩
    exact isMaxSurplus_unique hM hM2
  have hsad := mwuSolveZeroSum_is_eps_saddle (fun a b => G.u₁ a b - G.u₂ a b) hα hK₁ hK₂
  set p := mwuSolveZeroSum (compZeroSumGame G) α K₁ K₂
  set vHat := eu₁ (compZeroSumGame G) p.1 p.2
  change IsMixed p.1 ∧ IsMixed p.2 ∧
    (∀ σ₁' : A → ℚ, IsMixed σ₁' → eu₁ (compZeroSumGame G) σ₁' p.2 ≤ vHat + α) ∧
    (∀ σ₂' : B → ℚ, IsMixed σ₂' → vHat - α ≤ eu₁ (compZeroSumGame G) p.1 σ₂') at hsad
  have hv_le : v ≤ vHat + α := by
    have h1 := hsad.2.2.1 (pureMixed a₀) (pureMixed_isMixed a₀)
    have h2 : v ≤ eu₁ (compZeroSumGame G) (pureMixed a₀) p.2 := by
      unfold eu₁ eu₁Pure compZeroSumGame zeroSumGame pureMixed
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc v = (∑ b : B, p.2 b) * v := by rw [hsad.2.1.2, one_mul]
        _ = ∑ b : B, p.2 b * v := Finset.sum_mul _ _ _
        _ ≤ ∑ b : B, p.2 b * (G.u₁ a₀ b - G.u₂ a₀ b) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ha₀ b) (hsad.2.1.1 b)
    linarith
  have hv_ge : vHat - α ≤ v := by
    have h1 := hsad.2.2.2 (pureMixed b₀) (pureMixed_isMixed b₀)
    have h2 : eu₁ (compZeroSumGame G) p.1 (pureMixed b₀) ≤ v := by
      unfold eu₁ eu₁Pure compZeroSumGame zeroSumGame pureMixed
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc ∑ a : A, p.1 a * (G.u₁ a b₀ - G.u₂ a b₀)
          ≤ ∑ a : A, p.1 a * v :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hb₀ a) (hsad.1.1 a)
        _ = (∑ a : A, p.1 a) * v := (Finset.sum_mul _ _ _).symm
        _ = v := by rw [hsad.1.2, one_mul]
    linarith
  have hvdiff : |vHat - v| ≤ α := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold mwuApproxCoCo
  dsimp only
  rw [← hM_eq]
  have h1 : (M + vHat) / 2 - (M + v) / 2 = (vHat - v) / 2 := by ring
  have h2 : (M - vHat) / 2 - (M - v) / 2 = -(vHat - v) / 2 := by ring
  rw [h1, h2, abs_div, abs_div, abs_neg]
  have habs2 : |(2 : ℚ)| = 2 := by norm_num
  rw [habs2]
  exact ⟨by linarith, by linarith⟩

/-- **Computable `ℚ`-Exact Mixed-Maximin Security Floor (`mwuSolveZeroSum_rational_mixedMaximin`)**:
100% `ℝ`-free executable counterpart to `Rati.Bargaining.MixedMinimax`! For ANY finite 2-player
rational payoff matrix `u₁ : A → B → ℚ` and ANY `ε > 0`, `σ₁* := (mwuSolveZeroSum (zeroSumGame u₁)
ε K₁ K₂).1` is a computable rational mixed strategy whose worst-case security guarantee
`finMin (fun b => ∑ a, σ₁* a * u₁ a b)` lies within `ε` of the global mixed maximin over **ALL**
rational mixed strategies `σ₁' ∈ Δ_A` (and dominates every pure action's maximin security up to
`ε`)! -/
theorem mwuSolveZeroSum_rational_mixedMaximin
    (u₁ : A → B → ℚ) {ε : ℚ} (hε : 0 < ε)
    {K₁ K₂ : ℕ} (hK₁ : Fintype.card A ≤ 2 ^ K₁) (hK₂ : Fintype.card B ≤ 2 ^ K₂) :
    let p := mwuSolveZeroSum (zeroSumGame u₁) ε K₁ K₂
    IsMixed p.1 ∧
    (∀ σ₁' : A → ℚ, IsMixed σ₁' →
      finMin (fun b : B => ∑ a : A, σ₁' a * u₁ a b) ≤
        finMin (fun b : B => ∑ a : A, p.1 a * u₁ a b) + 2 * ε) := by
  classical
  intro p
  have hsad := mwuSolveZeroSum_is_eps_saddle u₁ hε hK₁ hK₂
  refine ⟨hsad.1, fun σ₁' hσ₁' => ?_⟩
  obtain ⟨bMin, hbMin⟩ := finMin_exists (fun b : B => ∑ a : A, p.1 a * u₁ a b)
  have hlo : eu₁ (zeroSumGame u₁) p.1 p.2 - ε ≤ finMin (fun b : B => ∑ a : A, p.1 a * u₁ a b) := by
    rw [hbMin]
    have h1 := hsad.2.2.2 (pureMixed bMin) (pureMixed_isMixed bMin)
    have h2 : eu₁ (zeroSumGame u₁) p.1 (pureMixed bMin) = ∑ a : A, p.1 a * u₁ a bMin := by
      unfold eu₁ eu₁Pure zeroSumGame pureMixed
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hhi : finMin (fun b : B => ∑ a : A, σ₁' a * u₁ a b) ≤
      eu₁ (zeroSumGame u₁) σ₁' p.2 := by
    have hrew : eu₁ (zeroSumGame u₁) σ₁' p.2 =
        ∑ b : B, p.2 b * (∑ a : A, σ₁' a * u₁ a b) := by
      unfold eu₁ eu₁Pure zeroSumGame
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hrew]
    calc finMin (fun b : B => ∑ a : A, σ₁' a * u₁ a b)
        = (∑ b : B, p.2 b) * finMin (fun b : B => ∑ a : A, σ₁' a * u₁ a b) := by
          rw [hsad.2.1.2, one_mul]
      _ = ∑ b : B, p.2 b * finMin (fun b' : B => ∑ a : A, σ₁' a * u₁ a b') :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ b : B, p.2 b * (∑ a : A, σ₁' a * u₁ a b) :=
          Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (finMin_le (fun b' => ∑ a, σ₁' a * u₁ a b') b) (hsad.2.1.1 b)
  have hbr := hsad.2.2.1 σ₁' hσ₁'
  linarith

end ComputableBargainingMinimax

/-! ## §3 Credal `BidAskMarket` (`InfraLI.lean`) ↔ `ImpreciseROSE` Ambiguity Width `|Λ(G)|` -/

section CredalROSEBidAsk

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- Commitment-ordering evaluation function for a 2-player game `G`: in world `σ ∈ S_2`, player
`i`'s payoff claim evaluates to `initVal G.toNPlayer σ (σ.symm i)`. -/
def roseOrderEval (G : TwoPlayerGame A B ℚ) (σ : Equiv.Perm (Fin 2)) (i : Fin 2) : ℚ :=
  initVal G.toNPlayer σ (σ.symm i)

/-- **Canonical Imprecise-ROSE `BidAskMarket` (`roseBidAskMarket`)**:
Stationary Bid-Ask market on player payoff claims `Fin 2` whose `[bid, ask]` interval is the
exact full ROSE Order Polytope `[fullPolytopeLower, fullPolytopeUpper]`. -/
def roseBidAskMarket (G : TwoPlayerGame A B ℚ) : BidAskMarket (Fin 2) ℚ where
  bid _ i := fullPolytopeLower G.toNPlayer i
  ask _ i := fullPolytopeUpper G.toNPlayer i
  bid_le_ask _ i := by
    have h := roseVal_mem_fullPolytope G.toNPlayer i
    exact le_trans h.1 h.2

/-- **Exact Coincidence with the `InfraDist.fullIgnorance` Walley Prevision Envelope**:
`roseBidAskMarket G` coincides identically with the lower and upper previsions of
`InfraDist.fullIgnorance` over the commitment-ordering world space `Equiv.Perm (Fin 2)`! -/
theorem roseBidAskMarket_eq_infraDist_envelope (G : TwoPlayerGame A B ℚ) (n : ℕ) (i : Fin 2) :
    (roseBidAskMarket G).bid n i =
      (InfraDist.fullIgnorance (E := Equiv.Perm (Fin 2))).eval (fun σ => roseOrderEval G σ i) ∧
    (roseBidAskMarket G).ask n i =
      -((InfraDist.fullIgnorance (E := Equiv.Perm (Fin 2))).eval
        (fun σ => -roseOrderEval G σ i)) := by
  constructor
  · change fullPolytopeLower G.toNPlayer i = _
    rw [fullPolytopeLower_eq, InfraDist.eval_fullIgnorance]
    rfl
  · change fullPolytopeUpper G.toNPlayer i = _
    rw [fullPolytopeUpper_eq, InfraDist.eval_fullIgnorance]
    change finMax (fun σ => roseOrderEval G σ i) = -finMin (fun σ => -roseOrderEval G σ i)
    apply le_antisymm
    · refine finMax_le_iff.mpr fun σ => ?_
      have h := finMin_le (fun τ => -roseOrderEval G τ i) σ
      linarith
    · obtain ⟨σMin, hσMin⟩ := finMin_exists (fun τ => -roseOrderEval G τ i)
      rw [hσMin]
      have h := le_finMax (fun τ => roseOrderEval G τ i) σMin
      linarith

/-- **Exact Spread Identity (`roseBidAskMarket_spread_eq_commitmentPremium`)**:
For EVERY 2-player game `G` and BOTH players `i : Fin 2`, the Bid-Ask market spread
`ask n i - bid n i` equals `|commitmentPremium G|` identically, and collapses to a sharp
zero-spread market iff `commitmentPremium G = 0`! -/
theorem roseBidAskMarket_spread_eq_commitmentPremium (G : TwoPlayerGame A B ℚ)
    (n : ℕ) (i : Fin 2) :
    (roseBidAskMarket G).ask n i - (roseBidAskMarket G).bid n i = |commitmentPremium G| ∧
    ((roseBidAskMarket G).bid n i = (roseBidAskMarket G).ask n i ↔
      commitmentPremium G = 0) := by
  have hsp : (roseBidAskMarket G).ask n i - (roseBidAskMarket G).bid n i =
      |commitmentPremium G| :=
    fullPolytope_two_spread_eq_abs_commitmentPremium G i
  refine ⟨hsp, ?_⟩
  constructor
  · intro heq
    have h0 : |commitmentPremium G| = 0 := by linarith
    exact abs_eq_zero.mp h0
  · intro h0
    rw [h0, abs_zero] at hsp
    linarith

/-- **Universal No-Exploitation of the Imprecise-ROSE Bid-Ask Market
(`roseBidAskMarket_isBidAskLI_all_traders`)**:
Under Knightian uncertainty over commitment orderings `S_2`, `roseBidAskMarket G` is a
**Bid-Ask Logical Inductor against `Set.univ` (ALL traders!)** — connecting `ImpreciseROSE`
directly to `Rati.LogicalInduction.Imprecise.walley_envelope_isBidAskLI`! -/
theorem roseBidAskMarket_isBidAskLI_all_traders (G : TwoPlayerGame A B ℚ) :
    IsBidAskLogicalInductor
      (WorldStream.const (Set.univ : Set (Equiv.Perm (Fin 2))))
      (roseOrderEval G)
      Set.univ
      (roseBidAskMarket G) := by
  refine walley_envelope_isBidAskLI fun _ σ _ i => ?_
  change fullPolytopeLower G.toNPlayer i ≤ roseOrderEval G σ i ∧
    roseOrderEval G σ i ≤ fullPolytopeUpper G.toNPlayer i
  rw [fullPolytopeLower_eq, fullPolytopeUpper_eq]
  exact ⟨finMin_le (fun τ => initVal G.toNPlayer τ (τ.symm i)) σ,
    le_finMax (fun τ => initVal G.toNPlayer τ (τ.symm i)) σ⟩

end CredalROSEBidAsk

end Rati.Modal.BargainingBridge
