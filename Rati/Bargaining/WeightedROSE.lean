/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.PayoffDominance

/-!
# Weighted / Asymmetric-Priority ROSE, Commitment Premium, and Endogenous Timing

This module studies the dependence of recursive `N`-player ROSE on the player commitment ordering
`σ ∈ S_n`, completely `ℝ`-free over any linearly ordered field `R`:

1. **§1 Weighted / Asymmetric-Priority ROSE Values (`weightedRoseVal`)**:
   * `weightedRoseVal G w i = ∑_{σ ∈ S_n} w σ * initVal G σ (σ.symm i)` for an arbitrary ordering
     distribution `w : Equiv.Perm (Fin n) → R`.
   * Proves `weightedRoseVal_uniform` (recovers `roseVal`) and transfers **every** per-ordering
     axiom — Pareto, Linearity, Positive Scaling, Shift-Invariance, Lipschitz Continuity,
     Surjective / Redundancy Invariance, Unified Perturbation Invariance (Threat-Resistance &
     Money-Redundancy), Null Player, Maximin Dominance, Sub-Max, and 2-player Payoff Dominance —
     to *every* probability distribution `w` over player orderings (i.e., to every point in the
     ROSE Order Polytope `conv { initVal G σ | σ ∈ S_n }`).

2. **§2 The Commitment Premium `Λ(G)` (2-Player Regime Classification)**:
   * `commitmentPremium G := initROSE₁ G + initROSE₂ G - maxSurplus G`.
   * **`init_sub_yield_eq_commitmentPremium`**: The first-mover advantage is identical for both
     players (`initROSE₁ - yieldROSE₁ = initROSE₂ - yieldROSE₂ = commitmentPremium G`).
   * **`weightedRoseVal_two_eq_commitmentPremium`**: For any 2-player weighting `w` with
     `w 1 + w (swap 0 1) = 1`:
     `weightedRoseVal_1 = rose2₁ + (w 1 - 1/2) * Λ(G)` and
     `weightedRoseVal_2 = rose2₂ - (w 1 - 1/2) * Λ(G)`.
   * **`orderInvariant_two_iff_commitmentPremium_zero`**: Every weighting gives the same outcome
     iff `commitmentPremium G = 0`.
   * Concrete regime witnesses:
     - `battleOfSexes_commitmentPremium_pos` (`Λ = +10 > 0`: Commitment-Favored),
     - `matchingPennies_commitmentPremium_neg` (`Λ = -2 < 0`: Adaptation-Favored — going second
       strictly beats going first!),
     - `oneSided_commitmentPremium_zero` (`Λ = 0`: every 1-sided game is order-invariant).

3. **§3 Endogenous Timing Meta-Game (`timingMetaGame`)**:
   * Players simultaneously choose `TimingAction` (`commitEarly` vs. `wait`) before playing `G`.
   * **`timingMetaGame_dominant_early`** (`Λ ≥ 0`) & **`timingMetaGame_dominant_wait`** (`Λ ≤ 0`):
     Dominant-strategy equilibrium pushes both players to `commitEarly` when `Λ > 0` and both to
     `wait` when `Λ < 0`.
   * **`timingMetaGame_commitmentPremium_zero`** & **`rose2_timingMetaGame_fixedPoint`**:
     One round of symmetric endogenous timing eliminates commitment tension (`Λ = 0`) and has
     `rose2 G` as its exact fixed point!
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Weighted / Asymmetric-Priority ROSE Values -/

section WeightedROSE

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Weighted / Asymmetric-Priority ROSE Value**:
Expectation of the initiative-game payoffs `initVal G σ` under an arbitrary weighting
`w : Equiv.Perm (Fin n) → R` over player commitment orderings. Uniform weights `1 / n!` recover
the symmetric ROSE value `roseVal`. -/
def weightedRoseVal (G : NPlayerGame n R) (w : Equiv.Perm (Fin n) → R) (i : Fin n) : R :=
  ∑ σ : Equiv.Perm (Fin n), w σ * initVal G σ (σ.symm i)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem weightedRoseVal_uniform [LinearOrder R] [IsStrictOrderedRing R]
    (G : NPlayerGame n R) (i : Fin n) :
    weightedRoseVal G (fun _ => (1 : R) / (Nat.factorial n : R)) i = roseVal G i := by
  unfold weightedRoseVal roseVal
  rw [← Finset.mul_sum, one_div_mul_eq_div]

omit [IsStrictOrderedRing R] in
theorem weightedRoseVal_pareto (G : NPlayerGame n R) (w : Equiv.Perm (Fin n) → R)
    (hw1 : ∑ σ : Equiv.Perm (Fin n), w σ = 1) (hn : 0 < n) :
    ∑ i : Fin n, weightedRoseVal G w i = finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) := by
  unfold weightedRoseVal
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, w σ * initVal G σ (σ.symm i) =
        w σ * finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) := by
    intro σ
    rw [← Finset.mul_sum]
    have hperm : ∑ i : Fin n, initVal G σ (σ.symm i) = ∑ b : Fin n, initVal G σ b :=
      Equiv.sum_comp σ.symm (fun b => initVal G σ b)
    rw [hperm, initVal_pareto G σ hn]
  rw [Finset.sum_congr rfl fun σ _ => hinner σ, ← Finset.sum_mul, hw1, one_mul]

theorem weightedRoseVal_scale (G : NPlayerGame n R) (w : Equiv.Perm (Fin n) → R)
    (i : Fin n) {d : R} (hd : 0 ≤ d) :
    weightedRoseVal (G.scale d) w i = d * weightedRoseVal G w i := by
  unfold weightedRoseVal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [initVal_scale G σ (σ.symm i) hd]
  ring

theorem weightedRoseVal_linear (G H : NPlayerGame n R) (w : Equiv.Perm (Fin n) → R)
    (i : Fin n) {d₁ d₂ : R} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    weightedRoseVal ((G.scale d₁).parallelAdd (H.scale d₂)) w i =
      d₁ * weightedRoseVal G w i + d₂ * weightedRoseVal H w i := by
  unfold weightedRoseVal
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [initVal_parallelAdd, initVal_scale G σ _ hd₁, initVal_scale H σ _ hd₂]
  ring

theorem weightedRoseVal_shift (G : NPlayerGame n R) (c : Fin n → R)
    (w : Equiv.Perm (Fin n) → R) (hw1 : ∑ σ : Equiv.Perm (Fin n), w σ = 1) (i : Fin n) :
    weightedRoseVal (G.shift c) w i = weightedRoseVal G w i + c i := by
  unfold weightedRoseVal
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      w σ * initVal (G.shift c) σ (σ.symm i) = w σ * initVal G σ (σ.symm i) + w σ * c i := by
    intro σ
    rw [initVal_shift G c σ (σ.symm i), Equiv.apply_symm_apply]
    ring
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, Finset.sum_add_distrib, ← Finset.sum_mul,
    hw1, one_mul]

theorem weightedRoseVal_lipschitz
    {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → R)
    (w : Equiv.Perm (Fin n) → R)
    (hw0 : ∀ σ, 0 ≤ w σ) (hw1 : ∑ σ : Equiv.Perm (Fin n), w σ = 1)
    {ε : R} (hε : 0 ≤ ε)
    (hclose : ∀ x j, |U₁ x j - U₂ x j| ≤ ε) (i : Fin n) :
    |weightedRoseVal ⟨A, U₁⟩ w i - weightedRoseVal ⟨A, U₂⟩ w i| ≤
      ((2 : R) ^ n * (n : R)) * ε := by
  unfold weightedRoseVal
  rw [← Finset.sum_sub_distrib]
  have hle : |∑ σ : Equiv.Perm (Fin n),
      (w σ * initVal ⟨A, U₁⟩ σ (σ.symm i) - w σ * initVal ⟨A, U₂⟩ σ (σ.symm i))| ≤
      ∑ σ : Equiv.Perm (Fin n),
        |w σ * initVal ⟨A, U₁⟩ σ (σ.symm i) - w σ * initVal ⟨A, U₂⟩ σ (σ.symm i)| :=
    Finset.abs_sum_le_sum_abs _ _
  refine le_trans hle ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      |w σ * initVal ⟨A, U₁⟩ σ (σ.symm i) - w σ * initVal ⟨A, U₂⟩ σ (σ.symm i)| ≤
        w σ * (((2 : R) ^ n * (n : R)) * ε) := by
    intro σ
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 σ)]
    exact mul_le_mul_of_nonneg_left
      (initVal_lipschitz A U₁ U₂ σ (σ.symm i) hε hclose) (hw0 σ)
  refine le_trans (Finset.sum_le_sum fun σ _ => hterm σ) ?_
  rw [← Finset.sum_mul, hw1, one_mul]

omit [IsStrictOrderedRing R] in
theorem weightedRoseVal_surjective_invariance (G G' : NPlayerGame n R)
    (f : ∀ i, G'.A i → G.A i) (hsurj : ∀ i, Function.Surjective (f i))
    (hU : ∀ x i, G'.U x i = G.U (fun j => f j (x j)) i)
    (w : Equiv.Perm (Fin n) → R) (i : Fin n) :
    weightedRoseVal G' w i = weightedRoseVal G w i := by
  unfold weightedRoseVal
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [initVal_surjective_invariance G G' f hsurj hU σ (σ.symm i)]

theorem weightedRoseVal_perturb_invariance (G : NPlayerGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
    (w : Equiv.Perm (Fin n) → R) (i : Fin n) :
    weightedRoseVal (G.addPerturb D δ) w i = weightedRoseVal G w i := by
  unfold weightedRoseVal
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [initVal_perturb_invariance G D δ hzero hnonpos σ (σ.symm i)]

theorem weightedRoseVal_threat_resistant (G : NPlayerGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hdestr : ∀ i d j, δ i d j ≤ 0)
    (w : Equiv.Perm (Fin n) → R) (i : Fin n) :
    weightedRoseVal (G.addPerturb D δ) w i = weightedRoseVal G w i :=
  weightedRoseVal_perturb_invariance G D δ hzero
    (fun k d _ _ => Finset.sum_nonpos fun j _ => hdestr k d j) w i

theorem weightedRoseVal_money_redundant (G : NPlayerGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hzerosum : ∀ i d, ∑ j : Fin n, δ i d j = 0)
    (hpay : ∀ i d j, j ≠ i → 0 ≤ δ i d j)
    (w : Equiv.Perm (Fin n) → R) (i : Fin n) :
    weightedRoseVal (G.addPerturb D δ) w i = weightedRoseVal G w i := by
  refine weightedRoseVal_perturb_invariance G D δ hzero (fun k d S hkS => ?_) w i
  have hsplit : ∑ j ∈ Finset.univ \ S, δ k d j + ∑ j ∈ S, δ k d j = ∑ j : Fin n, δ k d j :=
    Finset.sum_sdiff (Finset.subset_univ S)
  rw [hzerosum k d] at hsplit
  have hcompl_nonneg : 0 ≤ ∑ j ∈ Finset.univ \ S, δ k d j := by
    refine Finset.sum_nonneg fun j hj => hpay k d j fun heq => ?_
    exact (Finset.mem_sdiff.mp hj).2 (heq ▸ hkS)
  linarith

theorem weightedRoseVal_nullPlayer (G : NPlayerGame n R) (w : Equiv.Perm (Fin n) → R)
    (i : Fin n) (hnull : ∀ x, G.U x i = 0) :
    weightedRoseVal G w i = 0 := by
  unfold weightedRoseVal
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [initVal_nullPlayer G σ (σ.symm i) (by simpa using hnull), mul_zero]

theorem weightedRoseVal_ge_maximin (G : NPlayerGame n R) (w : Equiv.Perm (Fin n) → R)
    (hw0 : ∀ σ, 0 ≤ w σ) (hw1 : ∑ σ : Equiv.Perm (Fin n), w σ = 1) (i : Fin n) :
    maximinVal G i ≤ weightedRoseVal G w i := by
  unfold weightedRoseVal
  have hle : ∑ σ : Equiv.Perm (Fin n), w σ * maximinVal G i ≤
      ∑ σ : Equiv.Perm (Fin n), w σ * initVal G σ (σ.symm i) := by
    refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hw0 σ)
    have h := initVal_ge_maximin G σ (σ.symm i)
    rwa [Equiv.apply_symm_apply] at h
  rw [← Finset.sum_mul, hw1, one_mul] at hle
  exact hle

theorem weightedRoseVal_le_max (G : NPlayerGame n R) (w : Equiv.Perm (Fin n) → R)
    (hw0 : ∀ σ, 0 ≤ w σ) (hw1 : ∑ σ : Equiv.Perm (Fin n), w σ = 1) (i : Fin n) :
    weightedRoseVal G w i ≤ maxPayoff G i := by
  unfold weightedRoseVal
  have hle : ∑ σ : Equiv.Perm (Fin n), w σ * initVal G σ (σ.symm i) ≤
      ∑ σ : Equiv.Perm (Fin n), w σ * maxPayoff G i := by
    refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (hw0 σ)
    have h := initVal_le_max G σ (σ.symm i)
    rwa [Equiv.apply_symm_apply] at h
  rw [← Finset.sum_mul, hw1, one_mul] at hle
  exact hle

/-- Helper computing all four `initVal` entries of a 2-player game `G.toNPlayer`. -/
theorem initVal_two_eq {A B : Type u} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) :
    initVal G.toNPlayer 1 0 = initROSE₁ G ∧
    initVal G.toNPlayer 1 1 = yieldROSE₂ G ∧
    initVal G.toNPlayer (Equiv.swap 0 1) 0 = initROSE₂ G ∧
    initVal G.toNPlayer (Equiv.swap 0 1) 1 = yieldROSE₁ G := by
  let H := G.toNPlayer
  let fromPair : A × B → (∀ i, H.A i) := fun p i =>
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  have hM : finMax (fun x : ∀ i, H.A i => ∑ i : Fin 2, H.U x i) = maxSurplus G := by
    unfold maxSurplus
    let toPair : (∀ i, H.A i) → A × B := fun x => (x 0, x 1)
    have hsurj : Function.Surjective toPair := fun p => ⟨fromPair p, rfl⟩
    rw [← finMax_comp_surj _ hsurj]
    congr 1; funext x
    rw [Fin.sum_univ_two]; rfl
  have hf0 : Finset.univ.filter (fun k : Fin 2 => 0 ≤ k.val) = {0, 1} := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 2 => 1 ≤ k.val) = {1} := by decide
  have h1_init0 : initVal H 1 0 = initROSE₁ G := by
    let x₀ : ∀ i, H.A i := Classical.arbitrary _
    change initVal H 1 ⟨0, by omega⟩ = initROSE₁ G
    rw [initVal_zero_eq H (by omega) 1 x₀]
    change contextValAux H 1 0 1 (by omega) x₀ = initROSE₁ G
    unfold contextValAux initROSE₁ extractSurp₁
    change finMax (fun a : A =>
        finMax (fun b : B => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 0 ≤ k.val),
          H.U (Function.update (Function.update x₀ 0 a) 1 b) k) -
        finMax (fun b : B => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 1 ≤ k.val),
          H.U (Function.update (Function.update x₀ 0 a) 1 b) k)) = _
    simp only [hf0, hf1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton]
    rfl
  have h1_init1 : initVal H 1 1 = yieldROSE₂ G := by
    have hp := initVal_pareto H 1 (by omega)
    rw [Fin.sum_univ_two, h1_init0, hM] at hp
    unfold yieldROSE₂; linarith
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hsw_init0 : initVal H sw 0 = initROSE₂ G := by
    let x₀ : ∀ i, H.A i := Classical.arbitrary _
    change initVal H sw ⟨0, by omega⟩ = initROSE₂ G
    rw [initVal_zero_eq H (by omega) sw x₀]
    change contextValAux H sw 0 1 (by omega) x₀ = initROSE₂ G
    unfold contextValAux initROSE₂ extractSurp₂
    have hsw0 : sw 0 = 1 := by decide
    have hsw1 : sw 1 = 0 := by decide
    change finMax (fun b : B =>
        finMax (fun a : A => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 0 ≤ k.val),
          H.U (Function.update (Function.update x₀ 1 b) 0 a) (sw k)) -
        finMax (fun a : A => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 1 ≤ k.val),
          H.U (Function.update (Function.update x₀ 1 b) 0 a) (sw k))) = _
    simp only [hf0, hf1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton,
      hsw0, hsw1]
    congr 1; funext b; congr 1; congr 1; funext a; exact add_comm _ _
  have hsw_init1 : initVal H sw 1 = yieldROSE₁ G := by
    have hp := initVal_pareto H sw (by omega)
    rw [Fin.sum_univ_two, hsw_init0, hM] at hp
    unfold yieldROSE₁; linarith
  exact ⟨h1_init0, h1_init1, hsw_init0, hsw_init1⟩

/-- **2-Player Payoff Dominance holds for EVERY nonnegative ordering weight `w`**! -/
theorem weightedRoseVal_two_payoff_dominance {A B : Type u}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) (w : Equiv.Perm (Fin 2) → R)
    (hw0 : ∀ σ, 0 ≤ w σ) (hdom : ∀ a b, G.u₂ a b ≤ G.u₁ a b) :
    weightedRoseVal G.toNPlayer w 1 ≤ weightedRoseVal G.toNPlayer w 0 := by
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by decide
  have ⟨h10, h11, hsw0, hsw1⟩ := initVal_two_eq G
  have ⟨hpd1, hpd2⟩ := rose2_initiative_payoff_dominance G hdom
  unfold weightedRoseVal
  rw [huniv, Finset.sum_pair hne, Finset.sum_pair hne]
  have hs10 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := rfl
  have hs11 : (1 : Equiv.Perm (Fin 2)).symm 1 = 1 := rfl
  have hsws0 : sw.symm 0 = 1 := by decide
  have hsws1 : sw.symm 1 = 0 := by decide
  rw [hs10, hs11, hsws0, hsws1, h10, h11, hsw0, hsw1]
  exact add_le_add (mul_le_mul_of_nonneg_left hpd1 (hw0 1))
    (mul_le_mul_of_nonneg_left hpd2 (hw0 sw))

end WeightedROSE

/-! ### §2 The Commitment Premium `Λ(G)` (2-Player Regime Classification) -/

section CommitmentPremium

variable {A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The **Commitment Premium** (or **Initiative Tension**) of a 2-player game `G`:
`Λ(G) = initROSE₁ G + initROSE₂ G - maxSurplus G`.
- `Λ(G) > 0`: Commitment-Favored (both players prefer going first).
- `Λ(G) < 0`: Adaptation-Favored (both players prefer going second!).
- `Λ(G) = 0`: Order-Invariant (commitment order does not affect payoffs). -/
def commitmentPremium (G : TwoPlayerGame A B R) : R :=
  initROSE₁ G + initROSE₂ G - maxSurplus G

omit [IsStrictOrderedRing R] in
/-- **Symmetric First-Mover Advantage**: In every 2-player game `G`, both players experience the
EXACT SAME first-mover advantage, equal to `commitmentPremium G`! -/
theorem init_sub_yield_eq_commitmentPremium (G : TwoPlayerGame A B R) :
    initROSE₁ G - yieldROSE₁ G = commitmentPremium G ∧
    initROSE₂ G - yieldROSE₂ G = commitmentPremium G := by
  unfold yieldROSE₁ yieldROSE₂ commitmentPremium
  exact ⟨by ring, by ring⟩

/-- **Exact Linear Formula for 2-Player Weighted ROSE**:
Under any ordering weighting `w` with `w 1 + w (swap 0 1) = 1`, the weighted ROSE payoffs vary
linearly in `w 1 - 1 / 2` with exact slope `± commitmentPremium G`! -/
theorem weightedRoseVal_two_eq_commitmentPremium {A B : Type u}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) (w : Equiv.Perm (Fin 2) → R)
    (hw1 : w 1 + w (Equiv.swap 0 1) = 1) :
    weightedRoseVal G.toNPlayer w 0 =
      rose2₁ G + (w 1 - 1 / 2) * commitmentPremium G ∧
    weightedRoseVal G.toNPlayer w 1 =
      rose2₂ G - (w 1 - 1 / 2) * commitmentPremium G := by
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by decide
  have ⟨h10, h11, hsw0, hsw1⟩ := initVal_two_eq G
  have hcf := rose2_closed_form G
  have hs10 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := rfl
  have hs11 : (1 : Equiv.Perm (Fin 2)).symm 1 = 1 := rfl
  have hsws0 : sw.symm 0 = 1 := by decide
  have hsws1 : sw.symm 1 = 0 := by decide
  have hw_sw : w sw = 1 - w 1 := by linarith
  constructor
  · unfold weightedRoseVal
    rw [huniv, Finset.sum_pair hne, hs10, hsws0, h10, hsw1, hw_sw, hcf.1]
    unfold yieldROSE₁ commitmentPremium
    ring
  · unfold weightedRoseVal
    rw [huniv, Finset.sum_pair hne, hs11, hsws1, h11, hsw0, hw_sw, hcf.2]
    unfold yieldROSE₂ commitmentPremium
    ring

/-- **Order-Invariance Characterization**: A 2-player game gives identical payoffs under every
commitment-order weighting `w` (with `∑ w = 1`) **if and only if** `commitmentPremium G = 0`. -/
theorem orderInvariant_two_iff_commitmentPremium_zero {A B : Type u}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) :
    (∀ w : Equiv.Perm (Fin 2) → R, w 1 + w (Equiv.swap 0 1) = 1 →
      weightedRoseVal G.toNPlayer w 0 = rose2₁ G ∧
      weightedRoseVal G.toNPlayer w 1 = rose2₂ G) ↔
      commitmentPremium G = 0 := by
  constructor
  · intro hall
    let w1 : Equiv.Perm (Fin 2) → R := fun σ => if σ = 1 then 1 else 0
    have hw1 : w1 1 + w1 (Equiv.swap 0 1) = 1 := by
      have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
      simp [w1, hne]
    have hlin := (weightedRoseVal_two_eq_commitmentPremium G w1 hw1).1
    have heq := (hall w1 hw1).1
    have hw1_val : w1 1 = 1 := by simp [w1]
    rw [hw1_val] at hlin
    linarith
  · intro hzero w hw1
    have ⟨h0, h1⟩ := weightedRoseVal_two_eq_commitmentPremium G w hw1
    rw [hzero, mul_zero, add_zero] at h0
    rw [hzero, mul_zero, sub_zero] at h1
    exact ⟨h0, h1⟩

omit [IsStrictOrderedRing R] in
/-- Every 1-sided game (`Subsingleton A`) has zero commitment premium (`Λ = 0`) and is therefore
completely order-invariant! -/
theorem oneSided_commitmentPremium_zero [Subsingleton A] (G : TwoPlayerGame A B R) :
    commitmentPremium G = 0 := by
  let a₀ : A := Classical.arbitrary A
  have hconstA : ∀ f : A → R, finMax f = f a₀ := fun f => by
    have : f = fun _ => f a₀ := funext fun a => by rw [Subsingleton.elim a a₀]
    rw [this, finMax_const]
  have hM : maxSurplus G = finMax (fun b : B => G.u₁ a₀ b + G.u₂ a₀ b) := by
    unfold maxSurplus
    have hfn : (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) =
        fun p : A × B => G.u₁ a₀ p.2 + G.u₂ a₀ p.2 :=
      funext fun p => by rw [Subsingleton.elim p.1 a₀]
    rw [hfn]
    exact finMax_comp_surj (fun b => G.u₁ a₀ b + G.u₂ a₀ b) (g := Prod.snd)
      (fun b => ⟨(a₀, b), rfl⟩)
  have hI1 : initROSE₁ G =
      finMax (fun b : B => G.u₁ a₀ b + G.u₂ a₀ b) - finMax (fun b : B => G.u₂ a₀ b) := by
    unfold initROSE₁ extractSurp₁
    rw [hconstA]
  have hI2 : initROSE₂ G = finMax (fun b : B => G.u₂ a₀ b) := by
    unfold initROSE₂ extractSurp₂
    congr 1; funext b
    rw [hconstA (fun a => G.u₁ a b + G.u₂ a b), hconstA (fun a => G.u₁ a b)]
    ring
  unfold commitmentPremium
  rw [hI1, hI2, hM]
  ring

private theorem finMax_bool_val {α : Type*} [LinearOrder α] (f : Bool → α) :
    finMax f = max (f false) (f true) := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun b => by cases b <;> simp
  · exact max_le (le_finMax f false) (le_finMax f true)

private theorem finMax_bool_prod_val {α : Type*} [LinearOrder α] (f : Bool × Bool → α) :
    finMax f = max (max (f (false, false)) (f (false, true)))
                   (max (f (true, false)) (f (true, true))) := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun p => ?_
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> simp only [le_max_iff, le_refl, true_or, or_true]
  · exact max_le (max_le (le_finMax f _) (le_finMax f _))
                 (max_le (le_finMax f _) (le_finMax f _))

/-- **Commitment-Favored Witness (`Λ > 0`)**: A precommitment Battle-of-the-Sexes game where
`(false, false) ↦ (10, 0)`, `(true, true) ↦ (0, 10)`, and off-diagonal `↦ (0, 0)`. -/
def battleOfSexesGame : TwoPlayerGame Bool Bool ℚ where
  u₁ a b := if a = false ∧ b = false then 10 else 0
  u₂ a b := if a = true ∧ b = true then 10 else 0

theorem battleOfSexes_commitmentPremium_pos :
    commitmentPremium battleOfSexesGame = 10 ∧ 0 < commitmentPremium battleOfSexesGame := by
  have h : commitmentPremium battleOfSexesGame = 10 := by
    unfold commitmentPremium initROSE₁ initROSE₂ extractSurp₁ extractSurp₂ maxSurplus
    simp only [finMax_bool_val, finMax_bool_prod_val, battleOfSexesGame]
    norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-- **Adaptation-Favored Witness (`Λ < 0`)**: Shifted Matching Pennies where matching pays
`(2, 0)` and mismatching pays `(0, 2)` — moving **second** strictly beats moving first! -/
def matchingPenniesGame : TwoPlayerGame Bool Bool ℚ where
  u₁ a b := if a = b then 2 else 0
  u₂ a b := if a = b then 0 else 2

theorem matchingPennies_commitmentPremium_neg :
    commitmentPremium matchingPenniesGame = -2 ∧ commitmentPremium matchingPenniesGame < 0 := by
  have h : commitmentPremium matchingPenniesGame = -2 := by
    unfold commitmentPremium initROSE₁ initROSE₂ extractSurp₁ extractSurp₂ maxSurplus
    simp only [finMax_bool_val, finMax_bool_prod_val, matchingPenniesGame]
    norm_num
  exact ⟨h, by rw [h]; norm_num⟩

end CommitmentPremium

/-! ### §3 Endogenous Timing Meta-Game (`timingMetaGame`) -/

section EndogenousTiming

variable {A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Actions in the symmetric endogenous timing meta-game: commit early (claim first-mover role)
or wait (claim second-mover role). -/
inductive TimingAction : Type
  | commitEarly : TimingAction
  | wait : TimingAction
  deriving DecidableEq

instance : Nonempty TimingAction := ⟨.commitEarly⟩

instance : Fintype TimingAction :=
  ⟨{.commitEarly, .wait}, fun t => by cases t <;> simp⟩

private theorem finMax_timing_val {α : Type*} [LinearOrder α] (f : TimingAction → α) :
    finMax f = max (f .commitEarly) (f .wait) := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun t => by cases t <;> simp
  · exact max_le (le_finMax f .commitEarly) (le_finMax f .wait)

private theorem finMax_timing_prod_val {α : Type*} [LinearOrder α]
    (f : TimingAction × TimingAction → α) :
    finMax f = max (max (f (.commitEarly, .commitEarly)) (f (.commitEarly, .wait)))
                   (max (f (.wait, .commitEarly)) (f (.wait, .wait))) := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun p => ?_
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> simp only [le_max_iff, le_refl, true_or, or_true]
  · exact max_le (max_le (le_finMax f _) (le_finMax f _))
                 (max_le (le_finMax f _) (le_finMax f _))

/-- **Symmetric Endogenous Timing Meta-Game** of a 2-player game `G`:
- `(commitEarly, wait)` → Alice moves first (`(initROSE₁ G, yieldROSE₂ G)`).
- `(wait, commitEarly)` → Bob moves first (`(yieldROSE₁ G, initROSE₂ G)`).
- Equal timing choices → simultaneous tie-break (`(rose2₁ G, rose2₂ G)`). -/
def timingMetaGame (G : TwoPlayerGame A B R) : TwoPlayerGame TimingAction TimingAction R where
  u₁ t₁ t₂ :=
    match t₁, t₂ with
    | .commitEarly, .wait => initROSE₁ G
    | .wait, .commitEarly => yieldROSE₁ G
    | _, _ => rose2₁ G
  u₂ t₁ t₂ :=
    match t₁, t₂ with
    | .commitEarly, .wait => yieldROSE₂ G
    | .wait, .commitEarly => initROSE₂ G
    | _, _ => rose2₂ G

/-- The endogenous timing meta-game is constant-sum with total surplus `maxSurplus G`. -/
theorem timingMetaGame_constant_sum (G : TwoPlayerGame A B R) (t₁ t₂ : TimingAction) :
    (timingMetaGame G).u₁ t₁ t₂ + (timingMetaGame G).u₂ t₁ t₂ = maxSurplus G := by
  cases t₁ <;> cases t₂
  · exact rose2_pareto G
  · unfold timingMetaGame yieldROSE₂; ring
  · unfold timingMetaGame yieldROSE₁; ring
  · exact rose2_pareto G

/-- **Dominant Timing Strategy when `Λ(G) ≥ 0` (Commitment-Favored)**:
`commitEarly` weakly dominates `wait` for both players (strictly whenever `Λ(G) > 0`)! -/
theorem timingMetaGame_dominant_early (G : TwoPlayerGame A B R)
    (hΛ : 0 ≤ commitmentPremium G) :
    (∀ t₂, (timingMetaGame G).u₁ .wait t₂ ≤ (timingMetaGame G).u₁ .commitEarly t₂) ∧
    (∀ t₁, (timingMetaGame G).u₂ t₁ .wait ≤ (timingMetaGame G).u₂ t₁ .commitEarly) := by
  have hcf := rose2_closed_form G
  unfold commitmentPremium at hΛ
  constructor
  · intro t₂; cases t₂ <;> simp only [timingMetaGame]
    · rw [hcf.1]; unfold yieldROSE₁; linarith
    · rw [hcf.1]; linarith
  · intro t₁; cases t₁ <;> simp only [timingMetaGame]
    · rw [hcf.2]; unfold yieldROSE₂; linarith
    · rw [hcf.2]; linarith

/-- Strict dominant timing strategy when `Λ(G) > 0`: `commitEarly` strictly dominates `wait`. -/
theorem timingMetaGame_dominant_early_strict (G : TwoPlayerGame A B R)
    (hΛ : 0 < commitmentPremium G) :
    (∀ t₂, (timingMetaGame G).u₁ .wait t₂ < (timingMetaGame G).u₁ .commitEarly t₂) ∧
    (∀ t₁, (timingMetaGame G).u₂ t₁ .wait < (timingMetaGame G).u₂ t₁ .commitEarly) := by
  have hcf := rose2_closed_form G
  unfold commitmentPremium at hΛ
  constructor
  · intro t₂; cases t₂ <;> simp only [timingMetaGame]
    · rw [hcf.1]; unfold yieldROSE₁; linarith
    · rw [hcf.1]; linarith
  · intro t₁; cases t₁ <;> simp only [timingMetaGame]
    · rw [hcf.2]; unfold yieldROSE₂; linarith
    · rw [hcf.2]; linarith

/-- **Dominant Timing Strategy when `Λ(G) ≤ 0` (Adaptation-Favored)**:
`wait` weakly dominates `commitEarly` for both players (strictly whenever `Λ(G) < 0`)! -/
theorem timingMetaGame_dominant_wait (G : TwoPlayerGame A B R)
    (hΛ : commitmentPremium G ≤ 0) :
    (∀ t₂, (timingMetaGame G).u₁ .commitEarly t₂ ≤ (timingMetaGame G).u₁ .wait t₂) ∧
    (∀ t₁, (timingMetaGame G).u₂ t₁ .commitEarly ≤ (timingMetaGame G).u₂ t₁ .wait) := by
  have hcf := rose2_closed_form G
  unfold commitmentPremium at hΛ
  constructor
  · intro t₂; cases t₂ <;> simp only [timingMetaGame]
    · rw [hcf.1]; unfold yieldROSE₁; linarith
    · rw [hcf.1]; linarith
  · intro t₁; cases t₁ <;> simp only [timingMetaGame]
    · rw [hcf.2]; unfold yieldROSE₂; linarith
    · rw [hcf.2]; linarith

/-- Strict dominant timing strategy when `Λ(G) < 0`: `wait` strictly dominates `commitEarly`. -/
theorem timingMetaGame_dominant_wait_strict (G : TwoPlayerGame A B R)
    (hΛ : commitmentPremium G < 0) :
    (∀ t₂, (timingMetaGame G).u₁ .commitEarly t₂ < (timingMetaGame G).u₁ .wait t₂) ∧
    (∀ t₁, (timingMetaGame G).u₂ t₁ .commitEarly < (timingMetaGame G).u₂ t₁ .wait) := by
  have hcf := rose2_closed_form G
  unfold commitmentPremium at hΛ
  constructor
  · intro t₂; cases t₂ <;> simp only [timingMetaGame]
    · rw [hcf.1]; unfold yieldROSE₁; linarith
    · rw [hcf.1]; linarith
  · intro t₁; cases t₁ <;> simp only [timingMetaGame]
    · rw [hcf.2]; unfold yieldROSE₂; linarith
    · rw [hcf.2]; linarith

/-- **Initiative Values of the Endogenous Timing Meta-Game**:
`initROSE₁ (timingMetaGame G) = rose2₁ G` and `initROSE₂ (timingMetaGame G) = rose2₂ G`. -/
theorem timingMetaGame_initROSE (G : TwoPlayerGame A B R) :
    initROSE₁ (timingMetaGame G) = rose2₁ G ∧
    initROSE₂ (timingMetaGame G) = rose2₂ G := by
  have hcf := rose2_closed_form G
  have hpar := rose2_pareto G
  have hcs := timingMetaGame_constant_sum G
  constructor
  · unfold initROSE₁ extractSurp₁
    rw [finMax_timing_val]
    simp only [finMax_timing_val, hcs, max_self]
    simp only [timingMetaGame]
    rcases le_total 0 (commitmentPremium G) with hΛ | hΛ
    · unfold commitmentPremium at hΛ
      have h1 : yieldROSE₂ G ≤ rose2₂ G := by rw [hcf.2]; unfold yieldROSE₂; linarith
      have h2 : rose2₂ G ≤ initROSE₂ G := by rw [hcf.2]; linarith
      rw [max_eq_left h1, max_eq_left h2]
      have hle : maxSurplus G - initROSE₂ G ≤ maxSurplus G - rose2₂ G := by linarith
      rw [max_eq_left hle]; linarith
    · unfold commitmentPremium at hΛ
      have h1 : rose2₂ G ≤ yieldROSE₂ G := by rw [hcf.2]; unfold yieldROSE₂; linarith
      have h2 : initROSE₂ G ≤ rose2₂ G := by rw [hcf.2]; linarith
      rw [max_eq_right h1, max_eq_right h2]
      have hle : maxSurplus G - yieldROSE₂ G ≤ maxSurplus G - rose2₂ G := by linarith
      rw [max_eq_right hle]; linarith
  · unfold initROSE₂ extractSurp₂
    rw [finMax_timing_val]
    simp only [finMax_timing_val, hcs, max_self]
    simp only [timingMetaGame]
    rcases le_total 0 (commitmentPremium G) with hΛ | hΛ
    · unfold commitmentPremium at hΛ
      have h1 : yieldROSE₁ G ≤ rose2₁ G := by rw [hcf.1]; unfold yieldROSE₁; linarith
      have h2 : rose2₁ G ≤ initROSE₁ G := by rw [hcf.1]; linarith
      rw [max_eq_left h1, max_eq_left h2]
      have hle : maxSurplus G - initROSE₁ G ≤ maxSurplus G - rose2₁ G := by linarith
      rw [max_eq_left hle]; linarith
    · unfold commitmentPremium at hΛ
      have h1 : rose2₁ G ≤ yieldROSE₁ G := by rw [hcf.1]; unfold yieldROSE₁; linarith
      have h2 : initROSE₁ G ≤ rose2₁ G := by rw [hcf.1]; linarith
      rw [max_eq_right h1, max_eq_right h2]
      have hle : maxSurplus G - yieldROSE₁ G ≤ maxSurplus G - rose2₁ G := by linarith
      rw [max_eq_right hle]; linarith

/-- **One Round of Endogenous Timing Eliminates Commitment Tension (`Λ = 0`)**:
The endogenous timing meta-game is itself completely order-invariant! -/
theorem timingMetaGame_commitmentPremium_zero (G : TwoPlayerGame A B R) :
    commitmentPremium (timingMetaGame G) = 0 := by
  have ⟨h1, h2⟩ := timingMetaGame_initROSE G
  have hM : maxSurplus (timingMetaGame G) = maxSurplus G := by
    change finMax (fun p : TimingAction × TimingAction =>
      (timingMetaGame G).u₁ p.1 p.2 + (timingMetaGame G).u₂ p.1 p.2) = maxSurplus G
    rw [finMax_timing_prod_val]
    simp only [timingMetaGame_constant_sum, max_self]
  unfold commitmentPremium
  rw [h1, h2, hM, rose2_pareto G, sub_self]

/-- **Endogenous Timing Fixed-Point Theorem (`rose2_timingMetaGame_fixedPoint`)**:
Applying 2-player ROSE to the symmetric endogenous timing meta-game of `G` returns `rose2 G`
identically! -/
theorem rose2_timingMetaGame_fixedPoint (G : TwoPlayerGame A B R) :
    rose2₁ (timingMetaGame G) = rose2₁ G ∧
    rose2₂ (timingMetaGame G) = rose2₂ G := by
  have ⟨h1, h2⟩ := timingMetaGame_initROSE G
  have hM : maxSurplus (timingMetaGame G) = maxSurplus G := by
    change finMax (fun p : TimingAction × TimingAction =>
      (timingMetaGame G).u₁ p.1 p.2 + (timingMetaGame G).u₂ p.1 p.2) = maxSurplus G
    rw [finMax_timing_prod_val]
    simp only [timingMetaGame_constant_sum, max_self]
  have hcf := rose2_closed_form (timingMetaGame G)
  have hpar := rose2_pareto G
  rw [hcf.1, hcf.2, h1, h2, hM]
  exact ⟨by linarith, by linarith⟩

end EndogenousTiming

end Rati.Bargaining
