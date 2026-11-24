/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.ROSE

/-!
# Extensions of the ROSE Value: Weighted ROSE, Exact Perturbation Cone, and Payoff Dominance

This module develops four structural extensions and exact boundary theorems beyond Diffractor's
Post 4 (*Threat-Resistant Bargaining Megapost*), completely `ℝ`-free over any linearly ordered
field `R`:

1. **§1 Strengthened 2-Player Payoff Dominance**:
   * `rose2_half_surplus_sandwich` & `_strict`: Under `u₂ ≤ u₁`, we have
     `initROSE₂ G ≤ maxSurplus G / 2 ≤ initROSE₁ G` (and strictly for `<`).
   * `rose2_initiative_payoff_dominance`: Payoff Dominance holds for **both individual initiative
     games** separately (`yieldROSE₂ G ≤ initROSE₁ G` and `initROSE₂ G ≤ yieldROSE₁ G`).
   * `rose2_quantitative_payoff_dominance`: If `c ≤ u₁ - u₂` everywhere, then
     `c ≤ rose2₁ G - rose2₂ G`.

2. **§2 Weighted / Asymmetric-Priority ROSE Values (`weightedRoseVal`)**:
   * Defines `weightedRoseVal G w i = ∑_{σ ∈ S_n} w σ * initVal G σ (σ.symm i)` for an arbitrary
     ordering distribution `w : Equiv.Perm (Fin n) → R`.
   * Proves `weightedRoseVal_uniform` (recovers `roseVal`) and transfers every per-ordering axiom
     — **Pareto, Linearity, Positive Scaling, Shift-Invariance, Lipschitz Continuity, Surjective /
     Redundancy Invariance, Unified Perturbation Invariance (Threat-Resistance & Money-Redundancy),
     Null Player, Maximin Dominance, Sub-Max**, and **2-player Payoff Dominance** — to *every*
     probability distribution `w` over player orderings.

3. **§3 Exact Characterization of the Non-Extortionate Perturbation Cone**:
   * `inPerturbCone i₀ δ`: `∀ S, i₀ ∈ S → ∑_{j ∈ S} δ j ≤ 0`.
   * **`inPerturbCone_iff_posPart_sum_le`**: Exact closed form
     `inPerturbCone i₀ δ ↔ δ i₀ + ∑_{j ≠ i₀} max (δ j) 0 ≤ 0` — a side-action by `i₀` is
     universally ROSE-invariant iff the total positive gifts it gives to others never exceed `i₀`'s
     own cost `-δ i₀`.
   * **`roseVal_singlePerturb_invariant_iff`**: Exact `↔` theorem showing that adding a
     single-player side-action `{noop ↦ 0, act ↦ δ}` for `i₀` leaves `roseVal` invariant on all
     games (even just the zero game) **if and only if** `inPerturbCone i₀ δ`.

4. **§4 Complete Resolution of `N`-Player Payoff Dominance (Sharp Boundary)**:
   * **`roseVal_symmetric_const_payoff_dominance`**: For arbitrary `n`, symmetric agency plus a
     constant nonnegative payoff gap `c ≥ 0` implies `roseVal G q + c = roseVal G p`.
   * **`roseVal_three_passive_sym_payoff_dominance`**: For `n = 3`, if player `2` is passive
     (`Subsingleton (G.A 2)`), players `0` and `1` have symmetric causal agency
     (`U (swap01 x) k = U x k`), and `U x 1 ≤ U x 0` everywhere, then `roseVal G 1 ≤ roseVal G 0`.
   * **`roseVal_bystander_violates_payoff_dominance`** (Sharpness — dropping symmetric agency):
     A 3-player, 2-outcome game with passive players `0, 2` where `U x 0 = U x 1 + 1` strictly
     everywhere, yet `roseVal G 0 = 11 / 2 < 9 = roseVal G 1`.
   * **`roseVal_fullSym3_violates_payoff_dominance`** (Sharpness — dropping passive third player):
     A 3-player `Bool³` game where `U (b, a, c) k = U (a, b, c) k` identically for ALL three
     players AND `U x 1 < U x 0` strictly everywhere, yet
     `roseVal G 0 = 91 < 275 / 3 = roseVal G 1`.
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Strengthened 2-Player Payoff Dominance -/

section TwoPlayerStrengthened

variable {A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Half-Surplus Sandwich for 2-Player ROSE**:
If `G.u₂ a b ≤ G.u₁ a b` for all `a, b`, then `initROSE₂ G ≤ maxSurplus G / 2 ≤ initROSE₁ G`. -/
theorem rose2_half_surplus_sandwich (G : TwoPlayerGame A B R)
    (hdom : ∀ a b, G.u₂ a b ≤ G.u₁ a b) :
    initROSE₂ G ≤ maxSurplus G / 2 ∧ maxSurplus G / 2 ≤ initROSE₁ G := by
  constructor
  · refine finMax_le_iff.mpr fun b₀ => ?_
    rcases finMax_exists (fun a => G.u₁ a b₀ + G.u₂ a b₀) with ⟨a₀, ha₀⟩
    have hS2 : extractSurp₂ G b₀ ≤ G.u₂ a₀ b₀ := by
      unfold extractSurp₂
      rw [ha₀]
      linarith [le_finMax (fun a => G.u₁ a b₀) a₀]
    have hM : G.u₁ a₀ b₀ + G.u₂ a₀ b₀ ≤ maxSurplus G :=
      le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a₀, b₀)
    have h12 := hdom a₀ b₀
    linarith
  · rcases finMax_exists (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) with ⟨⟨a₀, b₀⟩, hM⟩
    have hsum_eq : finMax (fun b => G.u₁ a₀ b + G.u₂ a₀ b) = maxSurplus G := by
      apply le_antisymm
      · exact finMax_le_iff.mpr fun b =>
          le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a₀, b)
      · unfold maxSurplus
        rw [hM]
        exact le_finMax (fun b => G.u₁ a₀ b + G.u₂ a₀ b) b₀
    have hu2_le : finMax (fun b => G.u₂ a₀ b) ≤ maxSurplus G / 2 := by
      refine finMax_le_iff.mpr fun b => ?_
      have hM' : G.u₁ a₀ b + G.u₂ a₀ b ≤ maxSurplus G :=
        le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a₀, b)
      have h12 := hdom a₀ b
      linarith
    have hS1 : maxSurplus G / 2 ≤ extractSurp₁ G a₀ := by
      unfold extractSurp₁
      rw [hsum_eq]
      linarith
    exact le_trans hS1 (le_finMax (extractSurp₁ G) a₀)

/-- Strict Half-Surplus Sandwich: `u₂ < u₁` everywhere implies
`initROSE₂ G < maxSurplus G / 2 < initROSE₁ G`. -/
theorem rose2_half_surplus_sandwich_strict (G : TwoPlayerGame A B R)
    (hdom : ∀ a b, G.u₂ a b < G.u₁ a b) :
    initROSE₂ G < maxSurplus G / 2 ∧ maxSurplus G / 2 < initROSE₁ G := by
  constructor
  · rcases finMax_exists (extractSurp₂ G) with ⟨b₀, hb₀⟩
    unfold initROSE₂
    rw [hb₀]
    rcases finMax_exists (fun a => G.u₁ a b₀ + G.u₂ a b₀) with ⟨a₀, ha₀⟩
    have hS2 : extractSurp₂ G b₀ ≤ G.u₂ a₀ b₀ := by
      unfold extractSurp₂
      rw [ha₀]
      linarith [le_finMax (fun a => G.u₁ a b₀) a₀]
    have hM : G.u₁ a₀ b₀ + G.u₂ a₀ b₀ ≤ maxSurplus G :=
      le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a₀, b₀)
    have h12 := hdom a₀ b₀
    linarith
  · rcases finMax_exists (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) with ⟨⟨a₀, b₀⟩, hM⟩
    have hsum_eq : finMax (fun b => G.u₁ a₀ b + G.u₂ a₀ b) = maxSurplus G := by
      apply le_antisymm
      · exact finMax_le_iff.mpr fun b =>
          le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a₀, b)
      · unfold maxSurplus
        rw [hM]
        exact le_finMax (fun b => G.u₁ a₀ b + G.u₂ a₀ b) b₀
    rcases finMax_exists (fun b => G.u₂ a₀ b) with ⟨b₁, hb₁⟩
    have hu2_lt : finMax (fun b => G.u₂ a₀ b) < maxSurplus G / 2 := by
      rw [hb₁]
      have hM' : G.u₁ a₀ b₁ + G.u₂ a₀ b₁ ≤ maxSurplus G :=
        le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a₀, b₁)
      have h12 := hdom a₀ b₁
      linarith
    have hS1 : maxSurplus G / 2 < extractSurp₁ G a₀ := by
      unfold extractSurp₁
      rw [hsum_eq]
      linarith
    exact lt_of_lt_of_le hS1 (le_finMax (extractSurp₁ G) a₀)

/-- **Per-Ordering 2-Player Payoff Dominance**:
Under `u₂ ≤ u₁` everywhere, Payoff Dominance holds in **both** individual 2-player initiative
games: Alice beats Bob whether Alice has initiative (`yieldROSE₂ G ≤ initROSE₁ G`) or Bob has
initiative (`initROSE₂ G ≤ yieldROSE₁ G`)! -/
theorem rose2_initiative_payoff_dominance (G : TwoPlayerGame A B R)
    (hdom : ∀ a b, G.u₂ a b ≤ G.u₁ a b) :
    yieldROSE₂ G ≤ initROSE₁ G ∧ initROSE₂ G ≤ yieldROSE₁ G := by
  have ⟨h2, h1⟩ := rose2_half_surplus_sandwich G hdom
  unfold yieldROSE₁ yieldROSE₂
  exact ⟨by linarith, by linarith⟩

/-- **Quantitative 2-Player Payoff Dominance**:
If Player 1 outscores Player 2 by at least `c` in every outcome (`c ≤ u₁ - u₂`), then Player 1's
2-player ROSE value exceeds Player 2's by at least `c` (`c ≤ rose2₁ G - rose2₂ G`). -/
theorem rose2_quantitative_payoff_dominance (G : TwoPlayerGame A B R) {c : R}
    (hgap : ∀ a b, c ≤ G.u₁ a b - G.u₂ a b) :
    c ≤ rose2₁ G - rose2₂ G := by
  let G' : TwoPlayerGame A B R := ⟨fun a b => G.u₁ a b - c, G.u₂⟩
  have hdom : ∀ a b, G'.u₂ a b ≤ G'.u₁ a b := fun a b => by
    dsimp [G']; linarith [hgap a b]
  have hpd := rose2_payoff_dominance G' hdom
  have hM : maxSurplus G' = maxSurplus G - c := by
    unfold maxSurplus
    have heq : (fun p : A × B => G'.u₁ p.1 p.2 + G'.u₂ p.1 p.2) =
        fun p : A × B => (G.u₁ p.1 p.2 + G.u₂ p.1 p.2) + (-c) := by
      funext p; dsimp [G']; ring
    rw [heq, finMax_add_const]; ring
  have hI1 : initROSE₁ G' = initROSE₁ G - c := by
    unfold initROSE₁ extractSurp₁
    have heq :
        (fun a : A => finMax (fun b => G'.u₁ a b + G'.u₂ a b) - finMax (fun b => G'.u₂ a b)) =
        fun a : A =>
          (finMax (fun b => G.u₁ a b + G.u₂ a b) - finMax (fun b => G.u₂ a b)) + (-c) := by
      funext a
      have h1 : (fun b => G'.u₁ a b + G'.u₂ a b) =
          fun b => (G.u₁ a b + G.u₂ a b) + (-c) := by funext b; dsimp [G']; ring
      rw [h1, finMax_add_const]; dsimp [G']; ring
    rw [heq, finMax_add_const]; ring
  have hI2 : initROSE₂ G' = initROSE₂ G := by
    unfold initROSE₂ extractSurp₂
    congr 1; funext b
    have h1 : (fun a => G'.u₁ a b + G'.u₂ a b) =
        fun a => (G.u₁ a b + G.u₂ a b) + (-c) := by funext a; dsimp [G']; ring
    have h2 : (fun a => G'.u₁ a b) = fun a => G.u₁ a b + (-c) := by
      funext a; dsimp [G']; ring
    rw [h1, h2, finMax_add_const, finMax_add_const]; ring
  have hcf := rose2_closed_form G
  have hcf' := rose2_closed_form G'
  rw [hcf.1, hcf.2]
  rw [hcf'.1, hcf'.2, hM, hI1, hI2] at hpd
  linarith

end TwoPlayerStrengthened

/-! ### §2 Weighted / Asymmetric-Priority ROSE Values -/

section WeightedROSE

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Weighted / Asymmetric-Priority ROSE Value**:
Expectation of the initiative-game payoffs `initVal G σ` under an arbitrary weighting
`w : Equiv.Perm (Fin n) → R` over player priority orderings. Uniform weights `1 / n!` recover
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

/-- **2-Player Payoff Dominance holds for EVERY nonnegative ordering weight `w`**! -/
theorem weightedRoseVal_two_payoff_dominance {A B : Type u}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) (w : Equiv.Perm (Fin 2) → R)
    (hw0 : ∀ σ, 0 ≤ w σ) (hdom : ∀ a b, G.u₂ a b ≤ G.u₁ a b) :
    weightedRoseVal G.toNPlayer w 1 ≤ weightedRoseVal G.toNPlayer w 0 := by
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
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by decide
  have ⟨hpd1, hpd2⟩ := rose2_initiative_payoff_dominance G hdom
  unfold weightedRoseVal
  rw [huniv, Finset.sum_pair hne, Finset.sum_pair hne]
  have hs10 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := rfl
  have hs11 : (1 : Equiv.Perm (Fin 2)).symm 1 = 1 := rfl
  have hsws0 : sw.symm 0 = 1 := by decide
  have hsws1 : sw.symm 1 = 0 := by decide
  rw [hs10, hs11, hsws0, hsws1, h1_init0, h1_init1, hsw_init0, hsw_init1]
  exact add_le_add (mul_le_mul_of_nonneg_left hpd1 (hw0 1))
    (mul_le_mul_of_nonneg_left hpd2 (hw0 sw))

end WeightedROSE

/-! ### §3 Exact Characterization of the Non-Extortionate Perturbation Cone -/

section PerturbationCone

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The **non-extortionate perturbation cone** for player `i₀`: every coalition containing `i₀`
experiences non-positive net perturbation `∑_{j ∈ S} δ j ≤ 0`. -/
def inPerturbCone (i₀ : Fin n) (δ : Fin n → R) : Prop :=
  ∀ S : Finset (Fin n), i₀ ∈ S → ∑ j ∈ S, δ j ≤ 0

/-- **Exact Closed Form of the Non-Extortionate Cone**:
`∀ S ∋ i₀, ∑_{j ∈ S} δ j ≤ 0` iff `δ i₀ + ∑_{j ≠ i₀} max (δ j) 0 ≤ 0` — i.e., the total
positive gifts given to other players never exceed player `i₀`'s own cost `-δ i₀`! -/
theorem inPerturbCone_iff_posPart_sum_le (i₀ : Fin n) (δ : Fin n → R) :
    inPerturbCone i₀ δ ↔ δ i₀ + ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0 ≤ 0 := by
  constructor
  · intro hcone
    let S : Finset (Fin n) := insert i₀ ((Finset.univ.erase i₀).filter (fun j => 0 < δ j))
    have hiS : i₀ ∈ S := Finset.mem_insert_self i₀ _
    have hnot : i₀ ∉ (Finset.univ.erase i₀).filter (fun j => 0 < δ j) := by
      simp
    have hsum : ∑ j ∈ S, δ j = δ i₀ + ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0 := by
      rw [Finset.sum_insert hnot, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hpos : 0 < δ j
      · simp [hpos, max_eq_left hpos.le]
      · push Not at hpos
        simp [not_lt.mpr hpos, max_eq_right hpos]
    rw [← hsum]
    exact hcone S hiS
  · intro hle S hiS
    rw [← Finset.add_sum_erase _ _ hiS]
    have h1 : ∑ j ∈ S.erase i₀, δ j ≤ ∑ j ∈ S.erase i₀, max (δ j) 0 :=
      Finset.sum_le_sum fun j _ => le_max_left _ _
    have h2 : ∑ j ∈ S.erase i₀, max (δ j) 0 ≤ ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset_erase i₀ (Finset.subset_univ S))
        (fun j _ _ => le_max_right _ _)
    linarith

/-- Single-player optional perturbation action type: player `i₀` has `.noop` and `.act rfl`,
while all other players `j ≠ i₀` have only `.noop`. -/
inductive SinglePerturbAct (i₀ j : Fin n) : Type
  | noop : SinglePerturbAct i₀ j
  | act (h : j = i₀) : SinglePerturbAct i₀ j
  deriving DecidableEq

instance (i₀ j : Fin n) : Nonempty (SinglePerturbAct i₀ j) := ⟨.noop⟩

instance (i₀ j : Fin n) : Fintype (SinglePerturbAct i₀ j) :=
  if h : j = i₀ then
    ⟨{.noop, .act h}, fun x => by
      cases x with
      | noop => simp
      | act h' => simp⟩
  else
    ⟨{.noop}, fun x => by
      cases x with
      | noop => simp
      | act h' => exact absurd h' h⟩

/-- Payoff perturbation associated with `SinglePerturbAct i₀`: `.noop` gives `0` and
`.act _` gives `δ`. -/
def singlePerturbDelta (i₀ : Fin n) (δ : Fin n → R) (j : Fin n) :
    SinglePerturbAct i₀ j → Fin n → R
  | .noop => fun _ => 0
  | .act _ => δ

/-- The trivial zero game on `n` players (`PUnit` actions, identically zero payoffs). -/
def zeroGame.{u} (n : ℕ) (R : Type*) [Zero R] : NPlayerGame.{_, u} n R where
  A _ := PUnit.{u + 1}
  U _ _ := 0

omit [IsStrictOrderedRing R] in
/-- When all players after position `0` in `σ` have subsingleton action spaces, `contextValAux`
at every step `b ≥ 1` collapses to the plain sum over `[a, b]`. -/
theorem contextValAux_singleMover (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n))
    (hsub : ∀ k : Fin n, 0 < k.val → Subsingleton (G.A (σ k))) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ), a ≤ n - 1 - r → 1 ≤ n - 1 - r →
      ∀ x : ∀ i, G.A i,
        contextValAux G σ a r hr x =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r),
            G.U x (σ j)
  | 0, hr, a, ha, hb1, x => by
    unfold contextValAux
    let b : Fin n := ⟨n - 1, by omega⟩
    have hsub_b : Subsingleton (G.A (σ b)) := hsub b (by dsimp [b]; omega)
    have hconst : ∀ v : G.A (σ b),
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x (σ b) v) (σ k)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val), G.U x (σ k) := by
      intro v
      have hupd : Function.update x (σ b) v = x := by
        funext j
        by_cases hj : j = σ b
        · subst hj; exact Subsingleton.elim _ _
        · exact Function.update_of_ne hj _ _
      rw [hupd]
    change finMax (fun v : G.A (σ b) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x (σ b) v) (σ k)) = _
    rw [show (fun v : G.A (σ b) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x (σ b) v) (σ k)) = _ from funext hconst, finMax_const]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  | r + 1, hr, a, ha, hb1, x => by
    unfold contextValAux
    let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
    have hsub_b : Subsingleton (G.A (σ b)) := hsub b (by dsimp [b]; omega)
    have hconst : ∀ v : G.A (σ b),
        contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
        contextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v) =
        contextValAux G σ a r (by omega) x - contextValAux G σ (n - 1 - r) r (by omega) x := by
      intro v
      have hupd : Function.update x (σ b) v = x := by
        funext j
        by_cases hj : j = σ b
        · subst hj; exact Subsingleton.elim _ _
        · exact Function.update_of_ne hj _ _
      rw [hupd]
    change finMax (fun v : G.A (σ b) =>
        contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
        contextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v)) = _
    rw [show (fun v : G.A (σ b) =>
        contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
        contextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v)) = _
        from funext hconst, finMax_const]
    rw [contextValAux_singleMover G σ hsub r (by omega) a (by omega) (by omega) x,
        contextValAux_singleMover G σ hsub r (by omega) (n - 1 - r) (by omega) (by omega) x]
    let bnext : Fin n := ⟨n - 1 - r, by omega⟩
    have hS1 : Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r) =
        insert bnext
          (Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, bnext]
      omega
    have hS2 : Finset.univ.filter (fun j : Fin n => n - 1 - r ≤ j.val ∧ j.val ≤ n - 1 - r) =
        {bnext} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, bnext]
      omega
    have hnot :
        bnext ∉ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bnext]; omega
    rw [hS1, hS2, Finset.sum_insert hnot, Finset.sum_singleton]
    ring

omit [IsStrictOrderedRing R] in
/-- When only `σ 0` has non-subsingleton actions, `prefixMax G σ k` (for `1 ≤ k ≤ n`) is simply
the maximum over all profiles `x` of the first-`k` coalition payoff sum `∑_{j < k} U x (σ j)`. -/
theorem prefixMax_singleMover (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n))
    (hsub : ∀ k : Fin n, 0 < k.val → Subsingleton (G.A (σ k)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    prefixMax G σ k =
      finMax (fun x : ∀ i, G.A i =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), G.U x (σ j)) := by
  by_cases hkn_eq : k = n
  · rw [hkn_eq, prefixMax_top G σ (by omega)]
    congr 1; funext x
    have hf : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
      ext j; simp
    rw [hf]
    exact (Equiv.sum_comp σ (fun i => G.U x i)).symm
  · have hklt : k < n := by omega
    unfold prefixMax
    have hcond : 0 < k ∧ k ≤ n := ⟨by omega, hkn⟩
    simp only [hcond, and_self, ↓reduceDIte]
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      have h0 : (1 : ℕ) - 1 = 0 := rfl
      have hsub1 : ∀ x : ∀ i, G.A i,
          contextVal G σ 0 ⟨0, by omega⟩ x =
            finMax (fun y : ∀ i, G.A i => G.U y (σ ⟨0, by omega⟩)) := by
        intro x
        unfold contextVal
        let r' := n - 2
        have hr' : n - 1 - 0 = r' + 1 := by omega
        have haux : contextValAux G σ 0 (n - 1 - 0) (by omega) x =
            finMax (fun v : G.A (σ ⟨0, by omega⟩) =>
              contextValAux G σ 0 r' (by omega) (Function.update x (σ ⟨0, by omega⟩) v) -
              contextValAux G σ (n - 1 - r') r' (by omega)
                (Function.update x (σ ⟨0, by omega⟩) v)) := by
          have h1 : ∀ (m : ℕ) (hm : m < n) (hm_eq : m = r' + 1)
              (p : Fin n) (hp : p = ⟨n - 1 - (r' + 1), by omega⟩),
              contextValAux G σ 0 m hm x =
              finMax (fun v : G.A (σ p) =>
                contextValAux G σ 0 r' (by omega) (Function.update x (σ p) v) -
                contextValAux G σ (n - 1 - r') r' (by omega) (Function.update x (σ p) v)) := by
            intro m hm hm_eq p hp; subst hm_eq; subst hp; rfl
          exact h1 (n - 1 - 0) (by omega) hr' ⟨0, by omega⟩ (by ext; dsimp [r']; omega)
        rw [haux]
        have hfn : (fun v : G.A (σ ⟨0, by omega⟩) =>
            contextValAux G σ 0 r' (by omega) (Function.update x (σ ⟨0, by omega⟩) v) -
            contextValAux G σ (n - 1 - r') r' (by omega)
              (Function.update x (σ ⟨0, by omega⟩) v)) =
            fun v : G.A (σ ⟨0, by omega⟩) =>
              G.U (Function.update x (σ ⟨0, by omega⟩) v) (σ ⟨0, by omega⟩) := by
          funext v
          rw [contextValAux_singleMover G σ hsub r' (by omega) 0 (by omega) (by omega),
              contextValAux_singleMover G σ hsub r' (by omega) (n - 1 - r') (by omega) (by omega)]
          have hS0 : Finset.univ.filter (fun j : Fin n => 0 ≤ j.val ∧ j.val ≤ n - 1 - r') =
              {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff, r']; omega
          have hS1 : Finset.univ.filter
              (fun j : Fin n => n - 1 - r' ≤ j.val ∧ j.val ≤ n - 1 - r') = {⟨1, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, r']; omega
          have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h =>
            Nat.zero_ne_one (congrArg Fin.val h)
          rw [hS0, hS1, Finset.sum_pair hne01, Finset.sum_singleton]
          ring
        rw [hfn]
        have hsurj : Function.Surjective (fun v : G.A (σ ⟨0, by omega⟩) =>
            Function.update x (σ ⟨0, by omega⟩) v) := by
          intro y
          refine ⟨y (σ ⟨0, by omega⟩), funext fun j => ?_⟩
          by_cases hj : j = σ ⟨0, by omega⟩
          · subst hj; simp
          · dsimp only
            rw [Function.update_of_ne hj]
            have hne0 : (σ.symm j).val > 0 := by
              by_contra hle
              have hz : σ.symm j = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_not_pos hle)
              exact hj (by simpa [hz] using (Equiv.apply_symm_apply σ j).symm)
            have : Subsingleton (G.A j) := by
              have h := hsub (σ.symm j) hne0
              rwa [Equiv.apply_symm_apply] at h
            exact Subsingleton.elim _ _
        exact finMax_comp_surj (fun y => G.U y (σ ⟨0, by omega⟩)) hsurj
      have hconst : (fun x : ∀ i, G.A i => contextVal G σ 0 ⟨0, by omega⟩ x) =
          fun _ => finMax (fun y : ∀ i, G.A i => G.U y (σ ⟨0, by omega⟩)) :=
        funext hsub1
      rw [show (fun x : ∀ i, G.A i => contextVal G σ 0 ⟨1 - 1, by omega⟩ x) =
          fun x : ∀ i, G.A i => contextVal G σ 0 ⟨0, by omega⟩ x from rfl, hconst, finMax_const]
      congr 1; funext y
      have hf : Finset.univ.filter (fun j : Fin n => j.val < 1) = {⟨0, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hf, Finset.sum_singleton]
    · have hk2 : 2 ≤ k := by omega
      congr 1; funext x
      unfold contextVal
      rw [contextValAux_singleMover G σ hsub (n - 1 - (k - 1)) (by omega) 0 (by omega) (by omega) x]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- **Exact Perturbation-Cone Characterization (`roseVal_singlePerturb_invariant_iff`)**:
Offering player `i₀` a single optional side-action `{noop ↦ 0, act ↦ δ}` leaves the ROSE value
invariant across all `n`-player games **if and only if** `δ` lies in the non-extortionate cone
`inPerturbCone i₀ δ` (`∀ S ∋ i₀, ∑_{j ∈ S} δ j ≤ 0`, equivalently
`δ i₀ + ∑_{j ≠ i₀} max (δ j) 0 ≤ 0`). -/
theorem roseVal_singlePerturb_invariant_iff.{u} (i₀ : Fin n) (δ : Fin n → R) :
    (∀ (G : NPlayerGame.{_, u} n R) (k : Fin n),
        roseVal (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)) k = roseVal G k) ↔
      inPerturbCone i₀ δ := by
  constructor
  · intro hinv
    by_contra hnot
    unfold inPerturbCone at hnot
    push Not at hnot
    rcases hnot with ⟨S₀, hi₀S₀, hS₀_pos⟩
    let G0 : NPlayerGame.{_, u} n R := zeroGame.{u} n R
    let G' : NPlayerGame n R :=
      G0.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)
    have hG0_zero : ∀ k : Fin n, roseVal G0 k = 0 := fun k =>
      roseVal_nullPlayer G0 k (fun _ => rfl)
    have hG'_zero : ∀ k : Fin n, roseVal G' k = 0 := fun k => by
      rw [hinv G0 k, hG0_zero k]
    have hU'_val : ∀ (x : ∀ j, G'.A j) (k : Fin n),
        G'.U x k = singlePerturbDelta i₀ δ i₀ (x i₀).2 k := by
      intro x k
      change (0 : R) + ∑ j : Fin n, singlePerturbDelta i₀ δ j (x j).2 k = _
      rw [zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, singlePerturbDelta i₀ δ j (x j).2 k = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        cases hd : (x j).2 with
        | noop => rfl
        | act h => exact absurd h hne
      rw [hrest, add_zero]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ i₀)
    -- Case 1: grand-coalition sum `∑_j δ j > 0` violates Pareto (`roseVal_pareto`).
    by_cases hgrand : 0 < ∑ j : Fin n, δ j
    · have hpar := roseVal_pareto G' hn_pos
      have hsum0 : ∑ k : Fin n, roseVal G' k = 0 :=
        Finset.sum_eq_zero fun k _ => hG'_zero k
      rw [hsum0] at hpar
      let x_act : ∀ j, G'.A j := fun j =>
        (PUnit.unit, if h : j = i₀ then .act h else .noop)
      have hle : ∑ k : Fin n, G'.U x_act k ≤
          finMax (fun x : ∀ j, G'.A j => ∑ k : Fin n, G'.U x k) :=
        le_finMax (fun x : ∀ j, G'.A j => ∑ k : Fin n, G'.U x k) x_act
      have hval : ∑ k : Fin n, G'.U x_act k = ∑ k : Fin n, δ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hU'_val]
        simp [x_act, singlePerturbDelta]
      rw [← hpar, hval] at hle
      linarith
    · -- Case 2: `∑_j δ j ≤ 0`, so `S* = {i₀} ∪ {j | δ j > 0}` misses some `j₀` with `δ j₀ < 0`!
      push Not at hgrand
      let Sstar : Finset (Fin n) :=
        insert i₀ ((Finset.univ.erase i₀).filter (fun j => 0 < δ j))
      have hi₀Sstar : i₀ ∈ Sstar := Finset.mem_insert_self i₀ _
      have hSstar_pos : 0 < ∑ j ∈ Sstar, δ j := by
        have hle : ∑ j ∈ S₀, δ j ≤ ∑ j ∈ Sstar, δ j := by
          rw [← Finset.add_sum_erase _ _ hi₀S₀, ← Finset.add_sum_erase _ _ hi₀Sstar]
          have hSstar_er : Sstar.erase i₀ = (Finset.univ.erase i₀).filter (fun j => 0 < δ j) := by
            ext j; simp [Sstar]
          rw [hSstar_er]
          have h1 : ∑ j ∈ S₀.erase i₀, δ j ≤ ∑ j ∈ S₀.erase i₀, max (δ j) 0 :=
            Finset.sum_le_sum fun j _ => le_max_left _ _
          have h2 : ∑ j ∈ S₀.erase i₀, max (δ j) 0 ≤
              ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset_erase i₀ (Finset.subset_univ S₀))
              (fun j _ _ => le_max_right _ _)
          have h3 : ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0 =
              ∑ j ∈ (Finset.univ.erase i₀).filter (fun j => 0 < δ j), δ j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hp : 0 < δ j
            · simp [hp, max_eq_left hp.le]
            · push Not at hp; simp [not_lt.mpr hp, max_eq_right hp]
          linarith
        linarith
      have hex_neg : ∃ j₀ : Fin n, j₀ ∉ Sstar ∧ δ j₀ < 0 := by
        by_contra hall
        push Not at hall
        have hcompl : 0 ≤ ∑ j ∈ Finset.univ \ Sstar, δ j :=
          Finset.sum_nonneg fun j hj => hall j (Finset.mem_sdiff.mp hj).2
        have hsplit : ∑ j ∈ Sstar, δ j + ∑ j ∈ Finset.univ \ Sstar, δ j = ∑ j : Fin n, δ j := by
          rw [add_comm]
          exact Finset.sum_sdiff (Finset.subset_univ Sstar)
        linarith
      rcases hex_neg with ⟨j₀, hj₀_not, hj₀_neg⟩
      have hj₀_ne : j₀ ≠ i₀ := fun h => hj₀_not (h ▸ hi₀Sstar)
      -- Every ordering gives `j₀` at most `maxPayoff G' j₀ = 0`.
      have hmax_j0 : maxPayoff G' j₀ ≤ 0 := by
        unfold maxPayoff
        refine finMax_le_iff.mpr fun x => ?_
        rw [hU'_val]
        cases (x i₀).2 with
        | noop => simp [singlePerturbDelta]
        | act _ => exact hj₀_neg.le
      have hall_le0 : ∀ σ : Equiv.Perm (Fin n), initVal G' σ (σ.symm j₀) ≤ 0 := fun σ => by
        have h := initVal_le_max G' σ (σ.symm j₀)
        rw [Equiv.apply_symm_apply] at h
        exact le_trans h hmax_j0
      -- Construct an ordering `σ*` starting with `i₀`, then `Sstar.erase i₀`, then `j₀`, then rest.
      let A1 : Finset (Fin n) := Sstar.erase i₀
      let A2 : Finset (Fin n) := Finset.univ \ insert j₀ Sstar
      let m : ℕ := A1.card
      have hm_lt : m + 1 < n := by
        have hcard_ins : (insert j₀ Sstar).card = m + 2 := by
          rw [Finset.card_insert_of_notMem hj₀_not]
          have h1 := Finset.card_erase_add_one hi₀Sstar
          dsimp [m, A1]; omega
        have hle : (insert j₀ Sstar).card ≤ n := by
          simpa using Finset.card_le_univ (insert j₀ Sstar)
        omega
      have hA2_card : A2.card = n - (m + 2) := by
        have hcard_ins : (insert j₀ Sstar).card = m + 2 := by
          rw [Finset.card_insert_of_notMem hj₀_not]
          have h1 := Finset.card_erase_add_one hi₀Sstar
          dsimp [m, A1]; omega
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hcard_ins]
      let e1 : Fin m ≃ {x : Fin n // x ∈ A1} := (Fintype.equivFinOfCardEq (by simp [m])).symm
      let e2 : Fin (n - (m + 2)) ≃ {x : Fin n // x ∈ A2} :=
        (Fintype.equivFinOfCardEq (by simp [hA2_card])).symm
      let g : Fin n → Fin n := fun k =>
        if _h0 : k.val = 0 then i₀
        else if h1 : k.val - 1 < m then (e1 ⟨k.val - 1, h1⟩).1
        else if _h2 : k.val = m + 1 then j₀
        else (e2 ⟨k.val - (m + 2), by have := k.isLt; omega⟩).1
      have hg_inj : Function.Injective g := by
        intro a b hab
        have hmem_A1 : ∀ (k : Fin n) (h0 : k.val ≠ 0) (h1 : k.val - 1 < m), g k ∈ A1 := by
          intro k h0 h1; simp [g, h0, h1]
        have hmem_A2 : ∀ (k : Fin n) (h0 : k.val ≠ 0) (h1 : ¬ k.val - 1 < m) (h2 : k.val ≠ m + 1),
            g k ∈ A2 := by
          intro k h0 h1 h2; simp [g, h0, h1, h2]
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
        · exact Fin.ext (by omega)
        · exfalso
          have hga : g a = i₀ := by simp [g, ha0]
          by_cases hb1 : b.val - 1 < m
          · have := hmem_A1 b hb0 hb1
            rw [← hab, hga] at this; exact (Finset.mem_erase.mp this).1 rfl
          · by_cases hb2 : b.val = m + 1
            · have hgb : g b = j₀ := by simp [g, hb2]
              exact hj₀_ne (hgb ▸ hab ▸ hga)
            · have := hmem_A2 b hb0 hb1 hb2; rw [← hab, hga] at this
              exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_of_mem hi₀Sstar)
        · exfalso
          have hgb : g b = i₀ := by simp [g, hb0]
          by_cases ha1 : a.val - 1 < m
          · have := hmem_A1 a ha0 ha1
            rw [hab, hgb] at this; exact (Finset.mem_erase.mp this).1 rfl
          · by_cases ha2 : a.val = m + 1
            · have hga : g a = j₀ := by simp [g, ha2]
              exact hj₀_ne (hga ▸ hab.symm ▸ hgb)
            · have := hmem_A2 a ha0 ha1 ha2; rw [hab, hgb] at this
              exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_of_mem hi₀Sstar)
        · by_cases ha1 : a.val - 1 < m <;> by_cases hb1 : b.val - 1 < m
          · simp only [g, ha0, hb0, ha1, hb1, ↓reduceDIte] at hab
            have heq := e1.injective (Subtype.ext hab)
            exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
          · exfalso
            have hm1 := hmem_A1 a ha0 ha1
            by_cases hb2 : b.val = m + 1
            · have hgb : g b = j₀ := by simp [g, hb2]
              rw [hab, hgb] at hm1
              exact hj₀_not (Finset.mem_of_mem_erase hm1)
            · have hm2 := hmem_A2 b hb0 hb1 hb2
              rw [← hab] at hm2
              exact (Finset.mem_sdiff.mp hm2).2
                (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hm1))
          · exfalso
            have hm1 := hmem_A1 b hb0 hb1
            by_cases ha2 : a.val = m + 1
            · have hga : g a = j₀ := by simp [g, ha2]
              rw [← hab, hga] at hm1
              exact hj₀_not (Finset.mem_of_mem_erase hm1)
            · have hm2 := hmem_A2 a ha0 ha1 ha2
              rw [hab] at hm2
              exact (Finset.mem_sdiff.mp hm2).2
                (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hm1))
          · by_cases ha2 : a.val = m + 1 <;> by_cases hb2 : b.val = m + 1
            · exact Fin.ext (by omega)
            · exfalso
              have hga : g a = j₀ := by simp [g, ha2]
              have hm2 := hmem_A2 b hb0 hb1 hb2
              rw [← hab, hga] at hm2
              exact (Finset.mem_sdiff.mp hm2).2 (Finset.mem_insert_self j₀ Sstar)
            · exfalso
              have hgb : g b = j₀ := by simp [g, hb2]
              have hm2 := hmem_A2 a ha0 ha1 ha2
              rw [hab, hgb] at hm2
              exact (Finset.mem_sdiff.mp hm2).2 (Finset.mem_insert_self j₀ Sstar)
            · simp only [g, ha0, hb0, ha1, hb1, ha2, hb2, ↓reduceDIte] at hab
              have heq := e2.injective (Subtype.ext hab)
              exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      let σstar : Equiv.Perm (Fin n) :=
        Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      have hσ0 : σstar ⟨0, hn_pos⟩ = i₀ := by simp [σstar, g]
      have hσ_j0 : σstar ⟨m + 1, hm_lt⟩ = j₀ := by
        simp [σstar, g]
      have hsub_G' : ∀ k : Fin n, 0 < k.val → Subsingleton (G'.A (σstar k)) := by
        intro k hk
        have hne : σstar k ≠ i₀ := fun h => by
          have h1 := σstar.injective (h.trans hσ0.symm)
          have h2 : k.val = 0 := congrArg Fin.val h1
          omega
        refine ⟨fun a b => Prod.ext (by cases a.1; cases b.1; rfl) ?_⟩
        cases ha : a.2 <;> cases hb : b.2
        · rfl
        · exact absurd (by assumption) hne
        · exact absurd (by assumption) hne
        · exact absurd (by assumption) hne
      -- Image of `{k | k.val < m + 1}` under `σstar` is `Sstar`!
      have himg_Sstar : (Finset.univ.filter (fun k : Fin n => k.val < m + 1)).image σstar =
          Sstar := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩
          by_cases hk0 : k.val = 0
          · have : k = ⟨0, hn_pos⟩ := Fin.ext hk0
            rw [this, hσ0]; exact hi₀Sstar
          · have hk1 : k.val - 1 < m := by omega
            have hmem : g k ∈ A1 := by simp [g, hk0, hk1]
            exact Finset.mem_of_mem_erase hmem
        · intro hy
          by_cases hy0 : y = i₀
          · exact ⟨⟨0, hn_pos⟩, Nat.zero_lt_succ m, by rw [hσ0, hy0]⟩
          · have hyA1 : y ∈ A1 := Finset.mem_erase.mpr ⟨hy0, hy⟩
            let idx := e1.symm ⟨y, hyA1⟩
            have hidx_lt : idx.val < m := idx.isLt
            refine ⟨⟨idx.val + 1, by omega⟩, Nat.succ_lt_succ hidx_lt, ?_⟩
            change g ⟨idx.val + 1, by omega⟩ = y
            simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
              hidx_lt, ↓reduceDIte, Fin.eta]
            exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hyA1⟩)
      have hp1 : prefixMax G' σstar (m + 1) = ∑ j ∈ Sstar, δ j := by
        rw [prefixMax_singleMover G' σstar hsub_G' (by omega) (by omega)]
        have hfn : ∀ x : ∀ j, G'.A j,
            (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m + 1), G'.U x (σstar k)) =
              match (x i₀).2 with
              | .noop => 0
              | .act _ => ∑ j ∈ Sstar, δ j := by
          intro x
          have hsum_img :
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m + 1), G'.U x (σstar k) =
                ∑ j ∈ Sstar, G'.U x j := by
            rw [← himg_Sstar, Finset.sum_image (fun a _ b _ h => σstar.injective h)]
          rw [hsum_img]
          cases hd : (x i₀).2 with
          | noop =>
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [hU'_val, hd]; rfl
          | act _ =>
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hU'_val, hd]; rfl
        apply le_antisymm
        · refine finMax_le_iff.mpr fun x => ?_
          rw [hfn x]
          cases (x i₀).2 with
          | noop => exact hSstar_pos.le
          | act _ => exact le_rfl
        · let x_act : ∀ j, G'.A j := fun j => (PUnit.unit, if h : j = i₀ then .act h else .noop)
          have hle := le_finMax (fun x : ∀ j, G'.A j =>
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m + 1), G'.U x (σstar k)) x_act
          rw [hfn x_act] at hle
          simpa [x_act] using hle
      have hp2 : prefixMax G' σstar (m + 2) < ∑ j ∈ Sstar, δ j := by
        rw [prefixMax_singleMover G' σstar hsub_G' (by omega) (by omega)]
        have hfilt : Finset.univ.filter (fun k : Fin n => k.val < m + 2) =
            insert ⟨m + 1, hm_lt⟩ (Finset.univ.filter (fun k : Fin n => k.val < m + 1)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨m + 1, hm_lt⟩ : Fin n) ∉
            Finset.univ.filter (fun k : Fin n => k.val < m + 1) := by simp
        rcases finMax_exists (fun x : ∀ j, G'.A j =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m + 2), G'.U x (σstar k)) with ⟨x, hx⟩
        rw [hx, hfilt, Finset.sum_insert hnot, hσ_j0]
        have hsum_img :
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m + 1), G'.U x (σstar k) =
              ∑ j ∈ Sstar, G'.U x j := by
          rw [← himg_Sstar, Finset.sum_image (fun a _ b _ h => σstar.injective h)]
        rw [hsum_img]
        cases hd : (x i₀).2 with
        | noop =>
          have h1 : G'.U x j₀ = 0 := by rw [hU'_val, hd]; rfl
          have h2 : ∑ j ∈ Sstar, G'.U x j = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [hU'_val, hd]; rfl
          rw [h1, h2, add_zero]; exact hSstar_pos
        | act _ =>
          have h1 : G'.U x j₀ = δ j₀ := by rw [hU'_val, hd]; rfl
          have h2 : ∑ j ∈ Sstar, G'.U x j = ∑ j ∈ Sstar, δ j :=
            Finset.sum_congr rfl fun j _ => by rw [hU'_val, hd]; rfl
          rw [h1, h2]; linarith
      have hstrict : initVal G' σstar (σstar.symm j₀) < 0 := by
        have hsymm : σstar.symm j₀ = ⟨m + 1, hm_lt⟩ := by
          apply σstar.injective; rw [Equiv.apply_symm_apply, hσ_j0]
        rw [hsymm]
        unfold initVal
        change prefixMax G' σstar (m + 2) - prefixMax G' σstar (m + 1) < 0
        linarith
      -- Average of nonpositive terms with one strictly negative term is `< 0`, contradicting `= 0`!
      have hsum_lt : ∑ σ : Equiv.Perm (Fin n), initVal G' σ (σ.symm j₀) < 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σstar)]
        have hrest : ∑ σ ∈ Finset.univ.erase σstar, initVal G' σ (σ.symm j₀) ≤ 0 :=
          Finset.sum_nonpos fun σ _ => hall_le0 σ
        linarith
      have hfact_pos : (0 : R) < (Nat.factorial n : R) := by
        exact_mod_cast Nat.factorial_pos n
      have hrose_lt : roseVal G' j₀ < 0 := by
        unfold roseVal
        exact div_neg_of_neg_of_pos hsum_lt hfact_pos
      linarith [hG'_zero j₀]
  · intro hcone G k
    refine roseVal_perturb_invariance G (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)
      (fun j => ⟨.noop, fun _ => rfl⟩) (fun j d S hjS => ?_) k
    cases d with
    | noop => simp [singlePerturbDelta]
    | act h =>
      exact hcone S (h ▸ hjS)

end PerturbationCone

/-! ### §4 Complete Resolution of `N`-Player Payoff Dominance -/

section NPlayerPayoffDominance

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Theorem 4A — Symmetric + Constant-Gap Payoff Dominance (Arbitrary `n`)**:
If swapping players `p` and `q` via `e` is a symmetry of `G` up to a constant shift `c ≥ 0`
favoring `p`, then `roseVal G p = roseVal G q + c` (hence `roseVal G q ≤ roseVal G p`). -/
theorem roseVal_symmetric_const_payoff_dominance (G : NPlayerGame n R)
    (p q : Fin n) (hpq : p ≠ q) (c : R) (hc : 0 ≤ c)
    (e : ∀ j, G.A (Equiv.swap p q j) ≃ G.A j)
    (hUp : ∀ x : ∀ j, G.A j, G.U (fun j => e j (x (Equiv.swap p q j))) p = G.U x q + c)
    (hUq : ∀ x : ∀ j, G.A j, G.U (fun j => e j (x (Equiv.swap p q j))) q = G.U x p - c)
    (hUk : ∀ (x : ∀ j, G.A j) (k : Fin n), k ≠ p → k ≠ q →
      G.U (fun j => e j (x (Equiv.swap p q j))) k = G.U x k) :
    roseVal G p = roseVal G q + c ∧ roseVal G q ≤ roseVal G p := by
  let shiftVec : Fin n → R := fun j => if j = p then -c else 0
  let G0 : NPlayerGame n R := G.shift shiftVec
  let τ : Equiv.Perm (Fin n) := Equiv.swap p q
  have hτ_symm : τ.symm = τ := Equiv.symm_swap p q
  let e' : ∀ j, G0.A (τ.symm j) ≃ G0.A j := fun j =>
    (Equiv.cast (congrArg G.A (congrFun (congrArg DFunLike.coe hτ_symm) j))).trans (e j)
  have hpush_eq : ∀ x : ∀ j, G.A j,
      (fun j => e' j (x (τ.symm j))) = fun j => e j (x (Equiv.swap p q j)) := by
    intro x
    funext j
    simp only [e']
    rfl
  have hU0 : ∀ (x : ∀ j, G0.A j) (i : Fin n),
      G0.U (fun j => e' j (x (τ.symm j))) (τ i) = G0.U x i := by
    intro x i
    change G.U (fun j => e' j (x (τ.symm j))) (τ i) + shiftVec (τ i) = G.U x i + shiftVec i
    rw [hpush_eq x]
    by_cases hip : i = p
    · subst hip
      have hτp : τ i = q := Equiv.swap_apply_left i q
      rw [hτp, hUq x]
      simp only [shiftVec, ↓reduceIte, hpq.symm]
      ring
    · by_cases hiq : i = q
      · subst hiq
        have hτq : τ i = p := Equiv.swap_apply_right p i
        rw [hτq, hUp x]
        simp only [shiftVec, ↓reduceIte, hpq.symm]
        ring
      · have hτk : τ i = i := Equiv.swap_apply_of_ne_of_ne hip hiq
        rw [hτk, hUk x i hip hiq]
  have hsym := roseVal_symmetric G0 τ e' hU0 q
  have hτq : τ q = p := Equiv.swap_apply_right p q
  rw [hτq] at hsym
  have hsp : roseVal G0 p = roseVal G p - c := by
    have h := roseVal_shift G shiftVec p
    simp only [shiftVec, ↓reduceIte] at h
    linarith
  have hsq : roseVal G0 q = roseVal G q := by
    have h := roseVal_shift G shiftVec q
    simp only [shiftVec, hpq.symm, ↓reduceIte, add_zero] at h
    exact h
  have heq : roseVal G p = roseVal G q + c := by linarith
  exact ⟨heq, by linarith⟩

/-- **Theorem 4B — Passive-Third-Party Symmetric-Agency Payoff Dominance (`n = 3`)**:
In any 3-player game where player `2` has a trivial action space (`Subsingleton (G.A 2)`),
players `0` and `1` have symmetric causal agency (action bijection `e : G.A 0 ≃ G.A 1` such that
swapping their actions leaves ALL three payoffs unchanged), and `G.U x 1 ≤ G.U x 0` everywhere,
we have `roseVal G 1 ≤ roseVal G 0`! -/
theorem roseVal_three_passive_sym_payoff_dominance (G : NPlayerGame 3 R)
    [Subsingleton (G.A 2)]
    (e : G.A 0 ≃ G.A 1)
    (hsym : ∀ (x : ∀ i, G.A i) (k : Fin 3),
      G.U (fun i =>
        match i with
        | ⟨0, _⟩ => e.symm (x 1)
        | ⟨1, _⟩ => e (x 0)
        | ⟨2, _⟩ => x 2) k = G.U x k)
    (hdom : ∀ x, G.U x 1 ≤ G.U x 0) :
    roseVal G 1 ≤ roseVal G 0 := by
  let c₀ : G.A 2 := Classical.arbitrary (G.A 2)
  let mkP : G.A 0 → G.A 1 → (∀ i, G.A i) := fun a b i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c₀
  have hmkP_ext : ∀ x : ∀ i, G.A i, mkP (x 0) (x 1) = x := by
    intro x; funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => exact Subsingleton.elim (c₀ : G.A 2) (x 2)
  have hmk_upd01 : ∀ (x : ∀ i, G.A i) (a : G.A 0) (b : G.A 1),
      Function.update (Function.update x 0 a) 1 b = mkP a b := by
    intro x a b
    rw [← hmkP_ext (Function.update (Function.update x 0 a) 1 b)]
    simp
  have hmk_upd10 : ∀ (x : ∀ i, G.A i) (a : G.A 0) (b : G.A 1),
      Function.update (Function.update x 1 b) 0 a = mkP a b := by
    intro x a b
    rw [← hmkP_ext (Function.update (Function.update x 1 b) 0 a)]
    simp
  have hmk_upd1 : ∀ (x : ∀ i, G.A i) (b : G.A 1),
      Function.update x 1 b = mkP (x 0) b := by
    intro x b
    rw [← hmkP_ext (Function.update x 1 b)]
    simp
  have hmk_upd0 : ∀ (x : ∀ i, G.A i) (a : G.A 0),
      Function.update x 0 a = mkP a (x 1) := by
    intro x a
    rw [← hmkP_ext (Function.update x 0 a)]
    simp
  have hmkP_surj : Function.Surjective (fun p : G.A 0 × G.A 1 => mkP p.1 p.2) :=
    fun x => ⟨(x 0, x 1), hmkP_ext x⟩
  have hsym_mk : ∀ (a : G.A 0) (b : G.A 1) (k : Fin 3),
      G.U (mkP (e.symm b) (e a)) k = G.U (mkP a b) k := by
    intro a b k
    have h := hsym (mkP a b) k
    have hfun : (fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => e.symm (mkP a b 1)
        | ⟨1, _⟩ => e (mkP a b 0)
        | ⟨2, _⟩ => mkP a b 2) = mkP (e.symm b) (e a) := by
      funext i; fin_cases i <;> rfl
    rwa [hfun] at h
  -- Embed the 2-player `(0, 1)` subgame `G01` to reuse `rose2_initiative_payoff_dominance`!
  let G01 : TwoPlayerGame (G.A 0) (G.A 1) R :=
    ⟨fun a b => G.U (mkP a b) 0, fun a b => G.U (mkP a b) 1⟩
  have hdom01 : ∀ a b, G01.u₂ a b ≤ G01.u₁ a b := fun a b => hdom (mkP a b)
  have ⟨hpd_01, hpd_10⟩ := rose2_initiative_payoff_dominance G01 hdom01
  have hpd_init : initROSE₂ G01 ≤ initROSE₁ G01 := by
    have ⟨h1, h2⟩ := rose2_half_surplus_sandwich G01 hdom01; linarith
  -- Evaluate `initVal G σ` on all 6 permutations of `Fin 3`, paired by `swap 0 1`!
  let σ012 : Equiv.Perm (Fin 3) := 1
  let σ102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ201 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  let σ210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let σ021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ120 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have huniv3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {σ012, σ102, σ201, σ210, σ021, σ120} := by decide
  -- Helper: compute `contextValAux` for any `σ` when `σ 2 = 2` (passive last player!).
  have h_last2_ctx1 : ∀ (σ : Equiv.Perm (Fin 3)) (h2 : σ 2 = 2) (a : ℕ) (ha : a ≤ 1)
      (x : ∀ i, G.A i),
      contextValAux G σ a 1 (by omega) x =
        finMax (fun v : G.A (σ 1) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val ∧ k.val ≤ 1),
            G.U (Function.update x (σ 1) v) (σ k)) := by
    intro σ h2 a ha x
    unfold contextValAux
    change finMax (fun v : G.A (σ 1) =>
        finMax (fun w : G.A (σ 2) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
            G.U (Function.update (Function.update x (σ 1) v) (σ 2) w) (σ k)) -
        finMax (fun w : G.A (σ 2) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ 1) v) (σ 2) w) (σ k))) = _
    congr 1; funext v
    have : Subsingleton (G.A (σ 2)) := h2.symm ▸ inferInstance
    have hupd_id : ∀ w : G.A (σ 2),
        Function.update (Function.update x (σ 1) v) (σ 2) w = Function.update x (σ 1) v := by
      intro w; funext j
      by_cases hj : j = σ 2
      · subst hj; exact Subsingleton.elim _ _
      · exact Function.update_of_ne hj _ _
    simp only [hupd_id, finMax_const]
    have hS1 : Finset.univ.filter (fun k : Fin 3 => a ≤ k.val) =
        insert (2 : Fin 3) (Finset.univ.filter (fun k : Fin 3 => a ≤ k.val ∧ k.val ≤ 1)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hS2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hnot : (2 : Fin 3) ∉ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val ∧ k.val ≤ 1) := by
      simp
    rw [hS1, hS2, Finset.sum_insert hnot, Finset.sum_singleton]
    ring
  -- Helper: `prefixMax` values for `σ012 = (0, 1, 2)` and `σ102 = (1, 0, 2)`:
  have h012_p1 : prefixMax G σ012 1 = initROSE₁ G01 := by
    let x₀ : ∀ i, G.A i := Classical.arbitrary _
    have hiz := initVal_zero_eq G (by omega) σ012 x₀
    unfold initVal at hiz
    have hpm0 : prefixMax G σ012 0 = 0 := rfl
    rw [hpm0, sub_zero] at hiz
    rw [hiz]
    change contextValAux G σ012 0 2 (by omega) x₀ = initROSE₁ G01
    unfold contextValAux initROSE₁ extractSurp₁
    change finMax (fun a : G.A 0 =>
        contextValAux G σ012 0 1 (by omega) (Function.update x₀ 0 a) -
        contextValAux G σ012 1 1 (by omega) (Function.update x₀ 0 a)) = _
    congr 1; funext a
    rw [h_last2_ctx1 σ012 rfl 0 (by omega), h_last2_ctx1 σ012 rfl 1 (by omega)]
    have hf01 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val ∧ k.val ≤ 1) = {0, 1} := by decide
    have hf11 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val ∧ k.val ≤ 1) = {1} := by decide
    simp only [hf01, hf11, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton]
    change finMax (fun b : G.A 1 =>
        G.U (Function.update (Function.update x₀ 0 a) 1 b) 0 +
        G.U (Function.update (Function.update x₀ 0 a) 1 b) 1) -
      finMax (fun b : G.A 1 =>
        G.U (Function.update (Function.update x₀ 0 a) 1 b) 1) = _
    simp only [hmk_upd01]; rfl
  have h012_p2 : prefixMax G σ012 2 = maxSurplus G01 := by
    unfold prefixMax contextVal maxSurplus
    change finMax (fun x : ∀ i, G.A i => contextValAux G σ012 0 1 (by omega) x) = _
    have hfun : (fun x : ∀ i, G.A i => contextValAux G σ012 0 1 (by omega) x) =
        fun x : ∀ i, G.A i => finMax (fun b : G.A 1 => G01.u₁ (x 0) b + G01.u₂ (x 0) b) := by
      funext x
      rw [h_last2_ctx1 σ012 rfl 0 (by omega) x]
      have hf01 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val ∧ k.val ≤ 1) = {0, 1} := by decide
      simp only [hf01, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      congr 1; funext b
      change G.U (Function.update x 1 b) 0 + G.U (Function.update x 1 b) 1 = _
      rw [hmk_upd1 x b]
    rw [hfun]
    apply le_antisymm
    · refine finMax_le_iff.mpr fun x => finMax_le_iff.mpr fun b => ?_
      exact le_finMax (fun p : G.A 0 × G.A 1 => G01.u₁ p.1 p.2 + G01.u₂ p.1 p.2) (x 0, b)
    · refine finMax_le_iff.mpr fun p => ?_
      exact le_trans (le_finMax (fun b => G01.u₁ p.1 b + G01.u₂ p.1 b) p.2)
        (le_finMax (fun x : ∀ i, G.A i => finMax (fun b => G01.u₁ (x 0) b + G01.u₂ (x 0) b))
          (mkP p.1 p.2))
  have h102_p1 : prefixMax G σ102 1 = initROSE₂ G01 := by
    let x₀ : ∀ i, G.A i := Classical.arbitrary _
    have hiz := initVal_zero_eq G (by omega) σ102 x₀
    unfold initVal at hiz
    have hpm0 : prefixMax G σ102 0 = 0 := rfl
    rw [hpm0, sub_zero] at hiz
    rw [hiz]
    change contextValAux G σ102 0 2 (by omega) x₀ = initROSE₂ G01
    unfold contextValAux initROSE₂ extractSurp₂
    have h102_0 : σ102 0 = 1 := by decide
    have h102_1 : σ102 1 = 0 := by decide
    have h102_2 : σ102 2 = 2 := by decide
    change finMax (fun b : G.A (σ102 0) =>
        contextValAux G σ102 0 1 (by omega) (Function.update x₀ (σ102 0) b) -
        contextValAux G σ102 1 1 (by omega) (Function.update x₀ (σ102 0) b)) = _
    have hcast : ∀ b : G.A 1,
        contextValAux G σ102 0 1 (by omega) (Function.update x₀ 1 b) -
        contextValAux G σ102 1 1 (by omega) (Function.update x₀ 1 b) =
        finMax (fun a : G.A 0 => G01.u₁ a b + G01.u₂ a b) -
          finMax (fun a : G.A 0 => G01.u₁ a b) := by
      intro b
      rw [h_last2_ctx1 σ102 h102_2 0 (by omega), h_last2_ctx1 σ102 h102_2 1 (by omega)]
      have hf01 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val ∧ k.val ≤ 1) = {0, 1} := by decide
      have hf11 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val ∧ k.val ≤ 1) = {1} := by decide
      simp only [hf01, hf11, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton]
      have h1 : finMax (fun v : G.A (σ102 1) =>
          G.U (Function.update (Function.update x₀ 1 b) (σ102 1) v) (σ102 0) +
          G.U (Function.update (Function.update x₀ 1 b) (σ102 1) v) (σ102 1)) =
          finMax (fun a : G.A 0 => G01.u₁ a b + G01.u₂ a b) := by
        rw [h102_1, h102_0]
        congr 1; funext a; rw [hmk_upd10]; exact add_comm _ _
      have h2 : finMax (fun v : G.A (σ102 1) =>
          G.U (Function.update (Function.update x₀ 1 b) (σ102 1) v) (σ102 1)) =
          finMax (fun a : G.A 0 => G01.u₁ a b) := by
        rw [h102_1]
        congr 1; funext a; rw [hmk_upd10]
      rw [h1, h2]
    rw [h102_0]
    exact congrArg finMax (funext hcast)
  have h102_p2 : prefixMax G σ102 2 = maxSurplus G01 := by
    unfold prefixMax contextVal maxSurplus
    have h102_0 : σ102 0 = 1 := by decide
    have h102_1 : σ102 1 = 0 := by decide
    have h102_2 : σ102 2 = 2 := by decide
    change finMax (fun x : ∀ i, G.A i => contextValAux G σ102 0 1 (by omega) x) = _
    have hfun : (fun x : ∀ i, G.A i => contextValAux G σ102 0 1 (by omega) x) =
        fun x : ∀ i, G.A i => finMax (fun a : G.A 0 => G01.u₁ a (x 1) + G01.u₂ a (x 1)) := by
      funext x
      rw [h_last2_ctx1 σ102 h102_2 0 (by omega) x]
      have hf01 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val ∧ k.val ≤ 1) = {0, 1} := by decide
      simp only [hf01, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      rw [h102_1, h102_0]
      congr 1; funext a
      rw [hmk_upd0]; exact add_comm _ _
    rw [hfun]
    apply le_antisymm
    · refine finMax_le_iff.mpr fun x => finMax_le_iff.mpr fun a => ?_
      exact le_finMax (fun p : G.A 0 × G.A 1 => G01.u₁ p.1 p.2 + G01.u₂ p.1 p.2) (a, x 1)
    · refine finMax_le_iff.mpr fun p => ?_
      exact le_trans (le_finMax (fun a => G01.u₁ a p.2 + G01.u₂ a p.2) p.1)
        (le_finMax (fun x : ∀ i, G.A i => finMax (fun a => G01.u₁ a (x 1) + G01.u₂ a (x 1)))
          (mkP p.1 p.2))
  -- Pair 1: `(0, 1, 2)` and `(1, 0, 2)`!
  have hpair1 : initVal G σ012 (σ012.symm 1) + initVal G σ102 (σ102.symm 1) ≤
      initVal G σ012 (σ012.symm 0) + initVal G σ102 (σ102.symm 0) := by
    have hs1 : σ012.symm 0 = 0 := rfl
    have hs2 : σ012.symm 1 = 1 := rfl
    have hs3 : σ102.symm 0 = 1 := by decide
    have hs4 : σ102.symm 1 = 0 := by decide
    rw [hs1, hs2, hs3, hs4]
    unfold initVal
    change (prefixMax G σ012 2 - prefixMax G σ012 1) +
        (prefixMax G σ102 1 - prefixMax G σ102 0) ≤
      (prefixMax G σ012 1 - prefixMax G σ012 0) +
        (prefixMax G σ102 2 - prefixMax G σ102 1)
    have hpm0a : prefixMax G σ012 0 = 0 := rfl
    have hpm0b : prefixMax G σ102 0 = 0 := rfl
    rw [hpm0a, hpm0b, h012_p1, h012_p2, h102_p1, h102_p2]
    linarith
  -- Total 3-player surplus `M3`:
  let M3 : R := finMax (fun x : ∀ i, G.A i => ∑ i : Fin 3, G.U x i)
  -- Helper quantity `K_A` and `K_B` for the other two pairs!
  let KA : R := finMax (fun a : G.A 0 =>
    finMax (fun b : G.A 1 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
    finMax (fun b : G.A 1 => G.U (mkP a b) 1))
  let KB : R := finMax (fun b : G.A 1 =>
    finMax (fun a : G.A 0 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
    finMax (fun a : G.A 0 => G.U (mkP a b) 0))
  have hKB_le_KA : KB ≤ KA := by
    unfold KB KA
    rw [← finMax_comp_surj
      (fun b : G.A 1 =>
        finMax (fun a : G.A 0 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
        finMax (fun a : G.A 0 => G.U (mkP a b) 0)) e.surjective]
    refine finMax_mono fun a => ?_
    have h1 : finMax (fun a' : G.A 0 =>
        G.U (mkP a' (e a)) 0 + G.U (mkP a' (e a)) 1 + G.U (mkP a' (e a)) 2) =
        finMax (fun b : G.A 1 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) := by
      rw [← finMax_comp_surj
        (fun a' : G.A 0 => G.U (mkP a' (e a)) 0 + G.U (mkP a' (e a)) 1 + G.U (mkP a' (e a)) 2)
        e.symm.surjective]
      congr 1; funext b
      rw [hsym_mk a b 0, hsym_mk a b 1, hsym_mk a b 2]
    have h2 : finMax (fun b : G.A 1 => G.U (mkP a b) 1) ≤
        finMax (fun a' : G.A 0 => G.U (mkP a' (e a)) 0) := by
      rw [← finMax_comp_surj (fun a' : G.A 0 => G.U (mkP a' (e a)) 0) e.symm.surjective]
      refine finMax_mono fun b => ?_
      rw [hsym_mk a b 0]
      exact hdom (mkP a b)
    linarith
  -- Also `LA ≥ LB` for `(0, 2, 1)` vs `(1, 2, 0)`:
  let LA : R := finMax (fun a : G.A 0 =>
    finMax (fun b : G.A 1 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
    finMax (fun b : G.A 1 => G.U (mkP a b) 1 + G.U (mkP a b) 2))
  let LB : R := finMax (fun b : G.A 1 =>
    finMax (fun a : G.A 0 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
    finMax (fun a : G.A 0 => G.U (mkP a b) 0 + G.U (mkP a b) 2))
  have hLB_le_LA : LB ≤ LA := by
    unfold LB LA
    rw [← finMax_comp_surj
      (fun b : G.A 1 =>
        finMax (fun a : G.A 0 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
        finMax (fun a : G.A 0 => G.U (mkP a b) 0 + G.U (mkP a b) 2)) e.surjective]
    refine finMax_mono fun a => ?_
    have h1 : finMax (fun a' : G.A 0 =>
        G.U (mkP a' (e a)) 0 + G.U (mkP a' (e a)) 1 + G.U (mkP a' (e a)) 2) =
        finMax (fun b : G.A 1 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) := by
      rw [← finMax_comp_surj
        (fun a' : G.A 0 => G.U (mkP a' (e a)) 0 + G.U (mkP a' (e a)) 1 + G.U (mkP a' (e a)) 2)
        e.symm.surjective]
      congr 1; funext b
      rw [hsym_mk a b 0, hsym_mk a b 1, hsym_mk a b 2]
    have h2 : finMax (fun b : G.A 1 => G.U (mkP a b) 1 + G.U (mkP a b) 2) ≤
        finMax (fun a' : G.A 0 => G.U (mkP a' (e a)) 0 + G.U (mkP a' (e a)) 2) := by
      rw [← finMax_comp_surj
        (fun a' : G.A 0 => G.U (mkP a' (e a)) 0 + G.U (mkP a' (e a)) 2) e.symm.surjective]
      refine finMax_mono fun b => ?_
      rw [hsym_mk a b 0, hsym_mk a b 2]
      linarith [hdom (mkP a b)]
    linarith
  -- Pair 2: `σ201 = (2, 0, 1)` and `σ210 = (2, 1, 0)`!
  have h201_vals : initVal G σ201 1 = initROSE₁ G01 ∧ initVal G σ201 2 = M3 - KA := by
    have h201_0 : σ201 0 = 2 := by decide
    have h201_1 : σ201 1 = 0 := by decide
    have h201_2 : σ201 2 = 1 := by decide
    have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = {0, 1, 2} := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
    have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
    have hctx11 : ∀ x : ∀ i, G.A i, contextValAux G σ201 1 1 (by omega) x = initROSE₁ G01 := by
      intro x
      unfold contextValAux initROSE₁ extractSurp₁
      change finMax (fun v : G.A (σ201 1) =>
          finMax (fun w : G.A (σ201 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val),
            G.U (Function.update (Function.update x (σ201 1) v) (σ201 2) w) (σ201 k)) -
          finMax (fun w : G.A (σ201 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ201 1) v) (σ201 2) w) (σ201 k))) = _
      rw [h201_1, h201_2]
      simp only [hf1, hf2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton,
        h201_1, h201_2, hmk_upd01]
      rfl
    have hctx01 : ∀ x : ∀ i, G.A i, contextValAux G σ201 0 1 (by omega) x = KA := by
      intro x
      unfold contextValAux KA
      change finMax (fun v : G.A (σ201 1) =>
          finMax (fun w : G.A (σ201 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val),
            G.U (Function.update (Function.update x (σ201 1) v) (σ201 2) w) (σ201 k)) -
          finMax (fun w : G.A (σ201 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ201 1) v) (σ201 2) w) (σ201 k))) = _
      rw [h201_1, h201_2]
      have hsum012 : ∀ (y : ∀ i, G.A i),
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val), G.U y (σ201 k) =
            G.U y 0 + G.U y 1 + G.U y 2 := by
        intro y
        have hfull : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
        rw [hfull, Fin.sum_univ_three, h201_0, h201_1, h201_2]; ring
      simp only [hsum012, hf2, Finset.sum_singleton, h201_2, hmk_upd01]
    have hp1 : prefixMax G σ201 1 = KA - initROSE₁ G01 := by
      let x₀ : ∀ i, G.A i := Classical.arbitrary _
      have hiz := initVal_zero_eq G (by omega) σ201 x₀
      unfold initVal at hiz
      have hpm0 : prefixMax G σ201 0 = 0 := rfl
      rw [hpm0, sub_zero] at hiz
      rw [hiz]
      change contextValAux G σ201 0 2 (by omega) x₀ = KA - initROSE₁ G01
      unfold contextValAux
      simp only [hctx01, hctx11, finMax_const]
    have hp2 : prefixMax G σ201 2 = KA := by
      unfold prefixMax contextVal
      change finMax (fun x : ∀ i, G.A i => contextValAux G σ201 0 1 (by omega) x) = KA
      simp only [hctx01, finMax_const]
    have hp3 : prefixMax G σ201 3 = M3 := prefixMax_top G σ201 (by omega)
    unfold initVal
    change prefixMax G σ201 2 - prefixMax G σ201 1 = initROSE₁ G01 ∧
      prefixMax G σ201 3 - prefixMax G σ201 2 = M3 - KA
    rw [hp1, hp2, hp3]
    exact ⟨by ring, rfl⟩
  have h210_vals : initVal G σ210 1 = initROSE₂ G01 ∧ initVal G σ210 2 = M3 - KB := by
    have h210_0 : σ210 0 = 2 := by decide
    have h210_1 : σ210 1 = 1 := by decide
    have h210_2 : σ210 2 = 0 := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
    have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
    have hctx11 : ∀ x : ∀ i, G.A i, contextValAux G σ210 1 1 (by omega) x = initROSE₂ G01 := by
      intro x
      unfold contextValAux initROSE₂ extractSurp₂
      change finMax (fun v : G.A (σ210 1) =>
          finMax (fun w : G.A (σ210 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val),
            G.U (Function.update (Function.update x (σ210 1) v) (σ210 2) w) (σ210 k)) -
          finMax (fun w : G.A (σ210 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ210 1) v) (σ210 2) w) (σ210 k))) = _
      rw [h210_1, h210_2]
      simp only [hf1, hf2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton,
        h210_1, h210_2, hmk_upd10]
      congr 1; funext b; congr 1; congr 1; funext a; exact add_comm _ _
    have hctx01 : ∀ x : ∀ i, G.A i, contextValAux G σ210 0 1 (by omega) x = KB := by
      intro x
      unfold contextValAux KB
      change finMax (fun v : G.A (σ210 1) =>
          finMax (fun w : G.A (σ210 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val),
            G.U (Function.update (Function.update x (σ210 1) v) (σ210 2) w) (σ210 k)) -
          finMax (fun w : G.A (σ210 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ210 1) v) (σ210 2) w) (σ210 k))) = _
      rw [h210_1, h210_2]
      have hsum012 : ∀ (y : ∀ i, G.A i),
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val), G.U y (σ210 k) =
            G.U y 0 + G.U y 1 + G.U y 2 := by
        intro y
        have hfull : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
        rw [hfull, Fin.sum_univ_three, h210_0, h210_1, h210_2]; ring
      simp only [hsum012, hf2, Finset.sum_singleton, h210_2, hmk_upd10]
    have hp1 : prefixMax G σ210 1 = KB - initROSE₂ G01 := by
      let x₀ : ∀ i, G.A i := Classical.arbitrary _
      have hiz := initVal_zero_eq G (by omega) σ210 x₀
      unfold initVal at hiz
      have hpm0 : prefixMax G σ210 0 = 0 := rfl
      rw [hpm0, sub_zero] at hiz
      rw [hiz]
      change contextValAux G σ210 0 2 (by omega) x₀ = KB - initROSE₂ G01
      unfold contextValAux
      simp only [hctx01, hctx11, finMax_const]
    have hp2 : prefixMax G σ210 2 = KB := by
      unfold prefixMax contextVal
      change finMax (fun x : ∀ i, G.A i => contextValAux G σ210 0 1 (by omega) x) = KB
      simp only [hctx01, finMax_const]
    have hp3 : prefixMax G σ210 3 = M3 := prefixMax_top G σ210 (by omega)
    unfold initVal
    change prefixMax G σ210 2 - prefixMax G σ210 1 = initROSE₂ G01 ∧
      prefixMax G σ210 3 - prefixMax G σ210 2 = M3 - KB
    rw [hp1, hp2, hp3]
    exact ⟨by ring, rfl⟩
  have hpair2 : initVal G σ201 (σ201.symm 1) + initVal G σ210 (σ210.symm 1) ≤
      initVal G σ201 (σ201.symm 0) + initVal G σ210 (σ210.symm 0) := by
    have hs1 : σ201.symm 0 = 1 := by decide
    have hs2 : σ201.symm 1 = 2 := by decide
    have hs3 : σ210.symm 0 = 2 := by decide
    have hs4 : σ210.symm 1 = 1 := by decide
    rw [hs1, hs2, hs3, hs4, h201_vals.1, h201_vals.2, h210_vals.1, h210_vals.2]
    linarith
  -- Pair 3: `σ021 = (0, 2, 1)` and `σ120 = (1, 2, 0)`!
  have h021_vals : initVal G σ021 0 = LA ∧ initVal G σ021 2 = M3 - KA := by
    have h021_0 : σ021 0 = 0 := by decide
    have h021_1 : σ021 1 = 2 := by decide
    have h021_2 : σ021 2 = 1 := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
    have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
    have hsum012 : ∀ (y : ∀ i, G.A i),
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val), G.U y (σ021 k) =
          G.U y 0 + G.U y 1 + G.U y 2 := by
      intro y
      have hfull : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
      rw [hfull, Fin.sum_univ_three, h021_0, h021_1, h021_2]; ring
    have hctx01 : ∀ x : ∀ i, G.A i,
        contextValAux G σ021 0 1 (by omega) x =
          finMax (fun b : G.A 1 =>
            G.U (mkP (x 0) b) 0 + G.U (mkP (x 0) b) 1 + G.U (mkP (x 0) b) 2) -
          finMax (fun b : G.A 1 => G.U (mkP (x 0) b) 1) := by
      intro x
      unfold contextValAux
      change finMax (fun v : G.A (σ021 1) =>
          finMax (fun w : G.A (σ021 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val),
            G.U (Function.update (Function.update x (σ021 1) v) (σ021 2) w) (σ021 k)) -
          finMax (fun w : G.A (σ021 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ021 1) v) (σ021 2) w) (σ021 k))) = _
      rw [h021_1, h021_2]
      have hupd2 : ∀ c : G.A 2, Function.update x 2 c = x := fun c => by
        funext i; by_cases hi : i = 2
        · subst hi; exact Subsingleton.elim _ _
        · exact Function.update_of_ne hi _ _
      simp only [hupd2, finMax_const, hsum012, hf2, Finset.sum_singleton, h021_2, hmk_upd1]
    have hctx11 : ∀ x : ∀ i, G.A i,
        contextValAux G σ021 1 1 (by omega) x =
          finMax (fun b : G.A 1 => G.U (mkP (x 0) b) 1 + G.U (mkP (x 0) b) 2) -
          finMax (fun b : G.A 1 => G.U (mkP (x 0) b) 1) := by
      intro x
      unfold contextValAux
      change finMax (fun v : G.A (σ021 1) =>
          finMax (fun w : G.A (σ021 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val),
            G.U (Function.update (Function.update x (σ021 1) v) (σ021 2) w) (σ021 k)) -
          finMax (fun w : G.A (σ021 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ021 1) v) (σ021 2) w) (σ021 k))) = _
      rw [h021_1, h021_2]
      have hupd2 : ∀ c : G.A 2, Function.update x 2 c = x := fun c => by
        funext i; by_cases hi : i = 2
        · subst hi; exact Subsingleton.elim _ _
        · exact Function.update_of_ne hi _ _
      simp only [hupd2, finMax_const, hf1, hf2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
        Finset.sum_singleton, h021_1, h021_2, hmk_upd1]
      congr 1; congr 1; funext b; exact add_comm _ _
    have hp1 : initVal G σ021 0 = LA := by
      let x₀ : ∀ i, G.A i := Classical.arbitrary _
      change initVal G σ021 ⟨0, by omega⟩ = LA
      rw [initVal_zero_eq G (by omega) σ021 x₀]
      change contextValAux G σ021 0 2 (by omega) x₀ = LA
      unfold contextValAux LA
      change finMax (fun v : G.A (σ021 0) =>
          contextValAux G σ021 0 1 (by omega) (Function.update x₀ (σ021 0) v) -
          contextValAux G σ021 1 1 (by omega) (Function.update x₀ (σ021 0) v)) = _
      rw [h021_0]
      simp only [hctx01, hctx11, Function.update_self]
      congr 1; funext a; ring
    have hp2 : prefixMax G σ021 2 = KA := by
      unfold prefixMax contextVal KA
      change finMax (fun x : ∀ i, G.A i => contextValAux G σ021 0 1 (by omega) x) = _
      simp only [hctx01]
      exact finMax_comp_surj
        (fun a : G.A 0 =>
          finMax (fun b : G.A 1 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
          finMax (fun b : G.A 1 => G.U (mkP a b) 1))
        (fun a => ⟨mkP a (Classical.arbitrary _), rfl⟩)
    have hp3 : prefixMax G σ021 3 = M3 := prefixMax_top G σ021 (by omega)
    refine ⟨hp1, ?_⟩
    unfold initVal
    change prefixMax G σ021 3 - prefixMax G σ021 2 = M3 - KA
    rw [hp2, hp3]
  have h120_vals : initVal G σ120 0 = LB ∧ initVal G σ120 2 = M3 - KB := by
    have h120_0 : σ120 0 = 1 := by decide
    have h120_1 : σ120 1 = 2 := by decide
    have h120_2 : σ120 2 = 0 := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
    have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
    have hsum012 : ∀ (y : ∀ i, G.A i),
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val), G.U y (σ120 k) =
          G.U y 0 + G.U y 1 + G.U y 2 := by
      intro y
      have hfull : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
      rw [hfull, Fin.sum_univ_three, h120_0, h120_1, h120_2]; ring
    have hctx01 : ∀ x : ∀ i, G.A i,
        contextValAux G σ120 0 1 (by omega) x =
          finMax (fun a : G.A 0 =>
            G.U (mkP a (x 1)) 0 + G.U (mkP a (x 1)) 1 + G.U (mkP a (x 1)) 2) -
          finMax (fun a : G.A 0 => G.U (mkP a (x 1)) 0) := by
      intro x
      unfold contextValAux
      change finMax (fun v : G.A (σ120 1) =>
          finMax (fun w : G.A (σ120 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val),
            G.U (Function.update (Function.update x (σ120 1) v) (σ120 2) w) (σ120 k)) -
          finMax (fun w : G.A (σ120 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ120 1) v) (σ120 2) w) (σ120 k))) = _
      rw [h120_1, h120_2]
      have hupd2 : ∀ c : G.A 2, Function.update x 2 c = x := fun c => by
        funext i; by_cases hi : i = 2
        · subst hi; exact Subsingleton.elim _ _
        · exact Function.update_of_ne hi _ _
      simp only [hupd2, finMax_const, hsum012, hf2, Finset.sum_singleton, h120_2, hmk_upd0]
    have hctx11 : ∀ x : ∀ i, G.A i,
        contextValAux G σ120 1 1 (by omega) x =
          finMax (fun a : G.A 0 => G.U (mkP a (x 1)) 0 + G.U (mkP a (x 1)) 2) -
          finMax (fun a : G.A 0 => G.U (mkP a (x 1)) 0) := by
      intro x
      unfold contextValAux
      change finMax (fun v : G.A (σ120 1) =>
          finMax (fun w : G.A (σ120 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val),
            G.U (Function.update (Function.update x (σ120 1) v) (σ120 2) w) (σ120 k)) -
          finMax (fun w : G.A (σ120 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ120 1) v) (σ120 2) w) (σ120 k))) = _
      rw [h120_1, h120_2]
      have hupd2 : ∀ c : G.A 2, Function.update x 2 c = x := fun c => by
        funext i; by_cases hi : i = 2
        · subst hi; exact Subsingleton.elim _ _
        · exact Function.update_of_ne hi _ _
      simp only [hupd2, finMax_const, hf1, hf2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
        Finset.sum_singleton, h120_1, h120_2, hmk_upd0]
      congr 1; congr 1; funext a; exact add_comm _ _
    have hp1 : initVal G σ120 0 = LB := by
      let x₀ : ∀ i, G.A i := Classical.arbitrary _
      change initVal G σ120 ⟨0, by omega⟩ = LB
      rw [initVal_zero_eq G (by omega) σ120 x₀]
      change contextValAux G σ120 0 2 (by omega) x₀ = LB
      unfold contextValAux LB
      change finMax (fun v : G.A (σ120 0) =>
          contextValAux G σ120 0 1 (by omega) (Function.update x₀ (σ120 0) v) -
          contextValAux G σ120 1 1 (by omega) (Function.update x₀ (σ120 0) v)) = _
      rw [h120_0]
      simp only [hctx01, hctx11, Function.update_self]
      congr 1; funext b; ring
    have hp2 : prefixMax G σ120 2 = KB := by
      unfold prefixMax contextVal KB
      change finMax (fun x : ∀ i, G.A i => contextValAux G σ120 0 1 (by omega) x) = _
      simp only [hctx01]
      exact finMax_comp_surj
        (fun b : G.A 1 =>
          finMax (fun a : G.A 0 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
          finMax (fun a : G.A 0 => G.U (mkP a b) 0))
        (fun b => ⟨mkP (Classical.arbitrary _) b, rfl⟩)
    have hp3 : prefixMax G σ120 3 = M3 := prefixMax_top G σ120 (by omega)
    refine ⟨hp1, ?_⟩
    unfold initVal
    change prefixMax G σ120 3 - prefixMax G σ120 2 = M3 - KB
    rw [hp2, hp3]
  have hpair3 : initVal G σ021 (σ021.symm 1) + initVal G σ120 (σ120.symm 1) ≤
      initVal G σ021 (σ021.symm 0) + initVal G σ120 (σ120.symm 0) := by
    have hs1 : σ021.symm 0 = 0 := by decide
    have hs2 : σ021.symm 1 = 2 := by decide
    have hs3 : σ120.symm 0 = 2 := by decide
    have hs4 : σ120.symm 1 = 0 := by decide
    rw [hs1, hs2, hs3, hs4, h021_vals.1, h021_vals.2, h120_vals.1, h120_vals.2]
    linarith
  -- Sum all 3 pairs and divide by `3! = 6 > 0`!
  unfold roseVal
  have hfact_pos : (0 : R) < (Nat.factorial 3 : R) := by
    exact_mod_cast Nat.factorial_pos 3
  refine div_le_div_of_nonneg_right ?_ hfact_pos.le
  rw [huniv3]
  have hm1 : σ012 ∉ ({σ102, σ201, σ210, σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm2 : σ102 ∉ ({σ201, σ210, σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm3 : σ201 ∉ ({σ210, σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm4 : σ210 ∉ ({σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm5 : σ021 ∉ ({σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  simp only [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
    Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton]
  linarith

/-! #### Computable Evaluator for 3-Player `Bool³` Games over `ℚ` -/

private theorem finMax_bool_eq {α : Type*} [LinearOrder α] (f : Bool → α) :
    finMax f = max (f false) (f true) := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun b => ?_
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_finMax f false) (le_finMax f true)

private def maxBool3 (f : Bool → Bool → Bool → ℚ) : ℚ :=
  max (max (max (f false false false) (f false false true))
           (max (f false true false) (f false true true)))
      (max (max (f true false false) (f true false true))
           (max (f true true false) (f true true true)))

private def evalCtx3_0 (U : Bool → Bool → Bool → Fin 3 → ℚ)
    (p0 p1 p2 : Fin 3) (a : ℕ) (x : Fin 3 → Bool) : ℚ :=
  max (let x' := Function.update x p2 false
       (if a ≤ 0 then U (x' 0) (x' 1) (x' 2) p0 else 0) +
       (if a ≤ 1 then U (x' 0) (x' 1) (x' 2) p1 else 0) +
       (if a ≤ 2 then U (x' 0) (x' 1) (x' 2) p2 else 0))
      (let x' := Function.update x p2 true
       (if a ≤ 0 then U (x' 0) (x' 1) (x' 2) p0 else 0) +
       (if a ≤ 1 then U (x' 0) (x' 1) (x' 2) p1 else 0) +
       (if a ≤ 2 then U (x' 0) (x' 1) (x' 2) p2 else 0))

private def evalCtx3_1 (U : Bool → Bool → Bool → Fin 3 → ℚ)
    (p0 p1 p2 : Fin 3) (a : ℕ) (x : Fin 3 → Bool) : ℚ :=
  max (evalCtx3_0 U p0 p1 p2 a (Function.update x p1 false) -
       evalCtx3_0 U p0 p1 p2 2 (Function.update x p1 false))
      (evalCtx3_0 U p0 p1 p2 a (Function.update x p1 true) -
       evalCtx3_0 U p0 p1 p2 2 (Function.update x p1 true))

private def evalCtx3_2 (U : Bool → Bool → Bool → Fin 3 → ℚ)
    (p0 p1 p2 : Fin 3) (a : ℕ) (x : Fin 3 → Bool) : ℚ :=
  max (evalCtx3_1 U p0 p1 p2 a (Function.update x p0 false) -
       evalCtx3_1 U p0 p1 p2 1 (Function.update x p0 false))
      (evalCtx3_1 U p0 p1 p2 a (Function.update x p0 true) -
       evalCtx3_1 U p0 p1 p2 1 (Function.update x p0 true))

private def evalInit3 (U : Bool → Bool → Bool → Fin 3 → ℚ)
    (p0 p1 p2 : Fin 3) (b : Fin 3) : ℚ :=
  let mk : Bool → Bool → Bool → Fin 3 → Bool := fun a b c i =>
    match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
  let pmax1 := maxBool3 fun a b c => evalCtx3_2 U p0 p1 p2 0 (mk a b c)
  let pmax2 := maxBool3 fun a b c => evalCtx3_1 U p0 p1 p2 0 (mk a b c)
  let pmax3 := maxBool3 fun a b c => evalCtx3_0 U p0 p1 p2 0 (mk a b c)
  match b with
  | ⟨0, _⟩ => pmax1
  | ⟨1, _⟩ => pmax2 - pmax1
  | ⟨2, _⟩ => pmax3 - pmax2

private def evalRose3Bool (U : Bool → Bool → Bool → Fin 3 → ℚ) (i : Fin 3) : ℚ :=
  (evalInit3 U 0 1 2 (match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2) +
   evalInit3 U 1 0 2 (match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2) +
   evalInit3 U 2 0 1 (match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0) +
   evalInit3 U 2 1 0 (match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0) +
   evalInit3 U 0 2 1 (match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1) +
   evalInit3 U 1 2 0 (match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1)) / 6

private theorem finMax_pi3_bool_eq (f : (Fin 3 → Bool) → ℚ) :
    finMax f = maxBool3 (fun a b c => f (fun i =>
      match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c)) := by
  let mk : Bool → Bool → Bool → Fin 3 → Bool := fun a b c i =>
    match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
  unfold maxBool3
  apply le_antisymm
  · refine finMax_le_iff.mpr fun x => ?_
    have hx : x = mk (x 0) (x 1) (x 2) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [hx]
    dsimp only [mk]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> simp only [le_max_iff, le_refl, true_or, or_true]
  · exact max_le
      (max_le (max_le (le_finMax f _) (le_finMax f _))
              (max_le (le_finMax f _) (le_finMax f _)))
      (max_le (max_le (le_finMax f _) (le_finMax f _))
              (max_le (le_finMax f _) (le_finMax f _)))

private theorem roseVal_eq_evalRose3Bool (U : Bool → Bool → Bool → Fin 3 → ℚ) (i : Fin 3) :
    roseVal ⟨fun _ => Bool, fun x k => U (x 0) (x 1) (x 2) k⟩ i = evalRose3Bool U i := by
  let G : NPlayerGame 3 ℚ := ⟨fun _ => Bool, fun x k => U (x 0) (x 1) (x 2) k⟩
  have hctx0 : ∀ (σ : Equiv.Perm (Fin 3)) (a : ℕ) (x : Fin 3 → Bool),
      contextValAux G σ a 0 (by omega) x = evalCtx3_0 U (σ 0) (σ 1) (σ 2) a x := by
    intro σ a x
    unfold contextValAux evalCtx3_0
    change finMax (fun v : Bool =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
          G.U (Function.update x (σ 2) v) (σ k)) = _
    rw [finMax_bool_eq]
    have hsum : ∀ v : Bool,
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
          G.U (Function.update x (σ 2) v) (σ k) =
        (if a ≤ 0 then U (Function.update x (σ 2) v 0) (Function.update x (σ 2) v 1)
            (Function.update x (σ 2) v 2) (σ 0) else 0) +
        (if a ≤ 1 then U (Function.update x (σ 2) v 0) (Function.update x (σ 2) v 1)
            (Function.update x (σ 2) v 2) (σ 1) else 0) +
        (if a ≤ 2 then U (Function.update x (σ 2) v 0) (Function.update x (σ 2) v 1)
            (Function.update x (σ 2) v 2) (σ 2) else 0) := by
      intro v
      rw [Finset.sum_filter, Fin.sum_univ_three]
      rfl
    rw [hsum false, hsum true]
  have hctx1 : ∀ (σ : Equiv.Perm (Fin 3)) (a : ℕ) (x : Fin 3 → Bool),
      contextValAux G σ a 1 (by omega) x = evalCtx3_1 U (σ 0) (σ 1) (σ 2) a x := by
    intro σ a x
    unfold contextValAux evalCtx3_1
    change finMax (fun v : Bool =>
        contextValAux G σ a 0 (by omega) (Function.update x (σ 1) v) -
        contextValAux G σ 2 0 (by omega) (Function.update x (σ 1) v)) = _
    rw [finMax_bool_eq]
    simp only [hctx0]
  have hctx2 : ∀ (σ : Equiv.Perm (Fin 3)) (a : ℕ) (x : Fin 3 → Bool),
      contextValAux G σ a 2 (by omega) x = evalCtx3_2 U (σ 0) (σ 1) (σ 2) a x := by
    intro σ a x
    unfold contextValAux evalCtx3_2
    change finMax (fun v : Bool =>
        contextValAux G σ a 1 (by omega) (Function.update x (σ 0) v) -
        contextValAux G σ 1 1 (by omega) (Function.update x (σ 0) v)) = _
    rw [finMax_bool_eq]
    simp only [hctx1]
  have hinit : ∀ (σ : Equiv.Perm (Fin 3)) (b : Fin 3),
      initVal G σ b = evalInit3 U (σ 0) (σ 1) (σ 2) b := by
    intro σ b
    unfold initVal evalInit3
    have hp0 : prefixMax G σ 0 = 0 := rfl
    have hp1 : prefixMax G σ 1 = maxBool3 (fun a b c =>
        evalCtx3_2 U (σ 0) (σ 1) (σ 2) 0
          (fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c)) := by
      unfold prefixMax contextVal
      change finMax (fun x : Fin 3 → Bool => contextValAux G σ 0 2 (by omega) x) = _
      rw [finMax_pi3_bool_eq]
      simp only [hctx2]
    have hp2 : prefixMax G σ 2 = maxBool3 (fun a b c =>
        evalCtx3_1 U (σ 0) (σ 1) (σ 2) 0
          (fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c)) := by
      unfold prefixMax contextVal
      change finMax (fun x : Fin 3 → Bool => contextValAux G σ 0 1 (by omega) x) = _
      rw [finMax_pi3_bool_eq]
      simp only [hctx1]
    have hp3 : prefixMax G σ 3 = maxBool3 (fun a b c =>
        evalCtx3_0 U (σ 0) (σ 1) (σ 2) 0
          (fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c)) := by
      unfold prefixMax contextVal
      change finMax (fun x : Fin 3 → Bool => contextValAux G σ 0 0 (by omega) x) = _
      rw [finMax_pi3_bool_eq]
      simp only [hctx0]
    match b with
    | ⟨0, _⟩ => change prefixMax G σ 1 - prefixMax G σ 0 = _; rw [hp1, hp0, sub_zero]
    | ⟨1, _⟩ => change prefixMax G σ 2 - prefixMax G σ 1 = _; rw [hp2, hp1]
    | ⟨2, _⟩ => change prefixMax G σ 3 - prefixMax G σ 2 = _; rw [hp3, hp2]
  let σ012 : Equiv.Perm (Fin 3) := 1
  let σ102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ201 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  let σ210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let σ021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ120 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have huniv3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {σ012, σ102, σ201, σ210, σ021, σ120} := by decide
  have hm1 : σ012 ∉ ({σ102, σ201, σ210, σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm2 : σ102 ∉ ({σ201, σ210, σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm3 : σ201 ∉ ({σ210, σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm4 : σ210 ∉ ({σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm5 : σ021 ∉ ({σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  unfold roseVal evalRose3Bool
  change (∑ σ : Equiv.Perm (Fin 3), initVal G σ (σ.symm i)) / (Nat.factorial 3 : ℚ) = _
  rw [huniv3, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
    Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton]
  simp only [hinit]
  have hf3 : (Nat.factorial 3 : ℚ) = 6 := by norm_num [Nat.factorial]
  rw [hf3]
  have h012 : σ012 0 = 0 ∧ σ012 1 = 1 ∧ σ012 2 = 2 := by decide
  have h102 : σ102 0 = 1 ∧ σ102 1 = 0 ∧ σ102 2 = 2 := by decide
  have h201 : σ201 0 = 2 ∧ σ201 1 = 0 ∧ σ201 2 = 1 := by decide
  have h210 : σ210 0 = 2 ∧ σ210 1 = 1 ∧ σ210 2 = 0 := by decide
  have h021 : σ021 0 = 0 ∧ σ021 1 = 2 ∧ σ021 2 = 1 := by decide
  have h120 : σ120 0 = 1 ∧ σ120 1 = 2 ∧ σ120 2 = 0 := by decide
  simp only [h012, h102, h201, h210, h021, h120]
  have hs012 : σ012.symm 0 = 0 ∧ σ012.symm 1 = 1 ∧ σ012.symm 2 = 2 := by decide
  have hs102 : σ102.symm 0 = 1 ∧ σ102.symm 1 = 0 ∧ σ102.symm 2 = 2 := by decide
  have hs201 : σ201.symm 0 = 1 ∧ σ201.symm 1 = 2 ∧ σ201.symm 2 = 0 := by decide
  have hs210 : σ210.symm 0 = 2 ∧ σ210.symm 1 = 1 ∧ σ210.symm 2 = 0 := by decide
  have hs021 : σ021.symm 0 = 0 ∧ σ021.symm 1 = 2 ∧ σ021.symm 2 = 1 := by decide
  have hs120 : σ120.symm 0 = 2 ∧ σ120.symm 1 = 0 ∧ σ120.symm 2 = 1 := by decide
  match i with
  | ⟨0, _⟩ =>
    change (evalInit3 U 0 1 2 (σ012.symm 0) + (evalInit3 U 1 0 2 (σ102.symm 0) +
      (evalInit3 U 2 0 1 (σ201.symm 0) + (evalInit3 U 2 1 0 (σ210.symm 0) +
      (evalInit3 U 0 2 1 (σ021.symm 0) + evalInit3 U 1 2 0 (σ120.symm 0)))))) / 6 = _
    simp only [hs012, hs102, hs201, hs210, hs021, hs120]; ring
  | ⟨1, _⟩ =>
    change (evalInit3 U 0 1 2 (σ012.symm 1) + (evalInit3 U 1 0 2 (σ102.symm 1) +
      (evalInit3 U 2 0 1 (σ201.symm 1) + (evalInit3 U 2 1 0 (σ210.symm 1) +
      (evalInit3 U 0 2 1 (σ021.symm 1) + evalInit3 U 1 2 0 (σ120.symm 1)))))) / 6 = _
    simp only [hs012, hs102, hs201, hs210, hs021, hs120]; ring
  | ⟨2, _⟩ =>
    change (evalInit3 U 0 1 2 (σ012.symm 2) + (evalInit3 U 1 0 2 (σ102.symm 2) +
      (evalInit3 U 2 0 1 (σ201.symm 2) + (evalInit3 U 2 1 0 (σ210.symm 2) +
      (evalInit3 U 0 2 1 (σ021.symm 2) + evalInit3 U 1 2 0 (σ120.symm 2)))))) / 6 = _
    simp only [hs012, hs102, hs201, hs210, hs021, hs120]; ring

/-! #### Sharp Counterexample 1: Asymmetric Agency / Bystander Externality (`U_0 = U_1 + 1`) -/

/-- Action spaces for the 3-player bystander externality game: Alice (`0`) and Charlie (`2`) are
passive (`Unit`), while Bob (`1`) chooses `false` (`default`) or `true` (`help`). -/
def BystanderAct : Fin 3 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => Bool
  | ⟨2, _⟩ => Unit

instance (i : Fin 3) : Fintype (BystanderAct i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype Unit)
  | ⟨1, _⟩ => inferInstanceAs (Fintype Bool)
  | ⟨2, _⟩ => inferInstanceAs (Fintype Unit)

instance (i : Fin 3) : Nonempty (BystanderAct i) :=
  match i with
  | ⟨0, _⟩ => ⟨()⟩
  | ⟨1, _⟩ => ⟨false⟩
  | ⟨2, _⟩ => ⟨()⟩

/-- Helper extracting Bob's choice in `BystanderAct`. -/
def bystanderChoice (x : ∀ i, BystanderAct i) : Bool := x ⟨1, by omega⟩

/-- Raw payoff table for `bystanderGame` (`false = default`, `true = help`). -/
def bystanderPayoff (b : Bool) (i : Fin 3) : ℚ :=
  match b, i with
  | false, ⟨0, _⟩ => 10
  | false, ⟨1, _⟩ => 9
  | false, ⟨2, _⟩ => 0
  | true,  ⟨0, _⟩ => 1
  | true,  ⟨1, _⟩ => 0
  | true,  ⟨2, _⟩ => 100

/-- The 3-player bystander externality game over `ℚ`:
- `default` (`false`): `(Alice = 10, Bob = 9, Charlie = 0)`
- `help` (`true`): `(Alice = 1, Bob = 0, Charlie = 100)`
Alice strictly outscores Bob by an exact constant `+1` in EVERY outcome. -/
def bystanderGame : NPlayerGame 3 ℚ where
  A := BystanderAct
  U x i := bystanderPayoff (bystanderChoice x) i

/-- **3-Player ROSE Fails Payoff Dominance Under Asymmetric Agency (Even with `U_0 = U_1 + 1`)**:
In `bystanderGame`, `U x 0 = U x 1 + 1` in every outcome, yet `roseVal bystanderGame 0 = 11 / 2`
while `roseVal bystanderGame 1 = 9`, so `roseVal bystanderGame 0 < roseVal bystanderGame 1`! -/
theorem roseVal_bystander_violates_payoff_dominance :
    (∀ x, bystanderGame.U x 0 = bystanderGame.U x 1 + 1) ∧
    roseVal bystanderGame 0 = 11 / 2 ∧
    roseVal bystanderGame 1 = 9 ∧
    roseVal bystanderGame 0 < roseVal bystanderGame 1 := by
  have hdom : ∀ x, bystanderGame.U x 0 = bystanderGame.U x 1 + 1 := fun x => by
    change bystanderPayoff (bystanderChoice x) 0 = bystanderPayoff (bystanderChoice x) 1 + 1
    cases bystanderChoice x <;> norm_num [bystanderPayoff]
  let U_b : Bool → Bool → Bool → Fin 3 → ℚ := fun _ b _ k => bystanderPayoff b k
  let G_b : NPlayerGame 3 ℚ := ⟨fun _ => Bool, fun x k => U_b (x 0) (x 1) (x 2) k⟩
  let f : ∀ i : Fin 3, G_b.A i → bystanderGame.A i := fun i =>
    match i with
    | ⟨0, _⟩ => fun _ => ()
    | ⟨1, _⟩ => id
    | ⟨2, _⟩ => fun _ => ()
  have hf_surj : ∀ i : Fin 3, Function.Surjective (f i) := by
    intro i; match i with
    | ⟨0, _⟩ => intro u; cases u; exact ⟨false, rfl⟩
    | ⟨1, _⟩ => exact Function.surjective_id
    | ⟨2, _⟩ => intro u; cases u; exact ⟨false, rfl⟩
  have hsurj_eq : ∀ k : Fin 3, roseVal G_b k = roseVal bystanderGame k := fun k =>
    roseVal_surjective_invariance bystanderGame G_b f hf_surj (fun _ _ => rfl) k
  have h0 : roseVal bystanderGame 0 = 11 / 2 := by
    rw [← hsurj_eq 0, roseVal_eq_evalRose3Bool U_b 0]
    norm_num [evalRose3Bool, evalInit3, evalCtx3_2, evalCtx3_1, evalCtx3_0, maxBool3,
      Function.update, U_b, bystanderPayoff]
  have h1 : roseVal bystanderGame 1 = 9 := by
    rw [← hsurj_eq 1, roseVal_eq_evalRose3Bool U_b 1]
    norm_num [evalRose3Bool, evalInit3, evalCtx3_2, evalCtx3_1, evalCtx3_0, maxBool3,
      Function.update, U_b, bystanderPayoff]
  exact ⟨hdom, h0, h1, by rw [h0, h1]; norm_num⟩

/-! #### Sharp Counterexample 2: Even 100% Symmetric Agency Fails With an Active Third Party -/

/-- Raw symmetric 3-player payoff table over `Bool³` satisfying `fullSym3Payoff a b c =
fullSym3Payoff b a c` for all three players, with `U_0 > U_1` strictly everywhere! -/
def fullSym3Payoff (a b c : Bool) (i : Fin 3) : ℚ :=
  match a, b, c, i with
  | false, false, false, ⟨0, _⟩ => 91
  | false, false, false, ⟨1, _⟩ => 10
  | false, false, false, ⟨2, _⟩ => 0
  | false, false, true,  ⟨0, _⟩ => 61
  | false, false, true,  ⟨1, _⟩ => 50
  | false, false, true,  ⟨2, _⟩ => 90
  | false, true,  false, ⟨0, _⟩ => 31
  | false, true,  false, ⟨1, _⟩ => 10
  | false, true,  false, ⟨2, _⟩ => 0
  | true,  false, false, ⟨0, _⟩ => 31
  | true,  false, false, ⟨1, _⟩ => 10
  | true,  false, false, ⟨2, _⟩ => 0
  | false, true,  true,  ⟨0, _⟩ => 71
  | false, true,  true,  ⟨1, _⟩ => 0
  | false, true,  true,  ⟨2, _⟩ => 80
  | true,  false, true,  ⟨0, _⟩ => 71
  | true,  false, true,  ⟨1, _⟩ => 0
  | true,  false, true,  ⟨2, _⟩ => 80
  | true,  true,  false, ⟨0, _⟩ => 101
  | true,  true,  false, ⟨1, _⟩ => 100
  | true,  true,  false, ⟨2, _⟩ => 80
  | true,  true,  true,  ⟨0, _⟩ => 61
  | true,  true,  true,  ⟨1, _⟩ => 50
  | true,  true,  true,  ⟨2, _⟩ => 100

/-- 3-player `Bool³` game with 100% symmetric causal agency between players `0` and `1` and
strict payoff dominance `U x 1 < U x 0` everywhere. -/
def fullSym3Game : NPlayerGame 3 ℚ where
  A _ := Bool
  U x i := fullSym3Payoff (x 0) (x 1) (x 2) i

/-- **3-Player ROSE Fails Payoff Dominance Even Under 100% Symmetric Agency When Player 2 Moves**:
In `fullSym3Game`:
1. Swapping players `0` and `1` leaves all three payoffs identical (`U(b,a,c) = U(a,b,c)`),
2. Player `0` strictly outscores Player `1` in EVERY outcome (`U x 1 < U x 0`),
3. Yet `roseVal fullSym3Game 0 = 91 < 275 / 3 = roseVal fullSym3Game 1`! -/
theorem roseVal_fullSym3_violates_payoff_dominance :
    (∀ (x : ∀ _ : Fin 3, Bool) (k : Fin 3),
      fullSym3Game.U (fun i =>
        match i with
        | ⟨0, _⟩ => x 1
        | ⟨1, _⟩ => x 0
        | ⟨2, _⟩ => x 2) k = fullSym3Game.U x k) ∧
    (∀ x, fullSym3Game.U x 1 < fullSym3Game.U x 0) ∧
    roseVal fullSym3Game 0 = 91 ∧
    roseVal fullSym3Game 1 = 275 / 3 ∧
    roseVal fullSym3Game 0 < roseVal fullSym3Game 1 := by
  have hsym : ∀ (x : ∀ _ : Fin 3, Bool) (k : Fin 3),
      fullSym3Game.U (fun i =>
        match i with
        | ⟨0, _⟩ => x 1
        | ⟨1, _⟩ => x 0
        | ⟨2, _⟩ => x 2) k = fullSym3Game.U x k := by
    intro x k
    change fullSym3Payoff (x 1) (x 0) (x 2) k = fullSym3Payoff (x 0) (x 1) (x 2) k
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> fin_cases k <;> rfl
  have hdom : ∀ x, fullSym3Game.U x 1 < fullSym3Game.U x 0 := by
    intro x
    change fullSym3Payoff (x 0) (x 1) (x 2) 1 < fullSym3Payoff (x 0) (x 1) (x 2) 0
    cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num [fullSym3Payoff]
  have h0 : roseVal fullSym3Game 0 = 91 := by
    change roseVal ⟨fun _ => Bool, fun x k => fullSym3Payoff (x 0) (x 1) (x 2) k⟩ 0 = 91
    rw [roseVal_eq_evalRose3Bool fullSym3Payoff 0]
    norm_num [evalRose3Bool, evalInit3, evalCtx3_2, evalCtx3_1, evalCtx3_0, maxBool3,
      Function.update, fullSym3Payoff]
  have h1 : roseVal fullSym3Game 1 = 275 / 3 := by
    change roseVal ⟨fun _ => Bool, fun x k => fullSym3Payoff (x 0) (x 1) (x 2) k⟩ 1 = 275 / 3
    rw [roseVal_eq_evalRose3Bool fullSym3Payoff 1]
    norm_num [evalRose3Bool, evalInit3, evalCtx3_2, evalCtx3_1, evalCtx3_0, maxBool3,
      Function.update, fullSym3Payoff]
  exact ⟨hsym, hdom, h0, h1, by rw [h0, h1]; norm_num⟩

end NPlayerPayoffDominance

end Rati.Bargaining
