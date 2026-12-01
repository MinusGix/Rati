/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.MixedNonProductive
import Rati.Bargaining.PayoffDominance

/-!
# Payoff Dominance in Mixed-Strategy ROSE: Complete `n = 2` and `n = 3` Sharp Boundary

This module extends the Payoff Dominance resolution of `PayoffDominance.lean` to Diffractor's
**mixed-strategy ROSE value** (`mixedRoseVal`, `mixedRose2₁`, `mixedRose2₂`):

1. **§1 Strengthened 2-Player Mixed Payoff Dominance**:
   * `mixedRose2_half_surplus_sandwich` & `_strict`: Under `u₂ ≤ u₁`,
     `mixedInitROSE₂ G ≤ maxSurplus G / 2 ≤ mixedInitROSE₁ G` (strictly for `<`).
   * `mixedRose2_initiative_payoff_dominance`: Payoff Dominance holds for **both individual
     2-player initiative games** (`mixedYieldROSE₂ G ≤ mixedInitROSE₁ G` and
     `mixedInitROSE₂ G ≤ mixedYieldROSE₁ G`).
   * `mixedRose2_quantitative_payoff_dominance`: If `c ≤ u₁ - u₂` everywhere, then
     `c ≤ mixedRose2₁ G - mixedRose2₂ G`.

2. **§2 Positive `N`-Player & `n = 3` Mixed Payoff Dominance Theorems**:
   * `mixedRoseVal_symmetric_const_payoff_dominance`: For arbitrary `n`, symmetric agency plus a
     constant nonnegative gap `c ≥ 0` implies `mixedRoseVal G p = mixedRoseVal G q + c`.
   * `compactRoseVal_three_passive_sym_payoff_dominance` &
     `mixedRoseVal_three_passive_sym_payoff_dominance`: For `n = 3`, if player `2` is passive
     (`Subsingleton (G.A 2)`), players `0` and `1` have symmetric causal agency, and
     `G.U x 1 ≤ G.U x 0` everywhere, then `mixedRoseVal G 1 ≤ mixedRoseVal G 0`.

3. **§3 Sharp `n = 3` Mixed Counterexamples (Both Directions)**:
   * `mixedRoseVal_bystander_violates_payoff_dominance` (dropping symmetric agency): By the
     Single-Mover Collapse Theorem, `bystanderGameReal` satisfies `U x 0 = U x 1 + 1` everywhere
     and has exact mixed ROSE `(11/2, 9, ...)`, so `mixedRoseVal G 0 < mixedRoseVal G 1`.
   * `mixedRoseVal_fullSym3_violates_payoff_dominance` (dropping passive third player): Even
     though the pure-ROSE counterexample `fullSym3Game` flips sign under mixing, mixed-strategy
     ROSE **still fails** Payoff Dominance under 100% symmetric causal agency when player `2`
     is active! Constructed via an explicit symmetric `Bool³` game `mixedFullSym3Game` with
     `U(b, a, c) = U(a, b, c)` for all three players and strict `U x 1 < U x 0` everywhere,
     certified by exact rational bilinear corner inequalities.
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Strengthened 2-Player Mixed Payoff Dominance -/

section TwoPlayerMixedStrengthened

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- **Half-Surplus Sandwich for 2-Player Mixed ROSE**:
If `G.u₂ a b ≤ G.u₁ a b` for all `a, b`, then
`mixedInitROSE₂ G ≤ maxSurplus G / 2 ≤ mixedInitROSE₁ G`. -/
theorem mixedRose2_half_surplus_sandwich (G : TwoPlayerGame A B ℝ)
    (hdom : ∀ a b, G.u₂ a b ≤ G.u₁ a b) :
    mixedInitROSE₂ G ≤ maxSurplus G / 2 ∧ maxSurplus G / 2 ≤ mixedInitROSE₁ G := by
  constructor
  · refine (cMax_le_iff (continuous_mixedExtractSurp₂ G)).mpr fun w => ?_
    rcases finMax_exists (fun a : A => ∑ b : B, w.1 b * (G.u₁ a b + G.u₂ a b)) with ⟨a₀, ha₀⟩
    have hS2 : mixedExtractSurp₂ G w ≤ ∑ b : B, w.1 b * G.u₂ a₀ b := by
      unfold mixedExtractSurp₂
      rw [ha₀]
      have h1 := le_finMax (fun a : A => ∑ b : B, w.1 b * G.u₁ a b) a₀
      have hsplit : ∑ b : B, w.1 b * (G.u₁ a₀ b + G.u₂ a₀ b) =
          (∑ b : B, w.1 b * G.u₁ a₀ b) + ∑ b : B, w.1 b * G.u₂ a₀ b := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      linarith
    have hle_half : ∑ b : B, w.1 b * G.u₂ a₀ b ≤ maxSurplus G / 2 := by
      have hsum : ∑ b : B, w.1 b * G.u₂ a₀ b ≤ ∑ b : B, w.1 b * (maxSurplus G / 2) := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (w.2.1 b)
        have hM : G.u₁ a₀ b + G.u₂ a₀ b ≤ maxSurplus G :=
          le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a₀, b)
        linarith [hdom a₀ b]
      rw [← Finset.sum_mul, w.2.2, one_mul] at hsum
      exact hsum
    exact le_trans hS2 hle_half
  · classical
    rcases finMax_exists (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) with ⟨⟨a₀, b₀⟩, hM⟩
    have hsum_pure : ∀ (f : A → B → ℝ) (b : B),
        ∑ a : A, (pureStrat a₀).1 a * f a b = f a₀ b := fun f b => by
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    have hsum_eq : finMax (fun b : B => ∑ a : A, (pureStrat a₀).1 a * (G.u₁ a b + G.u₂ a b)) =
        maxSurplus G := by
      simp_rw [hsum_pure (fun a b => G.u₁ a b + G.u₂ a b)]
      apply le_antisymm
      · exact finMax_le_iff.mpr fun b =>
          le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a₀, b)
      · unfold maxSurplus
        rw [hM]
        exact le_finMax (fun b => G.u₁ a₀ b + G.u₂ a₀ b) b₀
    have hu2_le : finMax (fun b : B => ∑ a : A, (pureStrat a₀).1 a * G.u₂ a b) ≤
        maxSurplus G / 2 := by
      simp_rw [hsum_pure G.u₂]
      refine finMax_le_iff.mpr fun b => ?_
      have hM' : G.u₁ a₀ b + G.u₂ a₀ b ≤ maxSurplus G :=
        le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a₀, b)
      linarith [hdom a₀ b]
    have hS1 : maxSurplus G / 2 ≤ mixedExtractSurp₁ G (pureStrat a₀) := by
      unfold mixedExtractSurp₁
      rw [hsum_eq]
      linarith
    exact le_trans hS1 (le_cMax (continuous_mixedExtractSurp₁ G) (pureStrat a₀))

/-- Strict Half-Surplus Sandwich for 2-player Mixed ROSE: `u₂ < u₁` everywhere implies
`mixedInitROSE₂ G < maxSurplus G / 2 < mixedInitROSE₁ G`. -/
theorem mixedRose2_half_surplus_sandwich_strict (G : TwoPlayerGame A B ℝ)
    (hdom : ∀ a b, G.u₂ a b < G.u₁ a b) :
    mixedInitROSE₂ G < maxSurplus G / 2 ∧ maxSurplus G / 2 < mixedInitROSE₁ G := by
  constructor
  · rcases cMax_exists (continuous_mixedExtractSurp₂ G) with ⟨w, hw⟩
    unfold mixedInitROSE₂
    rw [hw]
    rcases finMax_exists (fun a : A => ∑ b : B, w.1 b * (G.u₁ a b + G.u₂ a b)) with ⟨a₀, ha₀⟩
    have hS2 : mixedExtractSurp₂ G w ≤ ∑ b : B, w.1 b * G.u₂ a₀ b := by
      unfold mixedExtractSurp₂
      rw [ha₀]
      have h1 := le_finMax (fun a : A => ∑ b : B, w.1 b * G.u₁ a b) a₀
      have hsplit : ∑ b : B, w.1 b * (G.u₁ a₀ b + G.u₂ a₀ b) =
          (∑ b : B, w.1 b * G.u₁ a₀ b) + ∑ b : B, w.1 b * G.u₂ a₀ b := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      linarith
    rcases finMax_exists (fun b : B => G.u₂ a₀ b) with ⟨b₁, hb₁⟩
    have hlt_half : ∑ b : B, w.1 b * G.u₂ a₀ b < maxSurplus G / 2 := by
      have h1 : ∑ b : B, w.1 b * G.u₂ a₀ b ≤ G.u₂ a₀ b₁ := by
        have hsum : ∑ b : B, w.1 b * G.u₂ a₀ b ≤ ∑ b : B, w.1 b * G.u₂ a₀ b₁ :=
          Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hb₁ ▸ le_finMax (fun b => G.u₂ a₀ b) b) (w.2.1 b)
        rw [← Finset.sum_mul, w.2.2, one_mul] at hsum
        exact hsum
      have hM : G.u₁ a₀ b₁ + G.u₂ a₀ b₁ ≤ maxSurplus G :=
        le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a₀, b₁)
      linarith [hdom a₀ b₁]
    exact lt_of_le_of_lt hS2 hlt_half
  · classical
    rcases finMax_exists (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) with ⟨⟨a₀, b₀⟩, hM⟩
    have hsum_pure : ∀ (f : A → B → ℝ) (b : B),
        ∑ a : A, (pureStrat a₀).1 a * f a b = f a₀ b := fun f b => by
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    have hsum_eq : finMax (fun b : B => ∑ a : A, (pureStrat a₀).1 a * (G.u₁ a b + G.u₂ a b)) =
        maxSurplus G := by
      simp_rw [hsum_pure (fun a b => G.u₁ a b + G.u₂ a b)]
      apply le_antisymm
      · exact finMax_le_iff.mpr fun b =>
          le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a₀, b)
      · unfold maxSurplus
        rw [hM]
        exact le_finMax (fun b => G.u₁ a₀ b + G.u₂ a₀ b) b₀
    rcases finMax_exists (fun b : B => G.u₂ a₀ b) with ⟨b₁, hb₁⟩
    have hu2_lt : finMax (fun b : B => ∑ a : A, (pureStrat a₀).1 a * G.u₂ a b) <
        maxSurplus G / 2 := by
      simp_rw [hsum_pure G.u₂]
      rw [hb₁]
      have hM' : G.u₁ a₀ b₁ + G.u₂ a₀ b₁ ≤ maxSurplus G :=
        le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a₀, b₁)
      linarith [hdom a₀ b₁]
    have hS1 : maxSurplus G / 2 < mixedExtractSurp₁ G (pureStrat a₀) := by
      unfold mixedExtractSurp₁
      rw [hsum_eq]
      linarith
    exact lt_of_lt_of_le hS1 (le_cMax (continuous_mixedExtractSurp₁ G) (pureStrat a₀))

/-- **Per-Ordering 2-Player Mixed Payoff Dominance**:
Under `u₂ ≤ u₁` everywhere, Payoff Dominance holds in both individual 2-player mixed initiative
games: `mixedYieldROSE₂ G ≤ mixedInitROSE₁ G` and `mixedInitROSE₂ G ≤ mixedYieldROSE₁ G`. -/
theorem mixedRose2_initiative_payoff_dominance (G : TwoPlayerGame A B ℝ)
    (hdom : ∀ a b, G.u₂ a b ≤ G.u₁ a b) :
    mixedYieldROSE₂ G ≤ mixedInitROSE₁ G ∧ mixedInitROSE₂ G ≤ mixedYieldROSE₁ G := by
  have ⟨h2, h1⟩ := mixedRose2_half_surplus_sandwich G hdom
  unfold mixedYieldROSE₁ mixedYieldROSE₂
  exact ⟨by linarith, by linarith⟩

/-- **Quantitative 2-Player Mixed Payoff Dominance**:
If `c ≤ G.u₁ a b - G.u₂ a b` everywhere, then `c ≤ mixedRose2₁ G - mixedRose2₂ G`. -/
theorem mixedRose2_quantitative_payoff_dominance (G : TwoPlayerGame A B ℝ) {c : ℝ}
    (hgap : ∀ a b, c ≤ G.u₁ a b - G.u₂ a b) :
    c ≤ mixedRose2₁ G - mixedRose2₂ G := by
  let G' : TwoPlayerGame A B ℝ := ⟨fun a b => G.u₁ a b - c, G.u₂⟩
  have hdom : ∀ a b, G'.u₂ a b ≤ G'.u₁ a b := fun a b => by
    dsimp [G']; linarith [hgap a b]
  have hpd := mixedRose2_payoff_dominance G' hdom
  have hM : maxSurplus G' = maxSurplus G - c := by
    unfold maxSurplus
    have heq : (fun p : A × B => G'.u₁ p.1 p.2 + G'.u₂ p.1 p.2) =
        fun p : A × B => (G.u₁ p.1 p.2 + G.u₂ p.1 p.2) + (-c) := by
      funext p; dsimp [G']; ring
    rw [heq, finMax_add_const]; ring
  have hI1 : mixedInitROSE₁ G' = mixedInitROSE₁ G - c := by
    unfold mixedInitROSE₁
    have heq : mixedExtractSurp₁ G' = fun ν => mixedExtractSurp₁ G ν + (-c) := by
      funext ν
      unfold mixedExtractSurp₁
      have h1 : (fun b : B => ∑ a : A, ν.1 a * (G'.u₁ a b + G'.u₂ a b)) =
          fun b : B => (∑ a : A, ν.1 a * (G.u₁ a b + G.u₂ a b)) + (-c) := by
        funext b
        have hrew : (fun a : A => ν.1 a * (G'.u₁ a b + G'.u₂ a b)) =
            fun a : A => ν.1 a * (G.u₁ a b + G.u₂ a b) + ν.1 a * (-c) := by
          funext a; dsimp [G']; ring
        rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, ν.2.2, one_mul]
      rw [h1, finMax_add_const]
      dsimp [G']; ring
    rw [heq, cMax_add_const (continuous_mixedExtractSurp₁ G) (-c)]; ring
  have hI2 : mixedInitROSE₂ G' = mixedInitROSE₂ G := by
    unfold mixedInitROSE₂
    congr 1; funext w
    unfold mixedExtractSurp₂
    have h1 : (fun a : A => ∑ b : B, w.1 b * (G'.u₁ a b + G'.u₂ a b)) =
        fun a : A => (∑ b : B, w.1 b * (G.u₁ a b + G.u₂ a b)) + (-c) := by
      funext a
      have hrew : (fun b : B => w.1 b * (G'.u₁ a b + G'.u₂ a b)) =
          fun b : B => w.1 b * (G.u₁ a b + G.u₂ a b) + w.1 b * (-c) := by
        funext b; dsimp [G']; ring
      rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, w.2.2, one_mul]
    have h2 : (fun a : A => ∑ b : B, w.1 b * G'.u₁ a b) =
        fun a : A => (∑ b : B, w.1 b * G.u₁ a b) + (-c) := by
      funext a
      have hrew : (fun b : B => w.1 b * G'.u₁ a b) =
          fun b : B => w.1 b * G.u₁ a b + w.1 b * (-c) := by
        funext b; dsimp [G']; ring
      rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, w.2.2, one_mul]
    rw [h1, h2, finMax_add_const, finMax_add_const]; ring
  have hcf := mixedRose2_closed_form G
  have hcf' := mixedRose2_closed_form G'
  rw [hcf.1, hcf.2]
  rw [hcf'.1, hcf'.2, hM, hI1, hI2] at hpd
  linarith

end TwoPlayerMixedStrengthened

/-! ### §2 Positive `N`-Player & `n = 3` Mixed Payoff Dominance Theorems -/

section NPlayerMixedPayoffDominance

variable {n : ℕ}

/-- **Theorem 4A (Mixed) — Symmetric + Constant-Gap Payoff Dominance (Arbitrary `n`)**:
If swapping players `p` and `q` via `e` is a symmetry of `G` up to a constant shift `c ≥ 0`
favoring `p`, then `mixedRoseVal G p = mixedRoseVal G q + c` (and `≤`). -/
theorem mixedRoseVal_symmetric_const_payoff_dominance (G : NPlayerGame n ℝ)
    (p q : Fin n) (hpq : p ≠ q) (c : ℝ) (hc : 0 ≤ c)
    (e : ∀ j, G.A (Equiv.swap p q j) ≃ G.A j)
    (hUp : ∀ x : ∀ j, G.A j, G.U (fun j => e j (x (Equiv.swap p q j))) p = G.U x q + c)
    (hUq : ∀ x : ∀ j, G.A j, G.U (fun j => e j (x (Equiv.swap p q j))) q = G.U x p - c)
    (hUk : ∀ (x : ∀ j, G.A j) (k : Fin n), k ≠ p → k ≠ q →
      G.U (fun j => e j (x (Equiv.swap p q j))) k = G.U x k) :
    mixedRoseVal G p = mixedRoseVal G q + c ∧ mixedRoseVal G q ≤ mixedRoseVal G p := by
  let shiftVec : Fin n → ℝ := fun j => if j = p then -c else 0
  let G0 : NPlayerGame n ℝ := G.shift shiftVec
  let τ : Equiv.Perm (Fin n) := Equiv.swap p q
  have hτ_symm : τ.symm = τ := Equiv.symm_swap p q
  let e' : ∀ j, G0.A (τ.symm j) ≃ G0.A j := fun j =>
    (Equiv.cast (congrArg G.A (congrFun (congrArg DFunLike.coe hτ_symm) j))).trans (e j)
  have hpush_eq : ∀ x : ∀ j, G.A j,
      (fun j => e' j (x (τ.symm j))) = fun j => e j (x (Equiv.swap p q j)) := by
    intro x; funext j; simp only [e']; rfl
  have hU0 : ∀ (x : ∀ j, G0.A j) (i : Fin n),
      G0.U (fun j => e' j (x (τ.symm j))) (τ i) = G0.U x i := by
    intro x i
    change G.U (fun j => e' j (x (τ.symm j))) (τ i) + shiftVec (τ i) = G.U x i + shiftVec i
    rw [hpush_eq x]
    by_cases hip : i = p
    · subst hip
      have hτp : τ i = q := Equiv.swap_apply_left i q
      rw [hτp, hUq x]; simp only [shiftVec, ↓reduceIte, hpq.symm]; ring
    · by_cases hiq : i = q
      · subst hiq
        have hτq : τ i = p := Equiv.swap_apply_right p i
        rw [hτq, hUp x]; simp only [shiftVec, ↓reduceIte, hpq.symm]; ring
      · have hτk : τ i = i := Equiv.swap_apply_of_ne_of_ne hip hiq
        rw [hτk, hUk x i hip hiq]
  have hsym := mixedRoseVal_symmetric G0 τ e' hU0 q
  have hτq : τ q = p := Equiv.swap_apply_right p q
  rw [hτq] at hsym
  have hsp : mixedRoseVal G0 p = mixedRoseVal G p - c := by
    have h := mixedRoseVal_shift G shiftVec p
    simp only [shiftVec, ↓reduceIte] at h
    linarith
  have hsq : mixedRoseVal G0 q = mixedRoseVal G q := by
    have h := mixedRoseVal_shift G shiftVec q
    simp only [shiftVec, hpq.symm, ↓reduceIte, add_zero] at h
    exact h
  have heq : mixedRoseVal G p = mixedRoseVal G q + c := by linarith
  exact ⟨heq, by linarith⟩

/-- **Theorem 4B (Compact) — Passive-Third-Party Symmetric-Agency Payoff Dominance (`n = 3`)**:
In ANY 3-player `CompactGame 3` where player `2` is passive (`Subsingleton (G.S 2)`), players
`0` and `1` have symmetric compact agency (`e : G.S 0 ≃ G.S 1` leaving all three payoffs
invariant under swapping), and `G.U x 1 ≤ G.U x 0` everywhere, we have
`compactRoseVal G 1 ≤ compactRoseVal G 0`! -/
theorem compactRoseVal_three_passive_sym_payoff_dominance (G : CompactGame 3)
    [Subsingleton (G.S 2)]
    (e : G.S 0 ≃ G.S 1)
    (hsym : ∀ (x : ∀ i, G.S i) (k : Fin 3),
      G.U (fun i =>
        match i with
        | ⟨0, _⟩ => e.symm (x 1)
        | ⟨1, _⟩ => e (x 0)
        | ⟨2, _⟩ => x 2) k = G.U x k)
    (hdom : ∀ x, G.U x 1 ≤ G.U x 0) :
    compactRoseVal G 1 ≤ compactRoseVal G 0 := by
  let c₀ : G.S 2 := Classical.arbitrary (G.S 2)
  let mkP : G.S 0 → G.S 1 → (∀ i, G.S i) := fun a b i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c₀
  have hcont_mkP : Continuous (fun p : G.S 0 × G.S 1 => mkP p.1 p.2) := by
    refine continuous_pi fun i => ?_
    match i with
    | ⟨0, _⟩ => exact continuous_fst
    | ⟨1, _⟩ => exact continuous_snd
    | ⟨2, _⟩ => exact continuous_const
  have hcont_mkP_right : ∀ a : G.S 0, Continuous (fun b : G.S 1 => mkP a b) := fun a =>
    hcont_mkP.comp (continuous_const.prodMk continuous_id)
  have hcont_mkP_left : ∀ b : G.S 1, Continuous (fun a : G.S 0 => mkP a b) := fun b =>
    hcont_mkP.comp (continuous_id.prodMk continuous_const)
  have hmkP_ext : ∀ x : ∀ i, G.S i, mkP (x 0) (x 1) = x := by
    intro x; funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => exact Subsingleton.elim (c₀ : G.S 2) (x 2)
  have hmk_upd01 : ∀ (x : ∀ i, G.S i) (a : G.S 0) (b : G.S 1),
      Function.update (Function.update x 0 a) 1 b = mkP a b := fun x a b => by
    rw [← hmkP_ext (Function.update (Function.update x 0 a) 1 b)]; simp
  have hmk_upd10 : ∀ (x : ∀ i, G.S i) (a : G.S 0) (b : G.S 1),
      Function.update (Function.update x 1 b) 0 a = mkP a b := fun x a b => by
    rw [← hmkP_ext (Function.update (Function.update x 1 b) 0 a)]; simp
  have hmk_upd1 : ∀ (x : ∀ i, G.S i) (b : G.S 1),
      Function.update x 1 b = mkP (x 0) b := fun x b => by
    rw [← hmkP_ext (Function.update x 1 b)]; simp
  have hmk_upd0 : ∀ (x : ∀ i, G.S i) (a : G.S 0),
      Function.update x 0 a = mkP a (x 1) := fun x a => by
    rw [← hmkP_ext (Function.update x 0 a)]; simp
  have hsym_mk : ∀ (a : G.S 0) (b : G.S 1) (k : Fin 3),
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
  -- Master symmetry comparison helper for `cMax_a (cMax_b F(a,b) - cMax_b G1(a,b))` vs swapped!
  have hsym_cmp :
      ∀ (F G0 G1 : G.S 0 → G.S 1 → ℝ),
        Continuous (fun p : G.S 0 × G.S 1 => F p.1 p.2) →
        Continuous (fun p : G.S 0 × G.S 1 => G0 p.1 p.2) →
        Continuous (fun p : G.S 0 × G.S 1 => G1 p.1 p.2) →
        (∀ a b, F (e.symm b) (e a) = F a b) →
        (∀ a b, G1 a b ≤ G0 (e.symm b) (e a)) →
        cMax (fun b : G.S 1 => cMax (fun a : G.S 0 => F a b) - cMax (fun a : G.S 0 => G0 a b)) ≤
        cMax (fun a : G.S 0 => cMax (fun b : G.S 1 => F a b) - cMax (fun b : G.S 1 => G1 a b)) := by
    intro F G0 G1 hF hG0 hG1 hFsym hGdom
    have hcontA : Continuous (fun a : G.S 0 =>
        cMax (fun b : G.S 1 => F a b) - cMax (fun b : G.S 1 => G1 a b)) :=
      (continuous_cMax hF).sub (continuous_cMax hG1)
    have hcontB : Continuous (fun b : G.S 1 =>
        cMax (fun a : G.S 0 => F a b) - cMax (fun a : G.S 0 => G0 a b)) :=
      (continuous_cMax (hF.comp (continuous_snd.prodMk continuous_fst))).sub
      (continuous_cMax (hG0.comp (continuous_snd.prodMk continuous_fst)))
    refine (cMax_le_iff hcontB).mpr fun b => ?_
    let a : G.S 0 := e.symm b
    have hbe : b = e a := (e.apply_symm_apply b).symm
    rw [hbe]
    have h1 : cMax (fun a' : G.S 0 => F a' (e a)) = cMax (fun b' : G.S 1 => F a b') := by
      rw [← cMax_comp_surj (fun a' : G.S 0 => F a' (e a)) e.symm.surjective]
      congr 1; funext b'; exact hFsym a b'
    have h2 : cMax (fun b' : G.S 1 => G1 a b') ≤ cMax (fun a' : G.S 0 => G0 a' (e a)) := by
      rw [← cMax_comp_surj (fun a' : G.S 0 => G0 a' (e a)) e.symm.surjective]
      have hc1 : Continuous (fun b' : G.S 1 => G1 a b') :=
        hG1.comp (continuous_const.prodMk continuous_id)
      refine (cMax_le_iff hc1).mpr fun b' => ?_
      have hG0_a : Continuous (fun a' : G.S 0 => G0 a' (e a)) :=
        hG0.comp (continuous_id.prodMk continuous_const)
      exact le_trans (hGdom a b') (by
        have hle := le_cMax hG0_a (e.symm b')
        rwa [← cMax_comp_surj (fun a' : G.S 0 => G0 a' (e a)) e.symm.surjective] at hle)
    have hle_a : cMax (fun a' : G.S 0 => F a' (e a)) - cMax (fun a' : G.S 0 => G0 a' (e a)) ≤
        cMax (fun b' : G.S 1 => F a b') - cMax (fun b' : G.S 1 => G1 a b') := by linarith
    exact le_trans hle_a (le_cMax hcontA a)
  -- Define the 3 symmetric pairs of quantities `(I1, I2)`, `(KA, KB)`, `(LA, LB)`:
  let I1 : ℝ := cMax (fun a : G.S 0 =>
    cMax (fun b : G.S 1 => G.U (mkP a b) 0 + G.U (mkP a b) 1) -
    cMax (fun b : G.S 1 => G.U (mkP a b) 1))
  let I2 : ℝ := cMax (fun b : G.S 1 =>
    cMax (fun a : G.S 0 => G.U (mkP a b) 0 + G.U (mkP a b) 1) -
    cMax (fun a : G.S 0 => G.U (mkP a b) 0))
  let KA : ℝ := cMax (fun a : G.S 0 =>
    cMax (fun b : G.S 1 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
    cMax (fun b : G.S 1 => G.U (mkP a b) 1))
  let KB : ℝ := cMax (fun b : G.S 1 =>
    cMax (fun a : G.S 0 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
    cMax (fun a : G.S 0 => G.U (mkP a b) 0))
  let LA : ℝ := cMax (fun a : G.S 0 =>
    cMax (fun b : G.S 1 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
    cMax (fun b : G.S 1 => G.U (mkP a b) 1 + G.U (mkP a b) 2))
  let LB : ℝ := cMax (fun b : G.S 1 =>
    cMax (fun a : G.S 0 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
    cMax (fun a : G.S 0 => G.U (mkP a b) 0 + G.U (mkP a b) 2))
  have hcU : ∀ k : Fin 3, Continuous (fun p : G.S 0 × G.S 1 => G.U (mkP p.1 p.2) k) := fun k =>
    (G.continuousU k).comp hcont_mkP
  have hI2_le_I1 : I2 ≤ I1 :=
    hsym_cmp (fun a b => G.U (mkP a b) 0 + G.U (mkP a b) 1)
      (fun a b => G.U (mkP a b) 0) (fun a b => G.U (mkP a b) 1)
      ((hcU 0).add (hcU 1)) (hcU 0) (hcU 1)
      (fun a b => by rw [hsym_mk a b 0, hsym_mk a b 1])
      (fun a b => by rw [hsym_mk a b 0]; exact hdom (mkP a b))
  have hKB_le_KA : KB ≤ KA :=
    hsym_cmp (fun a b => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2)
      (fun a b => G.U (mkP a b) 0) (fun a b => G.U (mkP a b) 1)
      (((hcU 0).add (hcU 1)).add (hcU 2)) (hcU 0) (hcU 1)
      (fun a b => by rw [hsym_mk a b 0, hsym_mk a b 1, hsym_mk a b 2])
      (fun a b => by rw [hsym_mk a b 0]; exact hdom (mkP a b))
  have hLB_le_LA : LB ≤ LA :=
    hsym_cmp (fun a b => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2)
      (fun a b => G.U (mkP a b) 0 + G.U (mkP a b) 2)
      (fun a b => G.U (mkP a b) 1 + G.U (mkP a b) 2)
      (((hcU 0).add (hcU 1)).add (hcU 2)) ((hcU 0).add (hcU 2)) ((hcU 1).add (hcU 2))
      (fun a b => by rw [hsym_mk a b 0, hsym_mk a b 1, hsym_mk a b 2])
      (fun a b => by rw [hsym_mk a b 0, hsym_mk a b 2]; linarith [hdom (mkP a b)])
  -- Evaluate the 6 permutations of `Fin 3`, paired by `swap 0 1`:
  let σ012 : Equiv.Perm (Fin 3) := 1
  let σ102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ201 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  let σ210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let σ021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ120 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have huniv3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {σ012, σ102, σ201, σ210, σ021, σ120} := by decide
  let M01 : ℝ := cMax (fun p : G.S 0 × G.S 1 => G.U (mkP p.1 p.2) 0 + G.U (mkP p.1 p.2) 1)
  let M3 : ℝ := cMax (fun x : ∀ i, G.S i => ∑ i : Fin 3, G.U x i)
  -- Helper when `σ 2 = 2` (passive last player):
  have h_last2_ctx1 : ∀ (σ : Equiv.Perm (Fin 3)) (h2 : σ 2 = 2) (a : ℕ) (ha : a ≤ 1)
      (x : ∀ i, G.S i),
      compactContextValAux G σ a 1 (by omega) x =
        cMax (fun v : G.S (σ 1) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val ∧ k.val ≤ 1),
            G.U (Function.update x (σ 1) v) (σ k)) := by
    intro σ h2 a ha x
    unfold compactContextValAux
    change cMax (fun v : G.S (σ 1) =>
        cMax (fun w : G.S (σ 2) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
            G.U (Function.update (Function.update x (σ 1) v) (σ 2) w) (σ k)) -
        cMax (fun w : G.S (σ 2) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ 1) v) (σ 2) w) (σ k))) = _
    congr 1; funext v
    have hsub2 : Subsingleton (G.S (σ 2)) := h2.symm ▸ inferInstance
    have hupd_id : ∀ w : G.S (σ 2),
        Function.update (Function.update x (σ 1) v) (σ 2) w = Function.update x (σ 1) v := by
      intro w; funext j; by_cases hj : j = σ 2
      · subst hj; exact Subsingleton.elim _ _
      · exact Function.update_of_ne hj _ _
    simp only [hupd_id, cMax_const]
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
  -- Pair 1: `σ012 = (0, 1, 2)` and `σ102 = (1, 0, 2)`:
  have h012_p1 : compactPrefixMax G σ012 1 = I1 := by
    let x₀ : ∀ i, G.S i := Classical.arbitrary _
    have hiz := compactInitVal_zero_eq G (by omega) σ012 x₀
    unfold compactInitVal at hiz
    have hpm0 : compactPrefixMax G σ012 0 = 0 := rfl
    rw [hpm0, sub_zero] at hiz; rw [hiz]
    change compactContextValAux G σ012 0 2 (by omega) x₀ = I1
    unfold compactContextValAux I1
    change cMax (fun a : G.S 0 =>
        compactContextValAux G σ012 0 1 (by omega) (Function.update x₀ 0 a) -
        compactContextValAux G σ012 1 1 (by omega) (Function.update x₀ 0 a)) = _
    congr 1; funext a
    rw [h_last2_ctx1 σ012 rfl 0 (by omega), h_last2_ctx1 σ012 rfl 1 (by omega)]
    have hf01 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val ∧ k.val ≤ 1) = {0, 1} := by decide
    have hf11 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val ∧ k.val ≤ 1) = {1} := by decide
    simp only [hf01, hf11, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton]
    change cMax (fun b : G.S 1 =>
        G.U (Function.update (Function.update x₀ 0 a) 1 b) 0 +
        G.U (Function.update (Function.update x₀ 0 a) 1 b) 1) -
      cMax (fun b : G.S 1 => G.U (Function.update (Function.update x₀ 0 a) 1 b) 1) = _
    simp only [hmk_upd01]
  have h012_p2 : compactPrefixMax G σ012 2 = M01 := by
    unfold compactPrefixMax compactContextVal M01
    change cMax (fun x : ∀ i, G.S i => compactContextValAux G σ012 0 1 (by omega) x) = _
    have hfun : (fun x : ∀ i, G.S i => compactContextValAux G σ012 0 1 (by omega) x) =
        fun x : ∀ i, G.S i =>
          cMax (fun b : G.S 1 => G.U (mkP (x 0) b) 0 + G.U (mkP (x 0) b) 1) := by
      funext x
      rw [h_last2_ctx1 σ012 rfl 0 (by omega) x]
      have hf01 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val ∧ k.val ≤ 1) = {0, 1} := by decide
      simp only [hf01, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      congr 1; funext b
      change G.U (Function.update x 1 b) 0 + G.U (Function.update x 1 b) 1 = _
      rw [hmk_upd1 x b]
    rw [hfun]
    have hcont_outer : Continuous (fun x : ∀ i, G.S i =>
        cMax (fun b : G.S 1 => G.U (mkP (x 0) b) 0 + G.U (mkP (x 0) b) 1)) :=
      (continuous_cMax ((hcU 0).add (hcU 1))).comp (continuous_apply 0)
    apply le_antisymm
    · refine (cMax_le_iff hcont_outer).mpr fun x => ?_
      have hcont_b : Continuous (fun b : G.S 1 => G.U (mkP (x 0) b) 0 + G.U (mkP (x 0) b) 1) :=
        ((G.continuousU 0).add (G.continuousU 1)).comp (hcont_mkP_right (x 0))
      exact (cMax_le_iff hcont_b).mpr fun b => le_cMax ((hcU 0).add (hcU 1)) (x 0, b)
    · refine (cMax_le_iff ((hcU 0).add (hcU 1))).mpr fun p => ?_
      have hcont_b : Continuous (fun b : G.S 1 => G.U (mkP p.1 b) 0 + G.U (mkP p.1 b) 1) :=
        ((G.continuousU 0).add (G.continuousU 1)).comp (hcont_mkP_right p.1)
      exact le_trans (le_cMax hcont_b p.2) (le_cMax hcont_outer (mkP p.1 p.2))
  have h102_p1 : compactPrefixMax G σ102 1 = I2 := by
    let x₀ : ∀ i, G.S i := Classical.arbitrary _
    have hiz := compactInitVal_zero_eq G (by omega) σ102 x₀
    unfold compactInitVal at hiz
    have hpm0 : compactPrefixMax G σ102 0 = 0 := rfl
    rw [hpm0, sub_zero] at hiz; rw [hiz]
    change compactContextValAux G σ102 0 2 (by omega) x₀ = I2
    unfold compactContextValAux I2
    have h102_0 : σ102 0 = 1 := by decide
    have h102_1 : σ102 1 = 0 := by decide
    have h102_2 : σ102 2 = 2 := by decide
    change cMax (fun b : G.S (σ102 0) =>
        compactContextValAux G σ102 0 1 (by omega) (Function.update x₀ (σ102 0) b) -
        compactContextValAux G σ102 1 1 (by omega) (Function.update x₀ (σ102 0) b)) = _
    have hcast : ∀ b : G.S 1,
        compactContextValAux G σ102 0 1 (by omega) (Function.update x₀ 1 b) -
        compactContextValAux G σ102 1 1 (by omega) (Function.update x₀ 1 b) =
        cMax (fun a : G.S 0 => G.U (mkP a b) 0 + G.U (mkP a b) 1) -
          cMax (fun a : G.S 0 => G.U (mkP a b) 0) := by
      intro b
      rw [h_last2_ctx1 σ102 h102_2 0 (by omega), h_last2_ctx1 σ102 h102_2 1 (by omega)]
      have hf01 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val ∧ k.val ≤ 1) = {0, 1} := by decide
      have hf11 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val ∧ k.val ≤ 1) = {1} := by decide
      simp only [hf01, hf11, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton]
      have h1 : cMax (fun v : G.S (σ102 1) =>
          G.U (Function.update (Function.update x₀ 1 b) (σ102 1) v) (σ102 0) +
          G.U (Function.update (Function.update x₀ 1 b) (σ102 1) v) (σ102 1)) =
          cMax (fun a : G.S 0 => G.U (mkP a b) 0 + G.U (mkP a b) 1) := by
        rw [h102_1, h102_0]
        congr 1; funext a; rw [hmk_upd10]; exact add_comm _ _
      have h2 : cMax (fun v : G.S (σ102 1) =>
          G.U (Function.update (Function.update x₀ 1 b) (σ102 1) v) (σ102 1)) =
          cMax (fun a : G.S 0 => G.U (mkP a b) 0) := by
        rw [h102_1]
        congr 1; funext a; rw [hmk_upd10]
      rw [h1, h2]
    rw [h102_0]
    exact congrArg cMax (funext hcast)
  have h102_p2 : compactPrefixMax G σ102 2 = M01 := by
    unfold compactPrefixMax compactContextVal M01
    have h102_0 : σ102 0 = 1 := by decide
    have h102_1 : σ102 1 = 0 := by decide
    have h102_2 : σ102 2 = 2 := by decide
    change cMax (fun x : ∀ i, G.S i => compactContextValAux G σ102 0 1 (by omega) x) = _
    have hfun : (fun x : ∀ i, G.S i => compactContextValAux G σ102 0 1 (by omega) x) =
        fun x : ∀ i, G.S i =>
          cMax (fun a : G.S 0 => G.U (mkP a (x 1)) 0 + G.U (mkP a (x 1)) 1) := by
      funext x
      rw [h_last2_ctx1 σ102 h102_2 0 (by omega) x]
      have hf01 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val ∧ k.val ≤ 1) = {0, 1} := by decide
      simp only [hf01, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      rw [h102_1, h102_0]
      congr 1; funext a; rw [hmk_upd0]; exact add_comm _ _
    rw [hfun]
    have hcont_outer : Continuous (fun x : ∀ i, G.S i =>
        cMax (fun a : G.S 0 => G.U (mkP a (x 1)) 0 + G.U (mkP a (x 1)) 1)) :=
      (continuous_cMax (((hcU 0).add (hcU 1)).comp (continuous_snd.prodMk continuous_fst))).comp
        (continuous_apply 1)
    apply le_antisymm
    · refine (cMax_le_iff hcont_outer).mpr fun x => ?_
      have hcont_a : Continuous (fun a : G.S 0 => G.U (mkP a (x 1)) 0 + G.U (mkP a (x 1)) 1) :=
        ((G.continuousU 0).add (G.continuousU 1)).comp (hcont_mkP_left (x 1))
      exact (cMax_le_iff hcont_a).mpr fun a => le_cMax ((hcU 0).add (hcU 1)) (a, x 1)
    · refine (cMax_le_iff ((hcU 0).add (hcU 1))).mpr fun p => ?_
      have hcont_a : Continuous (fun a : G.S 0 => G.U (mkP a p.2) 0 + G.U (mkP a p.2) 1) :=
        ((G.continuousU 0).add (G.continuousU 1)).comp (hcont_mkP_left p.2)
      exact le_trans (le_cMax hcont_a p.1) (le_cMax hcont_outer (mkP p.1 p.2))
  have hpair1 : compactInitVal G σ012 (σ012.symm 1) + compactInitVal G σ102 (σ102.symm 1) ≤
      compactInitVal G σ012 (σ012.symm 0) + compactInitVal G σ102 (σ102.symm 0) := by
    have hs1 : σ012.symm 0 = 0 := rfl
    have hs2 : σ012.symm 1 = 1 := rfl
    have hs3 : σ102.symm 0 = 1 := by decide
    have hs4 : σ102.symm 1 = 0 := by decide
    rw [hs1, hs2, hs3, hs4]
    unfold compactInitVal
    change (compactPrefixMax G σ012 2 - compactPrefixMax G σ012 1) +
        (compactPrefixMax G σ102 1 - compactPrefixMax G σ102 0) ≤
      (compactPrefixMax G σ012 1 - compactPrefixMax G σ012 0) +
        (compactPrefixMax G σ102 2 - compactPrefixMax G σ102 1)
    have hpm0a : compactPrefixMax G σ012 0 = 0 := rfl
    have hpm0b : compactPrefixMax G σ102 0 = 0 := rfl
    rw [hpm0a, hpm0b, h012_p1, h012_p2, h102_p1, h102_p2]
    linarith
  -- Pair 2: `σ201 = (2, 0, 1)` and `σ210 = (2, 1, 0)`:
  have h201_vals : compactInitVal G σ201 1 = I1 ∧ compactInitVal G σ201 2 = M3 - KA := by
    have h201_0 : σ201 0 = 2 := by decide
    have h201_1 : σ201 1 = 0 := by decide
    have h201_2 : σ201 2 = 1 := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
    have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
    have hctx11 : ∀ x : ∀ i, G.S i, compactContextValAux G σ201 1 1 (by omega) x = I1 := by
      intro x; unfold compactContextValAux I1
      change cMax (fun v : G.S (σ201 1) =>
          cMax (fun w : G.S (σ201 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val),
            G.U (Function.update (Function.update x (σ201 1) v) (σ201 2) w) (σ201 k)) -
          cMax (fun w : G.S (σ201 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ201 1) v) (σ201 2) w) (σ201 k))) = _
      rw [h201_1, h201_2]
      simp only [hf1, hf2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton,
        h201_1, h201_2, hmk_upd01]
    have hctx01 : ∀ x : ∀ i, G.S i, compactContextValAux G σ201 0 1 (by omega) x = KA := by
      intro x; unfold compactContextValAux KA
      change cMax (fun v : G.S (σ201 1) =>
          cMax (fun w : G.S (σ201 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val),
            G.U (Function.update (Function.update x (σ201 1) v) (σ201 2) w) (σ201 k)) -
          cMax (fun w : G.S (σ201 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ201 1) v) (σ201 2) w) (σ201 k))) = _
      rw [h201_1, h201_2]
      have hsum012 : ∀ (y : ∀ i, G.S i),
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val), G.U y (σ201 k) =
            G.U y 0 + G.U y 1 + G.U y 2 := by
        intro y
        have hfull : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
        rw [hfull, Fin.sum_univ_three, h201_0, h201_1, h201_2]; ring
      simp only [hsum012, hf2, Finset.sum_singleton, h201_2, hmk_upd01]
    have hp1 : compactPrefixMax G σ201 1 = KA - I1 := by
      let x₀ : ∀ i, G.S i := Classical.arbitrary _
      have hiz := compactInitVal_zero_eq G (by omega) σ201 x₀
      unfold compactInitVal at hiz
      have hpm0 : compactPrefixMax G σ201 0 = 0 := rfl
      rw [hpm0, sub_zero] at hiz; rw [hiz]
      change compactContextValAux G σ201 0 2 (by omega) x₀ = KA - I1
      unfold compactContextValAux; simp only [hctx01, hctx11, cMax_const]
    have hp2 : compactPrefixMax G σ201 2 = KA := by
      unfold compactPrefixMax compactContextVal
      change cMax (fun x : ∀ i, G.S i => compactContextValAux G σ201 0 1 (by omega) x) = KA
      simp only [hctx01, cMax_const]
    have hp3 : compactPrefixMax G σ201 3 = M3 := compactPrefixMax_top G σ201 (by omega)
    unfold compactInitVal
    change compactPrefixMax G σ201 2 - compactPrefixMax G σ201 1 = I1 ∧
      compactPrefixMax G σ201 3 - compactPrefixMax G σ201 2 = M3 - KA
    rw [hp1, hp2, hp3]; exact ⟨by ring, rfl⟩
  have h210_vals : compactInitVal G σ210 1 = I2 ∧ compactInitVal G σ210 2 = M3 - KB := by
    have h210_0 : σ210 0 = 2 := by decide
    have h210_1 : σ210 1 = 1 := by decide
    have h210_2 : σ210 2 = 0 := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
    have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
    have hctx11 : ∀ x : ∀ i, G.S i, compactContextValAux G σ210 1 1 (by omega) x = I2 := by
      intro x; unfold compactContextValAux I2
      change cMax (fun v : G.S (σ210 1) =>
          cMax (fun w : G.S (σ210 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val),
            G.U (Function.update (Function.update x (σ210 1) v) (σ210 2) w) (σ210 k)) -
          cMax (fun w : G.S (σ210 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ210 1) v) (σ210 2) w) (σ210 k))) = _
      rw [h210_1, h210_2]
      simp only [hf1, hf2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton,
        h210_1, h210_2, hmk_upd10]
      congr 1; funext b; congr 1; congr 1; funext a; exact add_comm _ _
    have hctx01 : ∀ x : ∀ i, G.S i, compactContextValAux G σ210 0 1 (by omega) x = KB := by
      intro x; unfold compactContextValAux KB
      change cMax (fun v : G.S (σ210 1) =>
          cMax (fun w : G.S (σ210 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val),
            G.U (Function.update (Function.update x (σ210 1) v) (σ210 2) w) (σ210 k)) -
          cMax (fun w : G.S (σ210 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ210 1) v) (σ210 2) w) (σ210 k))) = _
      rw [h210_1, h210_2]
      have hsum012 : ∀ (y : ∀ i, G.S i),
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val), G.U y (σ210 k) =
            G.U y 0 + G.U y 1 + G.U y 2 := by
        intro y
        have hfull : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
        rw [hfull, Fin.sum_univ_three, h210_0, h210_1, h210_2]; ring
      simp only [hsum012, hf2, Finset.sum_singleton, h210_2, hmk_upd10]
    have hp1 : compactPrefixMax G σ210 1 = KB - I2 := by
      let x₀ : ∀ i, G.S i := Classical.arbitrary _
      have hiz := compactInitVal_zero_eq G (by omega) σ210 x₀
      unfold compactInitVal at hiz
      have hpm0 : compactPrefixMax G σ210 0 = 0 := rfl
      rw [hpm0, sub_zero] at hiz; rw [hiz]
      change compactContextValAux G σ210 0 2 (by omega) x₀ = KB - I2
      unfold compactContextValAux; simp only [hctx01, hctx11, cMax_const]
    have hp2 : compactPrefixMax G σ210 2 = KB := by
      unfold compactPrefixMax compactContextVal
      change cMax (fun x : ∀ i, G.S i => compactContextValAux G σ210 0 1 (by omega) x) = KB
      simp only [hctx01, cMax_const]
    have hp3 : compactPrefixMax G σ210 3 = M3 := compactPrefixMax_top G σ210 (by omega)
    unfold compactInitVal
    change compactPrefixMax G σ210 2 - compactPrefixMax G σ210 1 = I2 ∧
      compactPrefixMax G σ210 3 - compactPrefixMax G σ210 2 = M3 - KB
    rw [hp1, hp2, hp3]; exact ⟨by ring, rfl⟩
  have hpair2 : compactInitVal G σ201 (σ201.symm 1) + compactInitVal G σ210 (σ210.symm 1) ≤
      compactInitVal G σ201 (σ201.symm 0) + compactInitVal G σ210 (σ210.symm 0) := by
    have hs1 : σ201.symm 0 = 1 := by decide
    have hs2 : σ201.symm 1 = 2 := by decide
    have hs3 : σ210.symm 0 = 2 := by decide
    have hs4 : σ210.symm 1 = 1 := by decide
    rw [hs1, hs2, hs3, hs4, h201_vals.1, h201_vals.2, h210_vals.1, h210_vals.2]
    linarith
  -- Pair 3: `σ021 = (0, 2, 1)` and `σ120 = (1, 2, 0)`:
  have h021_vals : compactInitVal G σ021 0 = LA ∧ compactInitVal G σ021 2 = M3 - KA := by
    have h021_0 : σ021 0 = 0 := by decide
    have h021_1 : σ021 1 = 2 := by decide
    have h021_2 : σ021 2 = 1 := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
    have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
    have hsum012 : ∀ (y : ∀ i, G.S i),
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val), G.U y (σ021 k) =
          G.U y 0 + G.U y 1 + G.U y 2 := by
      intro y
      have hfull : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
      rw [hfull, Fin.sum_univ_three, h021_0, h021_1, h021_2]; ring
    have hupd2 : ∀ (x : ∀ i, G.S i) (c : G.S 2), Function.update x 2 c = x := fun x c => by
      funext i; by_cases hi : i = 2
      · subst hi; exact Subsingleton.elim _ _
      · exact Function.update_of_ne hi _ _
    have hctx01 : ∀ x : ∀ i, G.S i,
        compactContextValAux G σ021 0 1 (by omega) x =
          cMax (fun b : G.S 1 =>
            G.U (mkP (x 0) b) 0 + G.U (mkP (x 0) b) 1 + G.U (mkP (x 0) b) 2) -
          cMax (fun b : G.S 1 => G.U (mkP (x 0) b) 1) := by
      intro x; unfold compactContextValAux
      change cMax (fun v : G.S (σ021 1) =>
          cMax (fun w : G.S (σ021 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val),
            G.U (Function.update (Function.update x (σ021 1) v) (σ021 2) w) (σ021 k)) -
          cMax (fun w : G.S (σ021 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ021 1) v) (σ021 2) w) (σ021 k))) = _
      rw [h021_1, h021_2]
      simp only [hupd2, cMax_const, hsum012, hf2, Finset.sum_singleton, h021_2, hmk_upd1]
    have hctx11 : ∀ x : ∀ i, G.S i,
        compactContextValAux G σ021 1 1 (by omega) x =
          cMax (fun b : G.S 1 => G.U (mkP (x 0) b) 1 + G.U (mkP (x 0) b) 2) -
          cMax (fun b : G.S 1 => G.U (mkP (x 0) b) 1) := by
      intro x; unfold compactContextValAux
      change cMax (fun v : G.S (σ021 1) =>
          cMax (fun w : G.S (σ021 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val),
            G.U (Function.update (Function.update x (σ021 1) v) (σ021 2) w) (σ021 k)) -
          cMax (fun w : G.S (σ021 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ021 1) v) (σ021 2) w) (σ021 k))) = _
      rw [h021_1, h021_2]
      simp only [hupd2, cMax_const, hf1, hf2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
        Finset.sum_singleton, h021_1, h021_2, hmk_upd1]
      congr 1; congr 1; funext b; exact add_comm _ _
    have hp1 : compactInitVal G σ021 0 = LA := by
      let x₀ : ∀ i, G.S i := Classical.arbitrary _
      change compactInitVal G σ021 ⟨0, by omega⟩ = LA
      rw [compactInitVal_zero_eq G (by omega) σ021 x₀]
      change compactContextValAux G σ021 0 2 (by omega) x₀ = LA
      unfold compactContextValAux LA
      change cMax (fun v : G.S (σ021 0) =>
          compactContextValAux G σ021 0 1 (by omega) (Function.update x₀ (σ021 0) v) -
          compactContextValAux G σ021 1 1 (by omega) (Function.update x₀ (σ021 0) v)) = _
      rw [h021_0]; simp only [hctx01, hctx11, Function.update_self]
      congr 1; funext a; ring
    have hp2 : compactPrefixMax G σ021 2 = KA := by
      unfold compactPrefixMax compactContextVal KA
      change cMax (fun x : ∀ i, G.S i => compactContextValAux G σ021 0 1 (by omega) x) = _
      simp only [hctx01]
      exact cMax_comp_surj
        (fun a : G.S 0 =>
          cMax (fun b : G.S 1 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
          cMax (fun b : G.S 1 => G.U (mkP a b) 1))
        (fun a => ⟨mkP a (Classical.arbitrary _), rfl⟩)
    have hp3 : compactPrefixMax G σ021 3 = M3 := compactPrefixMax_top G σ021 (by omega)
    refine ⟨hp1, ?_⟩
    unfold compactInitVal
    change compactPrefixMax G σ021 3 - compactPrefixMax G σ021 2 = M3 - KA
    rw [hp2, hp3]
  have h120_vals : compactInitVal G σ120 0 = LB ∧ compactInitVal G σ120 2 = M3 - KB := by
    have h120_0 : σ120 0 = 1 := by decide
    have h120_1 : σ120 1 = 2 := by decide
    have h120_2 : σ120 2 = 0 := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
    have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
    have hsum012 : ∀ (y : ∀ i, G.S i),
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val), G.U y (σ120 k) =
          G.U y 0 + G.U y 1 + G.U y 2 := by
      intro y
      have hfull : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
      rw [hfull, Fin.sum_univ_three, h120_0, h120_1, h120_2]; ring
    have hupd2 : ∀ (x : ∀ i, G.S i) (c : G.S 2), Function.update x 2 c = x := fun x c => by
      funext i; by_cases hi : i = 2
      · subst hi; exact Subsingleton.elim _ _
      · exact Function.update_of_ne hi _ _
    have hctx01 : ∀ x : ∀ i, G.S i,
        compactContextValAux G σ120 0 1 (by omega) x =
          cMax (fun a : G.S 0 =>
            G.U (mkP a (x 1)) 0 + G.U (mkP a (x 1)) 1 + G.U (mkP a (x 1)) 2) -
          cMax (fun a : G.S 0 => G.U (mkP a (x 1)) 0) := by
      intro x; unfold compactContextValAux
      change cMax (fun v : G.S (σ120 1) =>
          cMax (fun w : G.S (σ120 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val),
            G.U (Function.update (Function.update x (σ120 1) v) (σ120 2) w) (σ120 k)) -
          cMax (fun w : G.S (σ120 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ120 1) v) (σ120 2) w) (σ120 k))) = _
      rw [h120_1, h120_2]
      simp only [hupd2, cMax_const, hsum012, hf2, Finset.sum_singleton, h120_2, hmk_upd0]
    have hctx11 : ∀ x : ∀ i, G.S i,
        compactContextValAux G σ120 1 1 (by omega) x =
          cMax (fun a : G.S 0 => G.U (mkP a (x 1)) 0 + G.U (mkP a (x 1)) 2) -
          cMax (fun a : G.S 0 => G.U (mkP a (x 1)) 0) := by
      intro x; unfold compactContextValAux
      change cMax (fun v : G.S (σ120 1) =>
          cMax (fun w : G.S (σ120 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val),
            G.U (Function.update (Function.update x (σ120 1) v) (σ120 2) w) (σ120 k)) -
          cMax (fun w : G.S (σ120 2) => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
            G.U (Function.update (Function.update x (σ120 1) v) (σ120 2) w) (σ120 k))) = _
      rw [h120_1, h120_2]
      simp only [hupd2, cMax_const, hf1, hf2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
        Finset.sum_singleton, h120_1, h120_2, hmk_upd0]
      congr 1; congr 1; funext a; exact add_comm _ _
    have hp1 : compactInitVal G σ120 0 = LB := by
      let x₀ : ∀ i, G.S i := Classical.arbitrary _
      change compactInitVal G σ120 ⟨0, by omega⟩ = LB
      rw [compactInitVal_zero_eq G (by omega) σ120 x₀]
      change compactContextValAux G σ120 0 2 (by omega) x₀ = LB
      unfold compactContextValAux LB
      change cMax (fun v : G.S (σ120 0) =>
          compactContextValAux G σ120 0 1 (by omega) (Function.update x₀ (σ120 0) v) -
          compactContextValAux G σ120 1 1 (by omega) (Function.update x₀ (σ120 0) v)) = _
      rw [h120_0]; simp only [hctx01, hctx11, Function.update_self]
      congr 1; funext b; ring
    have hp2 : compactPrefixMax G σ120 2 = KB := by
      unfold compactPrefixMax compactContextVal KB
      change cMax (fun x : ∀ i, G.S i => compactContextValAux G σ120 0 1 (by omega) x) = _
      simp only [hctx01]
      exact cMax_comp_surj
        (fun b : G.S 1 =>
          cMax (fun a : G.S 0 => G.U (mkP a b) 0 + G.U (mkP a b) 1 + G.U (mkP a b) 2) -
          cMax (fun a : G.S 0 => G.U (mkP a b) 0))
        (fun b => ⟨mkP (Classical.arbitrary _) b, rfl⟩)
    have hp3 : compactPrefixMax G σ120 3 = M3 := compactPrefixMax_top G σ120 (by omega)
    refine ⟨hp1, ?_⟩
    unfold compactInitVal
    change compactPrefixMax G σ120 3 - compactPrefixMax G σ120 2 = M3 - KB
    rw [hp2, hp3]
  have hpair3 : compactInitVal G σ021 (σ021.symm 1) + compactInitVal G σ120 (σ120.symm 1) ≤
      compactInitVal G σ021 (σ021.symm 0) + compactInitVal G σ120 (σ120.symm 0) := by
    have hs1 : σ021.symm 0 = 0 := by decide
    have hs2 : σ021.symm 1 = 2 := by decide
    have hs3 : σ120.symm 0 = 2 := by decide
    have hs4 : σ120.symm 1 = 0 := by decide
    rw [hs1, hs2, hs3, hs4, h021_vals.1, h021_vals.2, h120_vals.1, h120_vals.2]
    linarith
  unfold compactRoseVal
  have hfact_pos : (0 : ℝ) < (Nat.factorial 3 : ℝ) := by exact_mod_cast Nat.factorial_pos 3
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

/-- **Theorem 4B (Mixed Finite Games) — Passive-Third-Party Symmetric-Agency Payoff Dominance**:
In any 3-player finite game where player `2` is passive (`Subsingleton (G.A 2)`), players `0` and
`1` have symmetric causal agency (`e : G.A 0 ≃ G.A 1`), and `G.U x 1 ≤ G.U x 0` everywhere, we
have `mixedRoseVal G 1 ≤ mixedRoseVal G 0`! -/
theorem mixedRoseVal_three_passive_sym_payoff_dominance (G : NPlayerGame 3 ℝ)
    [Subsingleton (G.A 2)]
    (e : G.A 0 ≃ G.A 1)
    (hsym : ∀ (x : ∀ i, G.A i) (k : Fin 3),
      G.U (fun i =>
        match i with
        | ⟨0, _⟩ => e.symm (x 1)
        | ⟨1, _⟩ => e (x 0)
        | ⟨2, _⟩ => x 2) k = G.U x k)
    (hdom : ∀ x, G.U x 1 ≤ G.U x 0) :
    mixedRoseVal G 1 ≤ mixedRoseVal G 0 := by
  have hsub2 : Subsingleton (G.mixed.S 2) := inferInstanceAs (Subsingleton (Simplex (G.A 2)))
  refine @compactRoseVal_three_passive_sym_payoff_dominance G.mixed hsub2 (simplexEquiv e)
    (fun μ k => ?_) (fun μ => ?_)
  · let μ' : ∀ i, Simplex (G.A i) := μ
    let swapA : (∀ i, G.A i) ≃ (∀ i, G.A i) :=
      { toFun := fun x i =>
          match i with | ⟨0, _⟩ => e.symm (x 1) | ⟨1, _⟩ => e (x 0) | ⟨2, _⟩ => x 2
        invFun := fun x i =>
          match i with | ⟨0, _⟩ => e.symm (x 1) | ⟨1, _⟩ => e (x 0) | ⟨2, _⟩ => x 2
        left_inv := fun x => funext fun i => by fin_cases i <;> simp
        right_inv := fun x => funext fun i => by fin_cases i <;> simp }
    let ν : ∀ i, Simplex (G.A i) := fun i =>
      match i with
      | ⟨0, _⟩ => (simplexEquiv e).symm (μ' 1)
      | ⟨1, _⟩ => simplexEquiv e (μ' 0)
      | ⟨2, _⟩ => μ' 2
    change ∑ x : ∀ i, G.A i, (∏ i : Fin 3, (ν i).1 (x i)) * G.U x k =
      ∑ x : ∀ i, G.A i, (∏ i : Fin 3, (μ' i).1 (x i)) * G.U x k
    rw [← Equiv.sum_comp swapA]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hUeq : G.U (swapA x) k = G.U x k := hsym x k
    rw [hUeq]
    congr 1
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    dsimp [ν, swapA, simplexEquiv]
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    ring
  · let μ' : ∀ i, Simplex (G.A i) := μ
    change ∑ x : ∀ i, G.A i, (∏ i : Fin 3, (μ' i).1 (x i)) * G.U x 1 ≤
      ∑ x : ∀ i, G.A i, (∏ i : Fin 3, (μ' i).1 (x i)) * G.U x 0
    refine Finset.sum_le_sum fun x _ => ?_
    exact mul_le_mul_of_nonneg_left (hdom x) (Finset.prod_nonneg fun i _ => (μ' i).2.1 (x i))

end NPlayerMixedPayoffDominance

/-! ### §3 Sharp `n = 3` Mixed-ROSE Counterexamples (Both Directions) -/

section MixedThreeCounterexamples

/-! #### Counterexample 1: Asymmetric Agency / Bystander Externality (`U_0 = U_1 + 1`) -/

/-- Raw payoff table over `ℝ` for the 3-player bystander externality game. -/
def bystanderPayoffReal (b : Bool) (i : Fin 3) : ℝ :=
  match b, i with
  | false, ⟨0, _⟩ => 10
  | false, ⟨1, _⟩ => 9
  | false, ⟨2, _⟩ => 0
  | true,  ⟨0, _⟩ => 1
  | true,  ⟨1, _⟩ => 0
  | true,  ⟨2, _⟩ => 100

/-- 3-player bystander externality game over `ℝ`. -/
def bystanderGameReal : NPlayerGame 3 ℝ where
  A := BystanderAct
  U x i := bystanderPayoffReal (bystanderChoice x) i

private theorem finMax_bool_eq_real (f : Bool → ℝ) : finMax f = max (f false) (f true) := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun b => by cases b <;> simp
  · exact max_le (le_finMax f false) (le_finMax f true)

/-- Helper: `finMax` commutes with `Rat.cast : ℚ → ℝ`. -/
private theorem finMax_ratCast {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) :
    finMax (fun a => (f a : ℝ)) = ((finMax f : ℚ) : ℝ) := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => by exact_mod_cast le_finMax f a
  · rcases finMax_exists f with ⟨a₀, ha₀⟩
    rw [ha₀]
    exact le_finMax (fun a => (f a : ℝ)) a₀

/-- Map a rational `NPlayerGame n ℚ` to a real `NPlayerGame n ℝ` via `Rat.cast`. -/
private def NPlayerGame.ratCast {n : ℕ} (G : NPlayerGame n ℚ) : NPlayerGame n ℝ where
  A := G.A
  U x i := (G.U x i : ℝ)

private theorem contextValAux_ratCast {n : ℕ} (G : NPlayerGame n ℚ) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ i, G.A i),
      contextValAux G.ratCast σ a r hr x = ((contextValAux G σ a r hr x : ℚ) : ℝ)
  | 0, hr, a, x => by
    unfold contextValAux
    change finMax (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          ((G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k) : ℚ) : ℝ)) = _
    have hfn : (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          ((G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k) : ℚ) : ℝ)) =
        fun v : G.A (σ ⟨n - 1, by omega⟩) =>
          ((∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k) : ℚ) : ℝ) := by
      funext v; simp only [← Rat.coe_castHom, ← map_sum]
    rw [hfn, finMax_ratCast]
  | r + 1, hr, a, x => by
    unfold contextValAux
    change finMax (fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        contextValAux G.ratCast σ a r (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
        contextValAux G.ratCast σ (n - 1 - r) r (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) = _
    have hfn : (fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        contextValAux G.ratCast σ a r (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
        contextValAux G.ratCast σ (n - 1 - r) r (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) =
        fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          ((contextValAux G σ a r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
            contextValAux G σ (n - 1 - r) r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) : ℚ) : ℝ) := by
      funext v
      have h1 := contextValAux_ratCast G σ r (by omega) a
        (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      have h2 := contextValAux_ratCast G σ r (by omega) (n - 1 - r)
        (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      exact (congrArg₂ (· - ·) h1 h2).trans (by rw [Rat.cast_sub])
    rw [hfn, finMax_ratCast]

private theorem roseVal_ratCast {n : ℕ} (G : NPlayerGame n ℚ) (i : Fin n) :
    roseVal G.ratCast i = ((roseVal G i : ℚ) : ℝ) := by
  have hpm : ∀ (σ : Equiv.Perm (Fin n)) (k : ℕ),
      prefixMax G.ratCast σ k = ((prefixMax G σ k : ℚ) : ℝ) := fun σ k => by
    unfold prefixMax
    split_ifs with h
    · unfold contextVal
      change finMax (fun x : ∀ i, G.A i =>
          contextValAux G.ratCast σ 0 (n - 1 - (k - 1)) (by omega) x) =
        ((finMax (fun x : ∀ i, G.A i =>
          contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x) : ℚ) : ℝ)
      have hfn : (fun x : ∀ i, G.A i =>
          contextValAux G.ratCast σ 0 (n - 1 - (k - 1)) (by omega) x) =
          fun x => ((contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x : ℚ) : ℝ) :=
        funext fun x => contextValAux_ratCast G σ _ _ 0 x
      rw [hfn, finMax_ratCast]
    · simp
  unfold roseVal initVal
  simp_rw [hpm]
  simp only [← Rat.coe_castHom, ← map_sub, ← map_sum]
  rw [map_div₀, map_natCast]

/-- **3-Player Mixed ROSE Fails Payoff Dominance Under Asymmetric Agency (`U_0 = U_1 + 1`)**:
In `bystanderGameReal`, `U x 0 = U x 1 + 1` in EVERY outcome, yet
`mixedRoseVal bystanderGameReal 0 = 11 / 2 < 9 = mixedRoseVal bystanderGameReal 1`! -/
theorem mixedRoseVal_bystander_violates_payoff_dominance :
    (∀ x, bystanderGameReal.U x 0 = bystanderGameReal.U x 1 + 1) ∧
    mixedRoseVal bystanderGameReal 0 = 11 / 2 ∧
    mixedRoseVal bystanderGameReal 1 = 9 ∧
    mixedRoseVal bystanderGameReal 0 < mixedRoseVal bystanderGameReal 1 := by
  have hdom : ∀ x, bystanderGameReal.U x 0 = bystanderGameReal.U x 1 + 1 := fun x => by
    change bystanderPayoffReal (bystanderChoice x) 0 =
      bystanderPayoffReal (bystanderChoice x) 1 + 1
    cases bystanderChoice x <;> norm_num [bystanderPayoffReal]
  have hsub : ∀ j : Fin 3, j ≠ 1 → Subsingleton (bystanderGameReal.A j) := by
    intro j hj; fin_cases j
    · exact inferInstanceAs (Subsingleton Unit)
    · exact absurd rfl hj
    · exact inferInstanceAs (Subsingleton Unit)
  have hEq : ∀ k : Fin 3, mixedRoseVal bystanderGameReal k = ((roseVal bystanderGame k : ℚ) : ℝ) :=
    fun k => by
      rw [mixedRoseVal_singleMover bystanderGameReal 1 hsub k]
      have hsame : bystanderGameReal = bystanderGame.ratCast := by
        dsimp [bystanderGameReal, NPlayerGame.ratCast, bystanderGame]
        congr 1; funext x i
        cases bystanderChoice x <;> fin_cases i <;> norm_num [bystanderPayoffReal, bystanderPayoff]
      rw [hsame, roseVal_ratCast]
  have hpure := roseVal_bystander_violates_payoff_dominance
  have h0 : mixedRoseVal bystanderGameReal 0 = 11 / 2 := by
    rw [hEq 0, hpure.2.1]; norm_num
  have h1 : mixedRoseVal bystanderGameReal 1 = 9 := by
    rw [hEq 1, hpure.2.2.1]; norm_num
  exact ⟨hdom, h0, h1, by rw [h0, h1]; norm_num⟩

/-! #### Counterexample 2: 100% Symmetric Agency Still Fails for Mixed ROSE With Active Player 2 -/

/-- Construct a `Simplex Bool` with probability `t` on `true` and `1 - t` on `false`. -/
private def mkBoolSimplex (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Simplex Bool :=
  ⟨fun b => if b then t else 1 - t,
    ⟨fun b => by cases b <;> dsimp <;> linarith, by rw [Fintype.sum_bool]; simp⟩⟩

/-- Bilinear interpolation from the four corners `(0,0), (1,0), (0,1), (1,1)` of `[0,1]²`. -/
private def bi (v00 v10 v01 v11 t s : ℝ) : ℝ :=
  (1 - t) * (1 - s) * v00 + t * (1 - s) * v10 + (1 - t) * s * v01 + t * s * v11

private theorem continuous_bi_s (v00 v10 v01 v11 t : ℝ) :
    Continuous (fun q : Simplex Bool => bi v00 v10 v01 v11 t (q.1 true)) := by
  unfold bi
  have hq : Continuous (fun q : Simplex Bool => q.1 true) := continuous_simplex_apply true
  exact ((((continuous_const.mul (continuous_const.sub hq)).mul continuous_const).add
    ((continuous_const.mul (continuous_const.sub hq)).mul continuous_const)).add
    ((continuous_const.mul hq).mul continuous_const)).add
    ((continuous_const.mul hq).mul continuous_const)

/-- **4-Corner Bilinear Bound**: Any separately-affine function `f : ℝ → ℝ → ℝ` that is `≤ B`
at all 4 corners `(t_lo, 0), (t_lo, 1), (t_hi, 0), (t_hi, 1)` satisfies `f t s ≤ B` throughout
`[t_lo, t_hi] × [0, 1]`. -/
private theorem bilinear_le_of_corners (f : ℝ → ℝ → ℝ) (t_lo t_hi B : ℝ)
    (hf_s : ∀ t s, f t s = (1 - s) * f t 0 + s * f t 1)
    (hf_t : ∀ t s, f t s = (1 - t) * f 0 s + t * f 1 s)
    (h00 : f t_lo 0 ≤ B) (h01 : f t_lo 1 ≤ B) (h10 : f t_hi 0 ≤ B) (h11 : f t_hi 1 ≤ B)
    {t s : ℝ} (ht_lo : t_lo ≤ t) (ht_hi : t ≤ t_hi) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    f t s ≤ B := by
  have hline : ∀ s₀, f t_lo s₀ ≤ B → f t_hi s₀ ≤ B → f t s₀ ≤ B := by
    intro s₀ hlo hhi
    by_cases hlt : t_lo < t_hi
    · let α : ℝ := (t - t_lo) / (t_hi - t_lo)
      have hden : 0 < t_hi - t_lo := sub_pos.mpr hlt
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht_lo) hden.le
      have hα1 : α ≤ 1 := (div_le_one hden).mpr (by linarith)
      have ht_eq : t = (1 - α) * t_lo + α * t_hi := by
        dsimp [α]; field_simp [hden.ne']; ring
      have hconv : f t s₀ = (1 - α) * f t_lo s₀ + α * f t_hi s₀ := by
        rw [hf_t t s₀, hf_t t_lo s₀, hf_t t_hi s₀, ht_eq]; ring
      rw [hconv]; nlinarith
    · have ht_eq : t = t_lo := by linarith
      rwa [ht_eq]
  rw [hf_s t s]
  have h0 : f t 0 ≤ B := hline 0 h00 h10
  have h1 : f t 1 ≤ B := hline 1 h01 h11
  nlinarith

/-- Single-layer bilinear upper-bound certificate: certifies
`cMax_q (max (L0 t s) (L1 t s) - max (M0 t s) (M1 t s)) ≤ B` on `[t_lo, t_hi]`
from constant multipliers `lam0, lam1 ∈ [0, 1]` and 4 corner checks each. -/
private theorem cert_ctx1_le (L0 L1 M0 M1 : ℝ → ℝ → ℝ)
    (hL0s : ∀ t s, L0 t s = (1 - s) * L0 t 0 + s * L0 t 1)
    (hL0t : ∀ t s, L0 t s = (1 - t) * L0 0 s + t * L0 1 s)
    (hL1s : ∀ t s, L1 t s = (1 - s) * L1 t 0 + s * L1 t 1)
    (hL1t : ∀ t s, L1 t s = (1 - t) * L1 0 s + t * L1 1 s)
    (hM0s : ∀ t s, M0 t s = (1 - s) * M0 t 0 + s * M0 t 1)
    (hM0t : ∀ t s, M0 t s = (1 - t) * M0 0 s + t * M0 1 s)
    (hM1s : ∀ t s, M1 t s = (1 - s) * M1 t 0 + s * M1 t 1)
    (hM1t : ∀ t s, M1 t s = (1 - t) * M1 0 s + t * M1 1 s)
    (hc : ∀ t, Continuous (fun q : Simplex Bool =>
      max (L0 t (q.1 true)) (L1 t (q.1 true)) - max (M0 t (q.1 true)) (M1 t (q.1 true))))
    (t_lo t_hi lam0 lam1 B : ℝ)
    (hl0a : 0 ≤ lam0) (hl0b : lam0 ≤ 1) (hl1a : 0 ≤ lam1) (hl1b : lam1 ≤ 1)
    (h0_00 : L0 t_lo 0 - ((1 - lam0) * M0 t_lo 0 + lam0 * M1 t_lo 0) ≤ B)
    (h0_01 : L0 t_lo 1 - ((1 - lam0) * M0 t_lo 1 + lam0 * M1 t_lo 1) ≤ B)
    (h0_10 : L0 t_hi 0 - ((1 - lam0) * M0 t_hi 0 + lam0 * M1 t_hi 0) ≤ B)
    (h0_11 : L0 t_hi 1 - ((1 - lam0) * M0 t_hi 1 + lam0 * M1 t_hi 1) ≤ B)
    (h1_00 : L1 t_lo 0 - ((1 - lam1) * M0 t_lo 0 + lam1 * M1 t_lo 0) ≤ B)
    (h1_01 : L1 t_lo 1 - ((1 - lam1) * M0 t_lo 1 + lam1 * M1 t_lo 1) ≤ B)
    (h1_10 : L1 t_hi 0 - ((1 - lam1) * M0 t_hi 0 + lam1 * M1 t_hi 0) ≤ B)
    (h1_11 : L1 t_hi 1 - ((1 - lam1) * M0 t_hi 1 + lam1 * M1 t_hi 1) ≤ B)
    {t : ℝ} (ht_lo : t_lo ≤ t) (ht_hi : t ≤ t_hi) :
    cMax (fun q : Simplex Bool =>
      max (L0 t (q.1 true)) (L1 t (q.1 true)) - max (M0 t (q.1 true)) (M1 t (q.1 true))) ≤ B := by
  refine (cMax_le_iff (hc t)).mpr fun q => ?_
  set s := q.1 true
  have hs0 : 0 ≤ s := q.2.1 true
  have hs1 : s ≤ 1 := by
    have hp := q.2.2; rw [Fintype.sum_bool] at hp; linarith [q.2.1 false]
  have hle0 : L0 t s - ((1 - lam0) * M0 t s + lam0 * M1 t s) ≤ B :=
    bilinear_le_of_corners (fun t s => L0 t s - ((1 - lam0) * M0 t s + lam0 * M1 t s))
      t_lo t_hi B
      (fun t s => by rw [hL0s t s, hM0s t s, hM1s t s]; ring)
      (fun t s => by rw [hL0t t s, hM0t t s, hM1t t s]; ring)
      h0_00 h0_01 h0_10 h0_11 ht_lo ht_hi hs0 hs1
  have hle1 : L1 t s - ((1 - lam1) * M0 t s + lam1 * M1 t s) ≤ B :=
    bilinear_le_of_corners (fun t s => L1 t s - ((1 - lam1) * M0 t s + lam1 * M1 t s))
      t_lo t_hi B
      (fun t s => by rw [hL1s t s, hM0s t s, hM1s t s]; ring)
      (fun t s => by rw [hL1t t s, hM0t t s, hM1t t s]; ring)
      h1_00 h1_01 h1_10 h1_11 ht_lo ht_hi hs0 hs1
  have hM0_le : (1 - lam0) * M0 t s + lam0 * M1 t s ≤ max (M0 t s) (M1 t s) := by
    have := le_max_left (M0 t s) (M1 t s); have := le_max_right (M0 t s) (M1 t s); nlinarith
  have hM1_le : (1 - lam1) * M0 t s + lam1 * M1 t s ≤ max (M0 t s) (M1 t s) := by
    have := le_max_left (M0 t s) (M1 t s); have := le_max_right (M0 t s) (M1 t s); nlinarith
  have hmax : max (L0 t s) (L1 t s) ≤ B + max (M0 t s) (M1 t s) :=
    max_le (by linarith) (by linarith)
  linarith

/-- Two-layer bilinear difference certificate: certifies
`V0(t) - V1(t) ≤ B` on `[t_lo, t_hi]` by exhibiting a reference strategy `s_ref ∈ [0, 1]` for `V1`,
a branch `L1c ∈ {L10, L11}` and dominant `M_dom ∈ {M0, M1}` at `s_ref`, and multipliers
`lam0, lam1 ∈ [0, 1]` with 4 corner checks each! -/
private theorem cert_ctx1_diff_le (L00 L01 L10 L11 M0 M1 : ℝ → ℝ → ℝ)
    (h00s : ∀ t s, L00 t s = (1 - s) * L00 t 0 + s * L00 t 1)
    (h00t : ∀ t s, L00 t s = (1 - t) * L00 0 s + t * L00 1 s)
    (h01s : ∀ t s, L01 t s = (1 - s) * L01 t 0 + s * L01 t 1)
    (h01t : ∀ t s, L01 t s = (1 - t) * L01 0 s + t * L01 1 s)
    (h10t : ∀ t s, L10 t s = (1 - t) * L10 0 s + t * L10 1 s)
    (h11t : ∀ t s, L11 t s = (1 - t) * L11 0 s + t * L11 1 s)
    (hM0s : ∀ t s, M0 t s = (1 - s) * M0 t 0 + s * M0 t 1)
    (hM0t : ∀ t s, M0 t s = (1 - t) * M0 0 s + t * M0 1 s)
    (hM1s : ∀ t s, M1 t s = (1 - s) * M1 t 0 + s * M1 t 1)
    (hM1t : ∀ t s, M1 t s = (1 - t) * M1 0 s + t * M1 1 s)
    (hc0 : ∀ t, Continuous (fun q : Simplex Bool =>
      max (L00 t (q.1 true)) (L01 t (q.1 true)) - max (M0 t (q.1 true)) (M1 t (q.1 true))))
    (hc1 : ∀ t, Continuous (fun q : Simplex Bool =>
      max (L10 t (q.1 true)) (L11 t (q.1 true)) - max (M0 t (q.1 true)) (M1 t (q.1 true))))
    (t_lo t_hi s_ref : ℝ) (hsr0 : 0 ≤ s_ref) (hsr1 : s_ref ≤ 1)
    (c1 cm : Bool) (lam0 lam1 B : ℝ)
    (hl0a : 0 ≤ lam0) (hl0b : lam0 ≤ 1) (hl1a : 0 ≤ lam1) (hl1b : lam1 ≤ 1)
    (hm_lo : (if cm then M0 t_lo s_ref else M1 t_lo s_ref) ≤
      (if cm then M1 t_lo s_ref else M0 t_lo s_ref))
    (hm_hi : (if cm then M0 t_hi s_ref else M1 t_hi s_ref) ≤
      (if cm then M1 t_hi s_ref else M0 t_hi s_ref))
    (h0_00 : L00 t_lo 0 - ((1 - lam0) * M0 t_lo 0 + lam0 * M1 t_lo 0) -
      ((if c1 then L11 t_lo s_ref else L10 t_lo s_ref) -
       (if cm then M1 t_lo s_ref else M0 t_lo s_ref)) ≤ B)
    (h0_01 : L00 t_lo 1 - ((1 - lam0) * M0 t_lo 1 + lam0 * M1 t_lo 1) -
      ((if c1 then L11 t_lo s_ref else L10 t_lo s_ref) -
       (if cm then M1 t_lo s_ref else M0 t_lo s_ref)) ≤ B)
    (h0_10 : L00 t_hi 0 - ((1 - lam0) * M0 t_hi 0 + lam0 * M1 t_hi 0) -
      ((if c1 then L11 t_hi s_ref else L10 t_hi s_ref) -
       (if cm then M1 t_hi s_ref else M0 t_hi s_ref)) ≤ B)
    (h0_11 : L00 t_hi 1 - ((1 - lam0) * M0 t_hi 1 + lam0 * M1 t_hi 1) -
      ((if c1 then L11 t_hi s_ref else L10 t_hi s_ref) -
       (if cm then M1 t_hi s_ref else M0 t_hi s_ref)) ≤ B)
    (h1_00 : L01 t_lo 0 - ((1 - lam1) * M0 t_lo 0 + lam1 * M1 t_lo 0) -
      ((if c1 then L11 t_lo s_ref else L10 t_lo s_ref) -
       (if cm then M1 t_lo s_ref else M0 t_lo s_ref)) ≤ B)
    (h1_01 : L01 t_lo 1 - ((1 - lam1) * M0 t_lo 1 + lam1 * M1 t_lo 1) -
      ((if c1 then L11 t_lo s_ref else L10 t_lo s_ref) -
       (if cm then M1 t_lo s_ref else M0 t_lo s_ref)) ≤ B)
    (h1_10 : L01 t_hi 0 - ((1 - lam1) * M0 t_hi 0 + lam1 * M1 t_hi 0) -
      ((if c1 then L11 t_hi s_ref else L10 t_hi s_ref) -
       (if cm then M1 t_hi s_ref else M0 t_hi s_ref)) ≤ B)
    (h1_11 : L01 t_hi 1 - ((1 - lam1) * M0 t_hi 1 + lam1 * M1 t_hi 1) -
      ((if c1 then L11 t_hi s_ref else L10 t_hi s_ref) -
       (if cm then M1 t_hi s_ref else M0 t_hi s_ref)) ≤ B)
    {t : ℝ} (ht_lo : t_lo ≤ t) (ht_hi : t ≤ t_hi) :
    cMax (fun q : Simplex Bool =>
      max (L00 t (q.1 true)) (L01 t (q.1 true)) - max (M0 t (q.1 true)) (M1 t (q.1 true))) -
    cMax (fun q : Simplex Bool =>
      max (L10 t (q.1 true)) (L11 t (q.1 true)) - max (M0 t (q.1 true)) (M1 t (q.1 true))) ≤ B := by
  let q_ref : Simplex Bool := mkBoolSimplex s_ref hsr0 hsr1
  have hq_val : q_ref.1 true = s_ref := rfl
  have hV1_ge : max (L10 t s_ref) (L11 t s_ref) - max (M0 t s_ref) (M1 t s_ref) ≤
      cMax (fun q : Simplex Bool =>
        max (L10 t (q.1 true)) (L11 t (q.1 true)) - max (M0 t (q.1 true)) (M1 t (q.1 true))) := by
    have h := le_cMax (hc1 t) q_ref
    simpa [hq_val] using h
  -- Dominant `M` at `s_ref` throughout `[t_lo, t_hi]`:
  have hMdom : max (M0 t s_ref) (M1 t s_ref) = if cm then M1 t s_ref else M0 t s_ref := by
    have hdiff_le : (if cm then M0 t s_ref else M1 t s_ref) -
        (if cm then M1 t s_ref else M0 t s_ref) ≤ 0 := by
      refine bilinear_le_of_corners
        (fun t _ => (if cm then M0 t s_ref else M1 t s_ref) -
          (if cm then M1 t s_ref else M0 t s_ref))
        t_lo t_hi 0
        (fun _ _ => by ring)
        (fun t _ => by cases cm <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          rw [hM0t t s_ref, hM1t t s_ref] <;> ring)
        (by linarith) (by linarith) (by linarith) (by linarith) ht_lo ht_hi le_rfl (by norm_num)
    cases cm
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdiff_le ⊢
      exact max_eq_left (by linarith)
    · simp only [↓reduceIte] at hdiff_le ⊢
      exact max_eq_right (by linarith)
  have hL1_ge : (if c1 then L11 t s_ref else L10 t s_ref) ≤ max (L10 t s_ref) (L11 t s_ref) := by
    cases c1
    · exact le_max_left _ _
    · exact le_max_right _ _
  set V1_lb : ℝ := (if c1 then L11 t s_ref else L10 t s_ref) -
    (if cm then M1 t s_ref else M0 t s_ref)
  have hV1_lb_le : V1_lb ≤ cMax (fun q : Simplex Bool =>
      max (L10 t (q.1 true)) (L11 t (q.1 true)) - max (M0 t (q.1 true)) (M1 t (q.1 true))) := by
    dsimp [V1_lb]; rw [← hMdom]; linarith
  have hV0_le : cMax (fun q : Simplex Bool =>
      max (L00 t (q.1 true)) (L01 t (q.1 true)) - max (M0 t (q.1 true)) (M1 t (q.1 true))) ≤
      B + V1_lb := by
    refine (cMax_le_iff (hc0 t)).mpr fun q => ?_
    set s := q.1 true
    have hs0 : 0 ≤ s := q.2.1 true
    have hs1 : s ≤ 1 := by
      have hp := q.2.2; rw [Fintype.sum_bool] at hp; linarith [q.2.1 false]
    have hL1c_t : ∀ t' : ℝ,
        (if c1 then L11 t' s_ref else L10 t' s_ref) =
        (1 - t') * (if c1 then L11 0 s_ref else L10 0 s_ref) +
        t' * (if c1 then L11 1 s_ref else L10 1 s_ref) := fun t' => by
      cases c1
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact h10t t' s_ref
      · simp only [↓reduceIte]; exact h11t t' s_ref
    have hMcm_t : ∀ t' : ℝ,
        (if cm then M1 t' s_ref else M0 t' s_ref) =
        (1 - t') * (if cm then M1 0 s_ref else M0 0 s_ref) +
        t' * (if cm then M1 1 s_ref else M0 1 s_ref) := fun t' => by
      cases cm
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hM0t t' s_ref
      · simp only [↓reduceIte]; exact hM1t t' s_ref
    have hle0 : L00 t s - ((1 - lam0) * M0 t s + lam0 * M1 t s) - V1_lb ≤ B :=
      bilinear_le_of_corners
        (fun t s => L00 t s - ((1 - lam0) * M0 t s + lam0 * M1 t s) -
          ((if c1 then L11 t s_ref else L10 t s_ref) -
           (if cm then M1 t s_ref else M0 t s_ref)))
        t_lo t_hi B
        (fun t s => by rw [h00s t s, hM0s t s, hM1s t s]; ring)
        (fun t s => by rw [h00t t s, hM0t t s, hM1t t s, hL1c_t t, hMcm_t t]; ring)
        h0_00 h0_01 h0_10 h0_11 ht_lo ht_hi hs0 hs1
    have hle1 : L01 t s - ((1 - lam1) * M0 t s + lam1 * M1 t s) - V1_lb ≤ B :=
      bilinear_le_of_corners
        (fun t s => L01 t s - ((1 - lam1) * M0 t s + lam1 * M1 t s) -
          ((if c1 then L11 t s_ref else L10 t s_ref) -
           (if cm then M1 t s_ref else M0 t s_ref)))
        t_lo t_hi B
        (fun t s => by rw [h01s t s, hM0s t s, hM1s t s]; ring)
        (fun t s => by rw [h01t t s, hM0t t s, hM1t t s, hL1c_t t, hMcm_t t]; ring)
        h1_00 h1_01 h1_10 h1_11 ht_lo ht_hi hs0 hs1
    have hM0_le : (1 - lam0) * M0 t s + lam0 * M1 t s ≤ max (M0 t s) (M1 t s) := by
      have := le_max_left (M0 t s) (M1 t s); have := le_max_right (M0 t s) (M1 t s); nlinarith
    have hM1_le : (1 - lam1) * M0 t s + lam1 * M1 t s ≤ max (M0 t s) (M1 t s) := by
      have := le_max_left (M0 t s) (M1 t s); have := le_max_right (M0 t s) (M1 t s); nlinarith
    have hmax : max (L00 t s) (L01 t s) ≤ B + V1_lb + max (M0 t s) (M1 t s) :=
      max_le (by linarith) (by linarith)
    linarith
  linarith

/-- Helper: place `(v0, v1, v2)` at `(σ 0, σ 1, σ 2)` in a `Fin 3 → Bool` profile. -/
private def putByPerm (σ : Equiv.Perm (Fin 3)) (v0 v1 v2 : Bool) : Fin 3 → Bool :=
  fun i => match σ.symm i with | ⟨0, _⟩ => v0 | ⟨1, _⟩ => v1 | ⟨2, _⟩ => v2

/-- Expected sum over `k ≥ a` in a `Bool³` game with fixed last-player pure action `c_val`
equals the bilinear interpolation `bi` of its 4 corners in `(t, s)`. -/
private theorem bool3_expected_eq_bi (U : Bool → Bool → Bool → Fin 3 → ℝ)
    (σ : Equiv.Perm (Fin 3)) (a : ℕ) (c_val : Bool) (p q : Simplex Bool) :
    let G : NPlayerGame 3 ℝ := ⟨fun _ => Bool, fun x k => U (x 0) (x 1) (x 2) k⟩
    let μ : ∀ _ : Fin 3, Simplex Bool := fun i =>
      match σ.symm i with | ⟨0, _⟩ => p | ⟨1, _⟩ => q | ⟨2, _⟩ => pureStrat c_val
    let val : Bool → Bool → ℝ := fun b0 b1 =>
      let x := putByPerm σ b0 b1 c_val
      ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val), U (x 0) (x 1) (x 2) (σ k)
    ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val), expectedPayoff G μ (σ k) =
      bi (val false false) (val true false) (val false true) (val true true)
        (p.1 true) (q.1 true) := by
  intro G μ val
  have hp_f : p.1 false = 1 - p.1 true := by
    have h := p.2.2; rw [Fintype.sum_bool] at h; linarith
  have hq_f : q.1 false = 1 - q.1 true := by
    have h := q.2.2; rw [Fintype.sum_bool] at h; linarith
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun t => putByPerm σ t.1 t.2.1 t.2.2
      invFun := fun x => (x (σ 0), x (σ 1), x (σ 2))
      left_inv := fun ⟨b0, b1, b2⟩ => by
        simp [putByPerm]
      right_inv := fun x => funext fun i => by
        dsimp [putByPerm]
        have h := Equiv.apply_symm_apply σ i
        match hidx : σ.symm i with
        | ⟨0, _⟩ => rw [← h, hidx]; rfl
        | ⟨1, _⟩ => rw [← h, hidx]; rfl
        | ⟨2, _⟩ => rw [← h, hidx]; rfl }
  have hswap : ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val), expectedPayoff G μ (σ k) =
      ∑ x : Fin 3 → Bool, (∏ i : Fin 3, (μ i).1 (x i)) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val), U (x 0) (x 1) (x 2) (σ k) := by
    unfold expectedPayoff
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hswap, ← Equiv.sum_comp e]
  simp_rw [Fintype.sum_prod_type]
  have hprod_e : ∀ (b0 b1 b2 : Bool),
      ∏ i : Fin 3, (μ i).1 (e (b0, b1, b2) i) =
        p.1 b0 * q.1 b1 * (pureStrat c_val).1 b2 := fun b0 b1 b2 => by
    rw [← Equiv.prod_comp σ, Fin.prod_univ_three]
    dsimp [μ, e, putByPerm]
    simp only [Equiv.symm_apply_apply]
    rfl
  simp_rw [hprod_e]
  have hinner : ∀ b0 b1 : Bool,
      ∑ b2 : Bool, p.1 b0 * q.1 b1 * (pureStrat c_val).1 b2 *
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
          U (e (b0, b1, b2) 0) (e (b0, b1, b2) 1) (e (b0, b1, b2) 2) (σ k) =
      p.1 b0 * q.1 b1 * val b0 b1 := fun b0 b1 => by
    rw [Finset.sum_eq_single c_val]
    · simp [e, val]
    · intro b2 _ hb2; simp [hb2]
    · intro h; exact absurd (Finset.mem_univ c_val) h
  simp_rw [hinner, Fintype.sum_bool, hp_f, hq_f]
  unfold bi
  ring

/-- Exact closed form of `compactContextValAux` at depth `1` on any 3-player `Bool³` game:
eliminates the innermost player `σ 2` analytically via `cMax_simplex_linear`. -/
private theorem bool3_ctx1_eq (U : Bool → Bool → Bool → Fin 3 → ℝ)
    (σ : Equiv.Perm (Fin 3)) (a : ℕ) (μ : ∀ _ : Fin 3, Simplex Bool) :
    let G : NPlayerGame 3 ℝ := ⟨fun _ => Bool, fun x k => U (x 0) (x 1) (x 2) k⟩
    let L : Bool → ℝ → ℝ → ℝ := fun c_val =>
      let val : Bool → Bool → ℝ := fun b0 b1 =>
        let x := putByPerm σ b0 b1 c_val
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val), U (x 0) (x 1) (x 2) (σ k)
      bi (val false false) (val true false) (val false true) (val true true)
    let M : Bool → ℝ → ℝ → ℝ := fun c_val =>
      let val : Bool → Bool → ℝ := fun b0 b1 =>
        let x := putByPerm σ b0 b1 c_val
        U (x 0) (x 1) (x 2) (σ 2)
      bi (val false false) (val true false) (val false true) (val true true)
    compactContextValAux G.mixed σ a 1 (by omega) μ =
      cMax (fun q : Simplex Bool =>
        max (L false ((μ (σ 0)).1 true) (q.1 true)) (L true ((μ (σ 0)).1 true) (q.1 true)) -
        max (M false ((μ (σ 0)).1 true) (q.1 true)) (M true ((μ (σ 0)).1 true) (q.1 true))) := by
  intro G L M
  change cMax (fun q : Simplex Bool =>
      cMax (fun r : Simplex Bool =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
          expectedPayoff G (Function.update (Function.update μ (σ 1) q) (σ 2) r) (σ k)) -
      cMax (fun r : Simplex Bool =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
          expectedPayoff G (Function.update (Function.update μ (σ 1) q) (σ 2) r) (σ k))) = _
  congr 1; funext q
  have hinner : ∀ (a' : ℕ),
      cMax (fun r : Simplex Bool =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a' ≤ k.val),
          expectedPayoff G (Function.update (Function.update μ (σ 1) q) (σ 2) r) (σ k)) =
      max (∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a' ≤ k.val),
            expectedPayoff G
              (fun i => match σ.symm i with
                | ⟨0, _⟩ => μ (σ 0) | ⟨1, _⟩ => q | ⟨2, _⟩ => pureStrat false) (σ k))
          (∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a' ≤ k.val),
            expectedPayoff G
              (fun i => match σ.symm i with
                | ⟨0, _⟩ => μ (σ 0) | ⟨1, _⟩ => q | ⟨2, _⟩ => pureStrat true) (σ k)) := by
    intro a'
    let μ_c : Bool → (∀ _ : Fin 3, Simplex Bool) := fun c_val i =>
      match σ.symm i with | ⟨0, _⟩ => μ (σ 0) | ⟨1, _⟩ => q | ⟨2, _⟩ => pureStrat c_val
    have hlin : (fun r : Simplex Bool =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a' ≤ k.val),
          expectedPayoff G (Function.update (Function.update μ (σ 1) q) (σ 2) r) (σ k)) =
        fun r : Simplex Bool => ∑ c_val : Bool, r.1 c_val *
          ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a' ≤ k.val),
            expectedPayoff G (μ_c c_val) (σ k) := by
      funext r
      have hupd_eq : ∀ (x : Fin 3 → Bool),
          (∏ i : Fin 3, (Function.update (Function.update μ (σ 1) q) (σ 2) r i).1 (x i)) =
          ∑ c_val : Bool, r.1 c_val * (∏ i : Fin 3, (μ_c c_val i).1 (x i)) := fun x => by
        rw [← Equiv.prod_comp σ, Fin.prod_univ_three]
        have h0 : Function.update (Function.update μ (σ 1) q) (σ 2) r (σ 0) = μ (σ 0) := by
          have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; revert this; decide
          have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; revert this; decide
          simp [Function.update_of_ne, h01, h02]
        have h1 : Function.update (Function.update μ (σ 1) q) (σ 2) r (σ 1) = q := by
          have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; revert this; decide
          simp [Function.update_of_ne, h12]
        have h2 : Function.update (Function.update μ (σ 1) q) (σ 2) r (σ 2) = r := by simp
        rw [h0, h1, h2]
        rw [Finset.sum_eq_single (x (σ 2))]
        · rw [← Equiv.prod_comp σ, Fin.prod_univ_three]
          dsimp [μ_c]; simp only [Equiv.symm_apply_apply, pureStrat_apply, ↓reduceIte]; ring
        · intro c_val _ hc
          rw [← Equiv.prod_comp σ, Fin.prod_univ_three]
          dsimp [μ_c]
          simp only [Equiv.symm_apply_apply, pureStrat_apply, hc.symm, ↓reduceIte]
          ring
        · intro h; exact absurd (Finset.mem_univ _) h
      have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin 3 => a' ≤ k.val),
          expectedPayoff G (Function.update (Function.update μ (σ 1) q) (σ 2) r) (σ k) =
          ∑ c_val : Bool, r.1 c_val * expectedPayoff G (μ_c c_val) (σ k) := fun k _ => by
        unfold expectedPayoff
        simp_rw [hupd_eq, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c_val _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c_val _ => (Finset.mul_sum _ _ _).symm
    rw [hlin, cMax_simplex_linear, finMax_bool_eq_real]
  rw [hinner a, hinner 2]
  have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
  rw [bool3_expected_eq_bi U σ a false (μ (σ 0)) q,
      bool3_expected_eq_bi U σ a true (μ (σ 0)) q,
      bool3_expected_eq_bi U σ 2 false (μ (σ 0)) q,
      bool3_expected_eq_bi U σ 2 true (μ (σ 0)) q]
  simp only [hf2, Finset.sum_singleton]
  rfl

/-- Base symmetric 3-player `Bool³` payoff table (small integers, `U_0 ≥ U_1` everywhere,
and `U(b, a, c) = U(a, b, c)` identically for all three players!). -/
def mixedSym3BasePayoff (a b c : Bool) (i : Fin 3) : ℝ :=
  match a, b, c, i with
  | false, false, false, ⟨0, _⟩ => 2
  | false, false, false, ⟨1, _⟩ => 1
  | false, false, false, ⟨2, _⟩ => 17
  | false, false, true,  ⟨0, _⟩ => 18
  | false, false, true,  ⟨1, _⟩ => 6
  | false, false, true,  ⟨2, _⟩ => 8
  | false, true,  false, ⟨0, _⟩ => 14
  | false, true,  false, ⟨1, _⟩ => 14
  | false, true,  false, ⟨2, _⟩ => 14
  | true,  false, false, ⟨0, _⟩ => 14
  | true,  false, false, ⟨1, _⟩ => 14
  | true,  false, false, ⟨2, _⟩ => 14
  | false, true,  true,  ⟨0, _⟩ => 6
  | false, true,  true,  ⟨1, _⟩ => 6
  | false, true,  true,  ⟨2, _⟩ => 16
  | true,  false, true,  ⟨0, _⟩ => 6
  | true,  false, true,  ⟨1, _⟩ => 6
  | true,  false, true,  ⟨2, _⟩ => 16
  | true,  true,  false, ⟨0, _⟩ => 12
  | true,  true,  false, ⟨1, _⟩ => 3
  | true,  true,  false, ⟨2, _⟩ => 2
  | true,  true,  true,  ⟨0, _⟩ => 16
  | true,  true,  true,  ⟨1, _⟩ => 7
  | true,  true,  true,  ⟨2, _⟩ => 6

/-- Base 3-player `Bool³` game with symmetric agency between players `0` and `1`. -/
def mixedSym3BaseGame : NPlayerGame 3 ℝ where
  A _ := Bool
  U x i := mixedSym3BasePayoff (x 0) (x 1) (x 2) i

/-- **Strict** symmetric 3-player `Bool³` counterexample for mixed-strategy ROSE:
obtained by shifting player `0`'s payoffs in `mixedSym3BaseGame` up by `+1/20`, ensuring
`U(b, a, c) = U(a, b, c)` for all three players AND strict `U x 1 < U x 0` everywhere! -/
noncomputable def mixedFullSym3Game : NPlayerGame 3 ℝ :=
  mixedSym3BaseGame.shift (fun i => if i = 0 then (1 / 20 : ℝ) else 0)

/-! #### Modular Analytic Bounds on `mixedSym3BaseGame` -/

private abbrev σ012 : Equiv.Perm (Fin 3) := 1
private abbrev σ102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev σ201 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
private abbrev σ210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private abbrev σ021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private abbrev σ120 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private theorem bi_s (v00 v10 v01 v11 t s : ℝ) :
    bi v00 v10 v01 v11 t s = (1 - s) * bi v00 v10 v01 v11 t 0 + s * bi v00 v10 v01 v11 t 1 := by
  unfold bi; ring

private theorem bi_t (v00 v10 v01 v11 t s : ℝ) :
    bi v00 v10 v01 v11 t s = (1 - t) * bi v00 v10 v01 v11 0 s + t * bi v00 v10 v01 v11 1 s := by
  unfold bi; ring

private theorem cont_bi_diff
    (a00 a10 a01 a11 b00 b10 b01 b11 c00 c10 c01 c11 d00 d10 d01 d11 t : ℝ) :
    Continuous (fun q : Simplex Bool =>
      max (bi a00 a10 a01 a11 t (q.1 true)) (bi b00 b10 b01 b11 t (q.1 true)) -
      max (bi c00 c10 c01 c11 t (q.1 true)) (bi d00 d10 d01 d11 t (q.1 true))) :=
  ((continuous_bi_s _ _ _ _ _).max (continuous_bi_s _ _ _ _ _)).sub
    ((continuous_bi_s _ _ _ _ _).max (continuous_bi_s _ _ _ _ _))

/-- Concrete default strategy profile for `mixedSym3BaseGame`. -/
private noncomputable def baseProfile3 : ∀ i : Fin 3, mixedSym3BaseGame.mixed.S i :=
  fun _ => mkBoolSimplex 0 le_rfl (by norm_num)

/-- Specialization of `bool3_ctx1_eq` directly to `Function.update baseProfile3 (σ 0) p`. -/
private theorem mixedSym3_ctx1_update (σ : Equiv.Perm (Fin 3)) (a : ℕ) (p : Simplex Bool) :
    let L : Bool → ℝ → ℝ → ℝ := fun c_val =>
      let val : Bool → Bool → ℝ := fun b0 b1 =>
        let x := putByPerm σ b0 b1 c_val
        ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
          mixedSym3BasePayoff (x 0) (x 1) (x 2) (σ k)
      bi (val false false) (val true false) (val false true) (val true true)
    let M : Bool → ℝ → ℝ → ℝ := fun c_val =>
      let val : Bool → Bool → ℝ := fun b0 b1 =>
        let x := putByPerm σ b0 b1 c_val
        mixedSym3BasePayoff (x 0) (x 1) (x 2) (σ 2)
      bi (val false false) (val true false) (val false true) (val true true)
    compactContextValAux mixedSym3BaseGame.mixed σ a 1 (by omega)
        (Function.update baseProfile3 (σ 0) p) =
      cMax (fun q : Simplex Bool =>
        max (L false (p.1 true) (q.1 true)) (L true (p.1 true) (q.1 true)) -
        max (M false (p.1 true) (q.1 true)) (M true (p.1 true) (q.1 true))) := by
  let μ0 : Fin 3 → Simplex Bool := baseProfile3
  refine (bool3_ctx1_eq mixedSym3BasePayoff σ a (Function.update μ0 (σ 0) p)).trans ?_
  refine congrArg cMax (funext fun q => ?_)
  dsimp only
  rw [Function.update_self]

private theorem continuous_mixedSym3_ctx1 (σ : Equiv.Perm (Fin 3)) (a : ℕ) :
    Continuous (fun p : Simplex Bool =>
      compactContextValAux mixedSym3BaseGame.mixed σ a 1 (by omega)
        (Function.update baseProfile3 (σ 0) p)) :=
  (continuous_compactContextValAux mixedSym3BaseGame.mixed σ 1 (by omega) a).comp
    (continuous_update_right (S := mixedSym3BaseGame.mixed.S) baseProfile3 (σ 0))

private theorem continuous_mixedSym3_ctx1_diff (σ : Equiv.Perm (Fin 3)) :
    Continuous (fun p : Simplex Bool =>
      compactContextValAux mixedSym3BaseGame.mixed σ 0 1 (by omega)
        (Function.update baseProfile3 (σ 0) p) -
      compactContextValAux mixedSym3BaseGame.mixed σ 1 1 (by omega)
        (Function.update baseProfile3 (σ 0) p)) :=
  (continuous_mixedSym3_ctx1 σ 0).sub (continuous_mixedSym3_ctx1 σ 1)

private theorem mixedSym3_P1_eq (σ : Equiv.Perm (Fin 3)) :
    compactPrefixMax mixedSym3BaseGame.mixed σ 1 =
      cMax (fun p : Simplex Bool =>
        compactContextValAux mixedSym3BaseGame.mixed σ 0 1 (by omega)
          (Function.update baseProfile3 (σ 0) p) -
        compactContextValAux mixedSym3BaseGame.mixed σ 1 1 (by omega)
          (Function.update baseProfile3 (σ 0) p)) := by
  have hiz := compactInitVal_zero_eq mixedSym3BaseGame.mixed (by omega) σ baseProfile3
  unfold compactInitVal at hiz
  have hpm0 : compactPrefixMax mixedSym3BaseGame.mixed σ 0 = 0 := rfl
  rw [hpm0, sub_zero] at hiz; rw [hiz]
  rfl

private theorem mixedSym3_P2_eq (σ : Equiv.Perm (Fin 3)) :
    compactPrefixMax mixedSym3BaseGame.mixed σ 2 =
      cMax (fun p : Simplex Bool =>
        compactContextValAux mixedSym3BaseGame.mixed σ 0 1 (by omega)
          (Function.update baseProfile3 (σ 0) p)) := by
  unfold compactPrefixMax compactContextVal
  have hdep : ∀ μ : ∀ i : Fin 3, mixedSym3BaseGame.mixed.S i,
      compactContextValAux mixedSym3BaseGame.mixed σ 0 1 (by omega) μ =
      compactContextValAux mixedSym3BaseGame.mixed σ 0 1 (by omega)
        (Function.update baseProfile3 (σ 0) (μ (σ 0))) := by
    intro μ
    refine compactContextValAux_congr_prefix mixedSym3BaseGame.mixed σ 1 (by omega) 0 μ
      (Function.update baseProfile3 (σ 0) (μ (σ 0))) fun j hj => ?_
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0; exact (Function.update_self (σ 0) (μ (σ 0)) baseProfile3).symm
  change cMax (fun μ : ∀ i : Fin 3, mixedSym3BaseGame.mixed.S i =>
    compactContextValAux mixedSym3BaseGame.mixed σ 0 1 (by omega) μ) = _
  rw [show (fun μ : ∀ i : Fin 3, mixedSym3BaseGame.mixed.S i =>
      compactContextValAux mixedSym3BaseGame.mixed σ 0 1 (by omega) μ) =
      (fun μ : ∀ i : Fin 3, mixedSym3BaseGame.mixed.S i =>
        compactContextValAux mixedSym3BaseGame.mixed σ 0 1 (by omega)
          (Function.update baseProfile3 (σ 0) (μ (σ 0)))) from funext hdep]
  exact cMax_comp_surj
    (fun p : Simplex Bool => compactContextValAux mixedSym3BaseGame.mixed σ 0 1 (by omega)
      (Function.update baseProfile3 (σ 0) p))
    (fun p => ⟨Function.update baseProfile3 (σ 0) p, Function.update_self (σ 0) p baseProfile3⟩)

-- Precomputed `putByPerm` evaluations for all 6 permutations (instant reduction!):
private theorem put_σ012 (a b c : Bool) :
    putByPerm σ012 a b c 0 = a ∧ putByPerm σ012 a b c 1 = b ∧ putByPerm σ012 a b c 2 = c := by
  have h0 : σ012.symm 0 = 0 := by decide
  have h1 : σ012.symm 1 = 1 := by decide
  have h2 : σ012.symm 2 = 2 := by decide
  simp only [putByPerm, h0, h1, h2, and_self]

private theorem put_σ102 (a b c : Bool) :
    putByPerm σ102 a b c 0 = b ∧ putByPerm σ102 a b c 1 = a ∧ putByPerm σ102 a b c 2 = c := by
  have h0 : σ102.symm 0 = 1 := by decide
  have h1 : σ102.symm 1 = 0 := by decide
  have h2 : σ102.symm 2 = 2 := by decide
  simp only [putByPerm, h0, h1, h2, and_self]

private theorem put_σ021 (a b c : Bool) :
    putByPerm σ021 a b c 0 = a ∧ putByPerm σ021 a b c 1 = c ∧ putByPerm σ021 a b c 2 = b := by
  have h0 : σ021.symm 0 = 0 := by decide
  have h1 : σ021.symm 1 = 2 := by decide
  have h2 : σ021.symm 2 = 1 := by decide
  simp only [putByPerm, h0, h1, h2, and_self]

private theorem put_σ120 (a b c : Bool) :
    putByPerm σ120 a b c 0 = c ∧ putByPerm σ120 a b c 1 = a ∧ putByPerm σ120 a b c 2 = b := by
  have h0 : σ120.symm 0 = 2 := by decide
  have h1 : σ120.symm 1 = 0 := by decide
  have h2 : σ120.symm 2 = 1 := by decide
  simp only [putByPerm, h0, h1, h2, and_self]

private theorem put_σ201 (a b c : Bool) :
    putByPerm σ201 a b c 0 = b ∧ putByPerm σ201 a b c 1 = c ∧ putByPerm σ201 a b c 2 = a := by
  have h0 : σ201.symm 0 = 1 := by decide
  have h1 : σ201.symm 1 = 2 := by decide
  have h2 : σ201.symm 2 = 0 := by decide
  simp only [putByPerm, h0, h1, h2, and_self]

private theorem put_σ210 (a b c : Bool) :
    putByPerm σ210 a b c 0 = c ∧ putByPerm σ210 a b c 1 = b ∧ putByPerm σ210 a b c 2 = a := by
  have h0 : σ210.symm 0 = 2 := by decide
  have h1 : σ210.symm 1 = 1 := by decide
  have h2 : σ210.symm 2 = 0 := by decide
  simp only [putByPerm, h0, h1, h2, and_self]

private theorem mixedSym3_P2_012_eq_102 :
    compactPrefixMax mixedSym3BaseGame.mixed σ012 2 =
      compactPrefixMax mixedSym3BaseGame.mixed σ102 2 := by
  rw [mixedSym3_P2_eq σ012, mixedSym3_P2_eq σ102]
  refine congrArg cMax (funext fun p => ?_)
  rw [mixedSym3_ctx1_update σ012 0 p, mixedSym3_ctx1_update σ102 0 p]
  have h012 : σ012 0 = 0 ∧ σ012 1 = 1 ∧ σ012 2 = 2 := by decide
  have h102 : σ102 0 = 1 ∧ σ102 1 = 0 ∧ σ102 2 = 2 := by decide
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
  simp only [hf0, Fin.sum_univ_three, h012, h102, put_σ012, put_σ102, mixedSym3BasePayoff]
  refine congrArg cMax (funext fun q => ?_)
  norm_num

private theorem mixedSym3_P2_021_le : compactPrefixMax mixedSym3BaseGame.mixed σ021 2 ≤ 28 := by
  rw [mixedSym3_P2_eq σ021]
  refine (cMax_le_iff (continuous_mixedSym3_ctx1 σ021 0)).mpr fun p => ?_
  rw [mixedSym3_ctx1_update σ021 0 p]
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
  have hperm : σ021 0 = 0 ∧ σ021 1 = 2 ∧ σ021 2 = 1 := by decide
  simp only [hf0, Fin.sum_univ_three, hperm, put_σ021, mixedSym3BasePayoff]
  norm_num
  have ht0 : 0 ≤ p.1 true := p.2.1 true
  have ht1 : p.1 true ≤ 1 := by
    have hp := p.2.2; rw [Fintype.sum_bool] at hp; linarith [p.2.1 false]
  exact cert_ctx1_le (bi 20 42 32 28) (bi 42 17 28 29) (bi 1 14 6 6) (bi 14 3 6 7)
    (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
    (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
    (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) 0 1 0 1 28
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold bi; norm_num) (by unfold bi; norm_num)
    (by unfold bi; norm_num) (by unfold bi; norm_num)
    (by unfold bi; norm_num) (by unfold bi; norm_num)
    (by unfold bi; norm_num) (by unfold bi; norm_num) ht0 ht1

private theorem mixedSym3_P2_201_le : compactPrefixMax mixedSym3BaseGame.mixed σ201 2 ≤ 28 := by
  rw [mixedSym3_P2_eq σ201]
  refine (cMax_le_iff (continuous_mixedSym3_ctx1 σ201 0)).mpr fun p => ?_
  rw [mixedSym3_ctx1_update σ201 0 p]
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
  have hperm : σ201 0 = 2 ∧ σ201 1 = 0 ∧ σ201 2 = 1 := by decide
  simp only [hf0, Fin.sum_univ_three, hperm, put_σ201, mixedSym3BasePayoff]
  norm_num
  have ht0 : 0 ≤ p.1 true := p.2.1 true
  have ht1 : p.1 true ≤ 1 := by
    have hp := p.2.2; rw [Fintype.sum_bool] at hp; linarith [p.2.1 false]
  exact cert_ctx1_le (bi 20 32 42 28) (bi 42 28 17 29) (bi 1 6 14 6) (bi 14 6 3 7)
    (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
    (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
    (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) 0 1 0 1 28
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold bi; norm_num) (by unfold bi; norm_num)
    (by unfold bi; norm_num) (by unfold bi; norm_num)
    (by unfold bi; norm_num) (by unfold bi; norm_num)
    (by unfold bi; norm_num) (by unfold bi; norm_num) ht0 ht1

private theorem mixedSym3_P2_120_ge : 28 ≤ compactPrefixMax mixedSym3BaseGame.mixed σ120 2 := by
  rw [mixedSym3_P2_eq σ120]
  refine le_trans ?_
    (le_cMax (continuous_mixedSym3_ctx1 σ120 0) (mkBoolSimplex 0 le_rfl (by norm_num)))
  rw [mixedSym3_ctx1_update σ120 0]
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
  have hperm : σ120 0 = 1 ∧ σ120 1 = 2 ∧ σ120 2 = 0 := by decide
  simp only [hf0, Fin.sum_univ_three, hperm, put_σ120, mixedSym3BasePayoff, mkBoolSimplex]
  norm_num
  refine le_trans ?_ (le_cMax (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0)
    (mkBoolSimplex 0 le_rfl (by norm_num)))
  unfold bi mkBoolSimplex; norm_num

private theorem mixedSym3_P2_210_ge : 28 ≤ compactPrefixMax mixedSym3BaseGame.mixed σ210 2 := by
  rw [mixedSym3_P2_eq σ210]
  refine le_trans ?_
    (le_cMax (continuous_mixedSym3_ctx1 σ210 0) (mkBoolSimplex 0 le_rfl (by norm_num)))
  rw [mixedSym3_ctx1_update σ210 0]
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
  have hperm : σ210 0 = 2 ∧ σ210 1 = 1 ∧ σ210 2 = 0 := by decide
  simp only [hf0, Fin.sum_univ_three, hperm, put_σ210, mixedSym3BasePayoff, mkBoolSimplex]
  norm_num
  refine le_trans ?_ (le_cMax (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0)
    (mkBoolSimplex 0 le_rfl (by norm_num)))
  unfold bi mkBoolSimplex; norm_num

private theorem mixedSym3_P1_102_ge : 14 ≤ compactPrefixMax mixedSym3BaseGame.mixed σ102 1 := by
  rw [mixedSym3_P1_eq σ102]
  refine le_trans ?_
    (le_cMax (continuous_mixedSym3_ctx1_diff σ102) (mkBoolSimplex 0 le_rfl (by norm_num)))
  rw [mixedSym3_ctx1_update σ102 0, mixedSym3_ctx1_update σ102 1]
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
  have hperm : σ102 0 = 1 ∧ σ102 1 = 0 ∧ σ102 2 = 2 := by decide
  simp only [hf0, hf1, Fin.sum_univ_three, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    hperm, put_σ102, mixedSym3BasePayoff, mkBoolSimplex]
  norm_num
  have hV0_ge : (26 : ℝ) ≤ cMax (fun q : Simplex Bool =>
      max (bi 20 42 42 17 0 (q.1 true)) (bi 32 28 28 29 0 (q.1 true)) -
      max (bi 17 14 14 2 0 (q.1 true)) (bi 8 16 16 6 0 (q.1 true))) := by
    refine le_trans ?_ (le_cMax (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0)
      (mkBoolSimplex 1 (by norm_num) le_rfl))
    unfold bi mkBoolSimplex; norm_num
  have hV1_le : cMax (fun q : Simplex Bool =>
      max (bi 19 28 28 14 0 (q.1 true)) (bi 26 22 22 22 0 (q.1 true)) -
      max (bi 17 14 14 2 0 (q.1 true)) (bi 8 16 16 6 0 (q.1 true))) ≤ 12 :=
    cert_ctx1_le (bi 19 28 28 14) (bi 26 22 22 22) (bi 17 14 14 2) (bi 8 16 16 6)
      (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
      (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
      (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) 0 0 1 0 12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num) le_rfl le_rfl
  linarith

private theorem mixedSym3_P1_120_ge : 41 / 3 ≤ compactPrefixMax mixedSym3BaseGame.mixed σ120 1 := by
  rw [mixedSym3_P1_eq σ120]
  refine le_trans ?_
    (le_cMax (continuous_mixedSym3_ctx1_diff σ120) (mkBoolSimplex 1 (by norm_num) le_rfl))
  rw [mixedSym3_ctx1_update σ120 0, mixedSym3_ctx1_update σ120 1]
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
  have hperm : σ120 0 = 1 ∧ σ120 1 = 2 ∧ σ120 2 = 0 := by decide
  simp only [hf0, hf1, Fin.sum_univ_three, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    hperm, put_σ120, mixedSym3BasePayoff, mkBoolSimplex]
  norm_num
  have hV0_ge : (28 : ℝ) ≤ cMax (fun q : Simplex Bool =>
      max (bi 20 42 32 28 1 (q.1 true)) (bi 42 17 28 29 1 (q.1 true)) -
      max (bi 2 14 18 6 1 (q.1 true)) (bi 14 12 6 16 1 (q.1 true))) := by
    refine le_trans ?_ (le_cMax (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1)
      (mkBoolSimplex 0 le_rfl (by norm_num)))
    unfold bi mkBoolSimplex; norm_num
  have hV1_le : cMax (fun q : Simplex Bool =>
      max (bi 19 28 26 22 1 (q.1 true)) (bi 28 14 22 22 1 (q.1 true)) -
      max (bi 2 14 18 6 1 (q.1 true)) (bi 14 12 6 16 1 (q.1 true))) ≤ 43 / 3 :=
    cert_ctx1_le (bi 19 28 26 22) (bi 28 14 22 22) (bi 2 14 18 6) (bi 14 12 6 16)
      (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
      (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
      (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) 1 1 (1 / 6) 1 (43 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num) le_rfl le_rfl
  linarith

private theorem mixedSym3_P1_201_ge : 43 / 3 ≤ compactPrefixMax mixedSym3BaseGame.mixed σ201 1 := by
  rw [mixedSym3_P1_eq σ201]
  refine le_trans ?_
    (le_cMax (continuous_mixedSym3_ctx1_diff σ201)
      (mkBoolSimplex (1 / 6) (by norm_num) (by norm_num)))
  rw [mixedSym3_ctx1_update σ201 0, mixedSym3_ctx1_update σ201 1]
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
  have hperm : σ201 0 = 2 ∧ σ201 1 = 0 ∧ σ201 2 = 1 := by decide
  simp only [hf0, hf1, Fin.sum_univ_three, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    hperm, put_σ201, mixedSym3BasePayoff, mkBoolSimplex]
  norm_num
  have hV0_ge : (27 : ℝ) ≤ cMax (fun q : Simplex Bool =>
      max (bi 20 32 42 28 (1 / 6) (q.1 true)) (bi 42 28 17 29 (1 / 6) (q.1 true)) -
      max (bi 1 6 14 6 (1 / 6) (q.1 true)) (bi 14 6 3 7 (1 / 6) (q.1 true))) := by
    refine le_trans ?_ (le_cMax (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (1 / 6))
      (mkBoolSimplex 0 le_rfl (by norm_num)))
    unfold bi mkBoolSimplex; norm_num
  have hV1_le : cMax (fun q : Simplex Bool =>
      max (bi 3 24 28 12 (1 / 6) (q.1 true)) (bi 28 12 15 23 (1 / 6) (q.1 true)) -
      max (bi 1 6 14 6 (1 / 6) (q.1 true)) (bi 14 6 3 7 (1 / 6) (q.1 true))) ≤ 38 / 3 :=
    cert_ctx1_le (bi 3 24 28 12) (bi 28 12 15 23) (bi 1 6 14 6) (bi 14 6 3 7)
      (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
      (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
      (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (1 / 6) (1 / 6) 0 1 (38 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num) le_rfl le_rfl
  linarith

private theorem mixedSym3_P1_012_le : compactPrefixMax mixedSym3BaseGame.mixed σ012 1 ≤ 14 := by
  rw [mixedSym3_P1_eq σ012]
  refine (cMax_le_iff (continuous_mixedSym3_ctx1_diff σ012)).mpr fun p => ?_
  rw [mixedSym3_ctx1_update σ012 0 p, mixedSym3_ctx1_update σ012 1 p]
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
  have hperm : σ012 0 = 0 ∧ σ012 1 = 1 ∧ σ012 2 = 2 := by decide
  simp only [hf0, hf1, Fin.sum_univ_three, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    hperm, put_σ012, mixedSym3BasePayoff]
  norm_num
  rw [← sub_le_iff_le_add]
  set t := p.1 true
  have ht0 : 0 ≤ t := p.2.1 true
  have ht1 : t ≤ 1 := by
    have hp := p.2.2; rw [Fintype.sum_bool] at hp; linarith [p.2.1 false]
  have cert := cert_ctx1_diff_le
    (bi 20 42 42 17) (bi 32 28 28 29) (bi 18 28 28 5) (bi 14 22 22 13)
    (bi 17 14 14 2) (bi 8 16 16 6)
    (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
    (bi_t _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
    (bi_s _ _ _ _) (bi_t _ _ _ _)
    (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  rcases le_total t (1 / 2) with hle1 | hge1
  · exact cert 0 (1 / 2) 1 (by norm_num) le_rfl false true 1 1 14
      (by norm_num) le_rfl (by norm_num) le_rfl
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num) ht0 hle1
  · rcases le_total t (9 / 11) with hle2 | hge2
    · exact cert (1 / 2) (9 / 11) 0 le_rfl (by norm_num) false false 0 0 14
        le_rfl (by norm_num) le_rfl (by norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num) hge1 hle2
    · exact cert (9 / 11) 1 0 le_rfl (by norm_num) false true 1 1 14
        (by norm_num) le_rfl (by norm_num) le_rfl
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num) hge2 ht1

private theorem mixedSym3_P1_021_le : compactPrefixMax mixedSym3BaseGame.mixed σ021 1 ≤ 49 / 4 := by
  rw [mixedSym3_P1_eq σ021]
  refine (cMax_le_iff (continuous_mixedSym3_ctx1_diff σ021)).mpr fun p => ?_
  rw [mixedSym3_ctx1_update σ021 0 p, mixedSym3_ctx1_update σ021 1 p]
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
  have hperm : σ021 0 = 0 ∧ σ021 1 = 2 ∧ σ021 2 = 1 := by decide
  simp only [hf0, hf1, Fin.sum_univ_three, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    hperm, put_σ021, mixedSym3BasePayoff]
  norm_num
  rw [← sub_le_iff_le_add]
  set t := p.1 true
  have ht0 : 0 ≤ t := p.2.1 true
  have ht1 : t ≤ 1 := by
    have hp := p.2.2; rw [Fintype.sum_bool] at hp; linarith [p.2.1 false]
  have cert := cert_ctx1_diff_le
    (bi 20 42 32 28) (bi 42 17 28 29) (bi 18 28 14 22) (bi 28 5 22 13)
    (bi 1 14 6 6) (bi 14 3 6 7)
    (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
    (bi_t _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
    (bi_s _ _ _ _) (bi_t _ _ _ _)
    (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  rcases le_total t (2 / 5) with hle1 | hge1
  · exact cert 0 (2 / 5) 1 (by norm_num) le_rfl true true 1 1 (49 / 4)
      (by norm_num) le_rfl (by norm_num) le_rfl
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num) ht0 hle1
  · rcases le_total t (13 / 24) with hle2 | hge2
    · exact cert (2 / 5) (13 / 24) 0 le_rfl (by norm_num) false true 0 1 (49 / 4)
        le_rfl (by norm_num) (by norm_num) le_rfl
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num) hge1 hle2
    · rcases le_total t (4 / 5) with hle3 | hge3
      · exact cert (13 / 24) (4 / 5) 0 le_rfl (by norm_num) false false 0 0 (49 / 4)
          le_rfl (by norm_num) le_rfl (by norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num) hge2 hle3
      · exact cert (4 / 5) 1 (11 / 12) (by norm_num) (by norm_num) false true 0 0 (49 / 4)
          le_rfl (by norm_num) le_rfl (by norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num) hge3 ht1

private theorem mixedSym3_P1_210_le :
    compactPrefixMax mixedSym3BaseGame.mixed σ210 1 ≤ 303 / 20 := by
  rw [mixedSym3_P1_eq σ210]
  refine (cMax_le_iff (continuous_mixedSym3_ctx1_diff σ210)).mpr fun p => ?_
  rw [mixedSym3_ctx1_update σ210 0 p, mixedSym3_ctx1_update σ210 1 p]
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = Finset.univ := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
  have hperm : σ210 0 = 2 ∧ σ210 1 = 1 ∧ σ210 2 = 0 := by decide
  simp only [hf0, hf1, Fin.sum_univ_three, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    hperm, put_σ210, mixedSym3BasePayoff]
  norm_num
  rw [← sub_le_iff_le_add]
  set t := p.1 true
  have ht0 : 0 ≤ t := p.2.1 true
  have ht1 : t ≤ 1 := by
    have hp := p.2.2; rw [Fintype.sum_bool] at hp; linarith [p.2.1 false]
  have cert := cert_ctx1_diff_le
    (bi 20 32 42 28) (bi 42 28 17 29) (bi 3 24 28 12) (bi 28 12 15 23)
    (bi 2 18 14 6) (bi 14 6 12 16)
    (bi_s _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
    (bi_t _ _ _ _) (bi_t _ _ _ _) (bi_s _ _ _ _) (bi_t _ _ _ _)
    (bi_s _ _ _ _) (bi_t _ _ _ _)
    (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (cont_bi_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  rcases le_total t (1 / 2) with hle1 | hge1
  · exact cert 0 (1 / 2) 0 le_rfl (by norm_num) true true 0 1 (303 / 20)
      le_rfl (by norm_num) (by norm_num) le_rfl
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num)
      (by unfold bi; norm_num) (by unfold bi; norm_num) ht0 hle1
  · rcases le_total t (11 / 20) with hle2 | hge2
    · exact cert (1 / 2) (11 / 20) 0 le_rfl (by norm_num) true false 1 0 (303 / 20)
        (by norm_num) le_rfl le_rfl (by norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num)
        (by unfold bi; norm_num) (by unfold bi; norm_num) hge1 hle2
    · rcases le_total t (2 / 3) with hle3 | hge3
      · exact cert (11 / 20) (2 / 3) (1 / 5) (by norm_num) (by norm_num) true false 1 0 (303 / 20)
          (by norm_num) le_rfl le_rfl (by norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num)
          (by unfold bi; norm_num) (by unfold bi; norm_num) hge2 hle3
      · rcases le_total t (7 / 10) with hle4 | hge4
        · exact cert (2 / 3) (7 / 10) (2 / 5) (by norm_num) (by norm_num) false false 1 0 (303 / 20)
            (by norm_num) le_rfl le_rfl (by norm_num)
            (by unfold bi; norm_num) (by unfold bi; norm_num)
            (by unfold bi; norm_num) (by unfold bi; norm_num)
            (by unfold bi; norm_num) (by unfold bi; norm_num)
            (by unfold bi; norm_num) (by unfold bi; norm_num)
            (by unfold bi; norm_num) (by unfold bi; norm_num) hge3 hle4
        · rcases le_total t (5 / 6) with hle5 | hge5
          · exact cert (7 / 10) (5 / 6) (1 / 2) (by norm_num) (by norm_num)
              false true (1 / 2) 0 (303 / 20)
              (by norm_num) (by norm_num) le_rfl (by norm_num)
              (by unfold bi; norm_num) (by unfold bi; norm_num)
              (by unfold bi; norm_num) (by unfold bi; norm_num)
              (by unfold bi; norm_num) (by unfold bi; norm_num)
              (by unfold bi; norm_num) (by unfold bi; norm_num)
              (by unfold bi; norm_num) (by unfold bi; norm_num) hge4 hle5
          · exact cert (5 / 6) 1 (1 / 2) (by norm_num) (by norm_num)
              false false (1 / 2) (1 / 2) (303 / 20)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by unfold bi; norm_num) (by unfold bi; norm_num)
              (by unfold bi; norm_num) (by unfold bi; norm_num)
              (by unfold bi; norm_num) (by unfold bi; norm_num)
              (by unfold bi; norm_num) (by unfold bi; norm_num)
              (by unfold bi; norm_num) (by unfold bi; norm_num) hge5 ht1

/-- Core analytic gap for `mixedSym3BaseGame`:
`mixedRoseVal mixedSym3BaseGame 0 + 1 / 20 < mixedRoseVal mixedSym3BaseGame 1`. -/
private theorem mixedSym3BaseGame_gap :
    mixedRoseVal mixedSym3BaseGame 0 + 1 / 20 < mixedRoseVal mixedSym3BaseGame 1 := by
  let G := mixedSym3BaseGame
  have hP2_012_102 := mixedSym3_P2_012_eq_102
  have hP2_021_le := mixedSym3_P2_021_le
  have hP2_201_le := mixedSym3_P2_201_le
  have hP2_120_ge := mixedSym3_P2_120_ge
  have hP2_210_ge := mixedSym3_P2_210_ge
  have hP1_102_ge := mixedSym3_P1_102_ge
  have hP1_120_ge := mixedSym3_P1_120_ge
  have hP1_201_ge := mixedSym3_P1_201_ge
  have hP1_012_le := mixedSym3_P1_012_le
  have hP1_021_le := mixedSym3_P1_021_le
  have hP1_210_le := mixedSym3_P1_210_le
  have huniv3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {σ012, σ102, σ201, σ210, σ021, σ120} := by decide
  have hm1 : σ012 ∉ ({σ102, σ201, σ210, σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm2 : σ102 ∉ ({σ201, σ210, σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm3 : σ201 ∉ ({σ210, σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm4 : σ210 ∉ ({σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hm5 : σ021 ∉ ({σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hP3 : ∀ σ : Equiv.Perm (Fin 3),
      compactPrefixMax G.mixed σ 3 =
        cMax (fun μ : ∀ i, G.mixed.S i => ∑ i : Fin 3, G.mixed.U μ i) :=
    fun σ => compactPrefixMax_top G.mixed σ (by omega)
  have hP0 : ∀ σ : Equiv.Perm (Fin 3), compactPrefixMax G.mixed σ 0 = 0 := fun _ => rfl
  have hs012 : σ012.symm 0 = 0 ∧ σ012.symm 1 = 1 := by decide
  have hs102 : σ102.symm 0 = 1 ∧ σ102.symm 1 = 0 := by decide
  have hs201 : σ201.symm 0 = 1 ∧ σ201.symm 1 = 2 := by decide
  have hs210 : σ210.symm 0 = 2 ∧ σ210.symm 1 = 1 := by decide
  have hs021 : σ021.symm 0 = 0 ∧ σ021.symm 1 = 2 := by decide
  have hs120 : σ120.symm 0 = 2 ∧ σ120.symm 1 = 0 := by decide
  unfold mixedRoseVal compactRoseVal
  rw [huniv3]
  simp only [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
    Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton,
    hs012, hs102, hs201, hs210, hs021, hs120, compactInitVal]
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf3]
  change ((compactPrefixMax G.mixed σ012 1 - compactPrefixMax G.mixed σ012 0) +
      ((compactPrefixMax G.mixed σ102 2 - compactPrefixMax G.mixed σ102 1) +
      ((compactPrefixMax G.mixed σ201 2 - compactPrefixMax G.mixed σ201 1) +
      ((compactPrefixMax G.mixed σ210 3 - compactPrefixMax G.mixed σ210 2) +
      ((compactPrefixMax G.mixed σ021 1 - compactPrefixMax G.mixed σ021 0) +
       (compactPrefixMax G.mixed σ120 3 - compactPrefixMax G.mixed σ120 2)))))) / 6 + 1 / 20 <
    ((compactPrefixMax G.mixed σ012 2 - compactPrefixMax G.mixed σ012 1) +
      ((compactPrefixMax G.mixed σ102 1 - compactPrefixMax G.mixed σ102 0) +
      ((compactPrefixMax G.mixed σ201 3 - compactPrefixMax G.mixed σ201 2) +
      ((compactPrefixMax G.mixed σ210 2 - compactPrefixMax G.mixed σ210 1) +
      ((compactPrefixMax G.mixed σ021 3 - compactPrefixMax G.mixed σ021 2) +
       (compactPrefixMax G.mixed σ120 1 - compactPrefixMax G.mixed σ120 0)))))) / 6
  simp only [hP0, hP3]
  linarith

/-- **3-Player Mixed ROSE Fails Payoff Dominance Under 100% Symmetric Agency With Active Player 2**:
In `mixedFullSym3Game`:
1. Swapping players `0` and `1` leaves all three payoffs identical (`U(b,a,c) = U(a,b,c)`),
2. Player `0` strictly outscores Player `1` in EVERY outcome (`U x 1 < U x 0`),
3. Yet `mixedRoseVal mixedFullSym3Game 0 < mixedRoseVal mixedFullSym3Game 1`! -/
theorem mixedRoseVal_fullSym3_violates_payoff_dominance :
    (∀ (x : ∀ _ : Fin 3, Bool) (k : Fin 3),
      mixedFullSym3Game.U (fun i =>
        match i with
        | ⟨0, _⟩ => x 1
        | ⟨1, _⟩ => x 0
        | ⟨2, _⟩ => x 2) k = mixedFullSym3Game.U x k) ∧
    (∀ x, mixedFullSym3Game.U x 1 < mixedFullSym3Game.U x 0) ∧
    mixedRoseVal mixedFullSym3Game 0 < mixedRoseVal mixedFullSym3Game 1 := by
  have hsym : ∀ (x : ∀ _ : Fin 3, Bool) (k : Fin 3),
      mixedFullSym3Game.U (fun i =>
        match i with
        | ⟨0, _⟩ => x 1
        | ⟨1, _⟩ => x 0
        | ⟨2, _⟩ => x 2) k = mixedFullSym3Game.U x k := by
    intro x k
    change mixedSym3BasePayoff (x 1) (x 0) (x 2) k + (if k = 0 then (1 / 20 : ℝ) else 0) =
      mixedSym3BasePayoff (x 0) (x 1) (x 2) k + (if k = 0 then (1 / 20 : ℝ) else 0)
    congr 1
    cases x 0 <;> cases x 1 <;> cases x 2 <;> fin_cases k <;> rfl
  have hdom : ∀ x, mixedFullSym3Game.U x 1 < mixedFullSym3Game.U x 0 := by
    intro x
    change mixedSym3BasePayoff (x 0) (x 1) (x 2) 1 + (if (1 : Fin 3) = 0 then (1 / 20 : ℝ) else 0) <
      mixedSym3BasePayoff (x 0) (x 1) (x 2) 0 + (if (0 : Fin 3) = 0 then (1 / 20 : ℝ) else 0)
    cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num [mixedSym3BasePayoff]
  have h0 : mixedRoseVal mixedFullSym3Game 0 = mixedRoseVal mixedSym3BaseGame 0 + 1 / 20 := by
    unfold mixedFullSym3Game
    rw [mixedRoseVal_shift]
    simp
  have h1 : mixedRoseVal mixedFullSym3Game 1 = mixedRoseVal mixedSym3BaseGame 1 := by
    unfold mixedFullSym3Game
    rw [mixedRoseVal_shift]
    simp
  exact ⟨hsym, hdom, by rw [h0, h1]; exact mixedSym3BaseGame_gap⟩

end MixedThreeCounterexamples

end Rati.Bargaining
