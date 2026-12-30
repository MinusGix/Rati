/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.ConeROSE
import Rati.Bargaining.ImpreciseROSE
import Rati.Bargaining.CarvingInvariance

/-!
# `N`-Player Incomplete-Cone ROSE: Axiomatic Virtual-Price vs. Recursive Strategic Lifting

Extends `Rati.Values.ConeROSE` (2-player axiomatic Cone-ROSE) and `Rati.Bargaining.ROSE` /
`ImpreciseROSE` / `CarvingInvariance` (`N`-player recursive strategic ROSE) to **arbitrary
`n`-player games with incomplete-value cones** — 100% `ℝ`-free over any linearly ordered field
`R` (`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`).

## Core Results

1. **Axiomatic `N`-Player Cone-ROSE (`IsNConeROSE`) & Axiomatic Suite (§1):**
   * `IsNConeROSE U F u p`: positive virtual prices `a : Fin n → R` (`∀ i, 0 < a i`) and a
     common virtual utopia-shortfall `δ` such that `p` maximizes `∑ i, a i * r_i(q)` over `F`
     and satisfies `∀ i, a i * (u i - r_i(p)) = δ`.
   * `nConeROSE_two_iff_coneROSE`: exact coincidence with 2-player `IsConeROSE`.
   * Full axiomatic suite: independent per-completion affine invariance
     (`nConeROSE_per_completion_affine_inv`), completion-cloning invariance
     (`nConeROSE_completion_clone_inv`), arbitrary player-permutation symmetry
     (`nConeROSE_perm_symm`), weak `N`-player cone-Pareto optimality (`nConeROSE_weak_pareto`),
     and disagreement-point invariance (`nConeROSE_disagreement_invariant`).

2. **`N`-Player Multi-Shark & Multi-Proliferation Immunity + Sharp `n ≥ 3` Boundaries (§2):**
   * `nConeROSE_immune_to_sharks_and_proliferation`: on the `n`-player cake game with arbitrary
     cone sizes `k : Fin n → ℕ` (`∀ i, 0 < k i`) and arbitrary personal shark threats
     `S : Fin n → R` (`∀ i, 0 ≤ S i`), `p_rose(some ⟨i, r⟩) = 1 / (n * k i)` is an
     `IsNConeROSE` solution AND is the **unique** interior `IsNConeROSE` solution — 100% immune
     to BOTH multi-player cone proliferation AND arbitrarily large sharks!
   * `nConeROSE_three_player_boundary_degeneracy`: sharp `n = 3` caveat showing that without
     interiority, virtual-price `IsNConeROSE` admits boundary exclusion `(1/2, 1/2, 0)` with
     virtual prices `![1, 1, 1/2]` (contrasting with `n = 2` Random-Dictator Dominance).
   * `nConeROSE_vs_nConeNash_compatible_cloning`: on `1` Alice vs. `k ≥ 2` identical compatible
     Bob clones (`Fin 2`), `IsNConeROSE` uniquely awards Alice `k / (k + 1)` and each Bob clone
     `1 / (k + 1)` (**cloning backfires** and refutes `N`-player Random-Dictator Dominance for
     every `n ≥ 3`!), whereas `N`-player Cone-Nash (`∏_i r_i`) uniquely awards Alice `1 / (k + 1)`
     and each Bob clone `k / (k + 1)` (**cloning hijacks `N`-player Cone-Nash** — proved purely
     algebraically via `(1 - m x)(1 + x)^m ≤ 1`, zero calculus!).

3. **Recursive Strategic `N`-Player Incomplete-Cone ROSE: Ex-Ante vs. Ex-Post (§3):**
   * `NPlayerConeGame n R`: `N`-player strategic game where each player `i : Fin n` has action
     type `A i` and unresolved finite nonempty value cone `U i : ι i → (∀ j, A j) → R`.
   * **Ex-ante cautious recursive ROSE** (`cautiousGame`, `cautiousRoseVal`,
     `cautiousWeightedRoseVal`): exact singleton reduction, completion-cloning invariance,
     cautious Pareto efficiency, uniform threat-resistance, money-redundancy, maximin & sub-max
     bounds, null player, and Lipschitz continuity.
   * **Ex-post completion-profile & credal-order recursive ROSE** (`atCompletion`,
     `impreciseConeRoseLower`, `impreciseConeRoseUpper`, `coneRoseLower`, `coneRoseUpper`):
     - Exact reduction to `ImpreciseROSE` on singletons and to `roseVal` when sharp.
     - **Completion-specific threat-resistance** (`impreciseConeRose_cone_threat_resistant`):
       invariant even when destructive buttons target individual completions `k` of player `j`!
     - **Walley coherent prevision superadditivity / subadditivity** on parallel games,
       exact **Pareto sum sandwich**, **`2^n * n * ε` Lipschitz continuity**, **maximin &
       sub-max sandwich**, **completion-cloning invariance**, and **cone-clarification /
       ordering-refinement monotonicity** (`impreciseConeRose_narrow_cone`).

4. **Exact Two-Way Separation of Ex-Ante vs. Ex-Post Recursive Cone-ROSE (§4):**
   * `cautiousRose_lt_completionRoseLower`: hedging-tax witness (`cautiousRoseVal = 0 < 10 =
     coneRoseLower`).
   * `completionRoseLower_lt_cautiousRose`: adversarial-completion-externality witness
     (`coneRoseLower = 0 < 10 = cautiousRoseVal` for Alice!).

5. **Conservative Utility-Splitting Clone-Proofness for Incomplete Cones (§5):**
   * `cautiousRose_conserved_unanimity_cloneProof` & `coneRoseLower_conserved_unanimity_cloneProof`:
     in the `(k + 1)`-player cooperative unanimity game with an unresolved `m`-valuation cone,
     splitting Alice conservatively into `k ≥ 1` sub-agents leaves Bob's payoff and Alice's total
     lineage payoff **100% invariant to `k`** under BOTH ex-ante and ex-post recursive Cone-ROSE.
-/

namespace Rati.Values

open Rati.Learning Rati.Math Rati.Bargaining

/-! ### §1. Axiomatic `N`-Player Cone-ROSE (`IsNConeROSE`) & Axiomatic Suite -/

section NConeROSECore

variable {n : ℕ} {X R : Type*} [Fintype X] [Nonempty X]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **`N`-Player Robust Cone-ROSE Bargaining Solution (`IsNConeROSE`)**:
For `n` players with finite nonempty cones `U i : ι i → X → R`, feasible lottery set `F`, and
cautious utopia profile `u : Fin n → R`, a lottery `p ∈ F` is an **`N`-player Cone-ROSE**
solution when there exist positive virtual prices `a : Fin n → R` (`∀ i, 0 < a i`) and a common
virtual utopia-shortfall `δ : R` such that:
1. `p` maximizes virtual cautious welfare `∑ i, a i * coneMinRangeAttain (U i) q` over `q ∈ F`,
2. `∀ i, a i * (u i - coneMinRangeAttain (U i) p) = δ` (equal virtual distance *down from
   cautious utopia*). -/
def IsNConeROSE {ι : Fin n → Type*} [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (U : ∀ i : Fin n, ι i → X → R) (F : Set (ProbDist X R)) (u : Fin n → R)
    (p : ProbDist X R) : Prop :=
  p ∈ F ∧
    ∃ (a : Fin n → R) (δ : R),
      (∀ i, 0 < a i) ∧
      (∀ q ∈ F, ∑ i : Fin n, a i * coneMinRangeAttain (U i) q ≤
                ∑ i : Fin n, a i * coneMinRangeAttain (U i) p) ∧
      (∀ i : Fin n, a i * (u i - coneMinRangeAttain (U i) p) = δ)

/-- **`N`-Player Robust Cone-Nash Solution (`IsNConeNash`)** over disagreement-invariant range
attainment (product of cautious attainments `∏ i, coneMinRangeAttain (U i) p`). -/
def IsNConeNashRange {ι : Fin n → Type*} [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (U : ∀ i : Fin n, ι i → X → R) (F : Set (ProbDist X R)) (p : ProbDist X R) : Prop :=
  p ∈ F ∧ (∀ i, 0 ≤ coneMinRangeAttain (U i) p) ∧
    ∀ q ∈ F, (∀ i, 0 ≤ coneMinRangeAttain (U i) q) →
      ∏ i : Fin n, coneMinRangeAttain (U i) q ≤ ∏ i : Fin n, coneMinRangeAttain (U i) p

omit [IsStrictOrderedRing R] in
/-- **Exact `n = 2` Coincidence with `IsConeROSE` (`↔`):** -/
theorem nConeROSE_two_iff_coneROSE.{u} {ι₁ ι₂ : Type u} [Fintype ι₁] [Nonempty ι₁]
    [Fintype ι₂] [Nonempty ι₂] (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (F : Set (ProbDist X R)) (u₁ u₂ : R) (p : ProbDist X R) :
    let ι : Fin 2 → Type u := fun i => match i with | ⟨0, _⟩ => ι₁ | ⟨1, _⟩ => ι₂
    haveI : ∀ i : Fin 2, Fintype (ι i) := fun i =>
      match i with
      | ⟨0, _⟩ => inferInstanceAs (Fintype ι₁)
      | ⟨1, _⟩ => inferInstanceAs (Fintype ι₂)
    haveI : ∀ i : Fin 2, Nonempty (ι i) := fun i =>
      match i with
      | ⟨0, _⟩ => inferInstanceAs (Nonempty ι₁)
      | ⟨1, _⟩ => inferInstanceAs (Nonempty ι₂)
    let U : ∀ i : Fin 2, ι i → X → R := fun i =>
      match i with | ⟨0, _⟩ => U₁ | ⟨1, _⟩ => U₂
    IsNConeROSE U F ![u₁, u₂] p ↔ IsConeROSE U₁ U₂ F u₁ u₂ p := by
  constructor
  · rintro ⟨hpF, a, δ, ha, hsup, hdist⟩
    refine ⟨hpF, a 0, a 1, ha 0, ha 1, fun q hqF => ?_, ?_⟩
    · have h := hsup q hqF
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
      exact h
    · have h0 := hdist 0
      have h1 := hdist 1
      simpa using h0.trans h1.symm
  · rintro ⟨hpF, a₁, a₂, ha₁, ha₂, hsup, hdist⟩
    refine ⟨hpF, ![a₁, a₂], a₁ * (u₁ - coneMinRangeAttain U₁ p),
      fun i => by fin_cases i <;> assumption, fun q hqF => ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      exact hsup q hqF
    · fin_cases i
      · rfl
      · exact hdist.symm

/-- **Independent Per-Completion Affine Invariance of `IsNConeROSE`:**
rescaling every completion `k` of every player `i` by its own `c i k > 0, b i k` leaves
`IsNConeROSE` identically invariant. -/
theorem nConeROSE_per_completion_affine_inv {ι : Fin n → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (U : ∀ i : Fin n, ι i → X → R) (F : Set (ProbDist X R)) (u : Fin n → R) (p : ProbDist X R)
    (c b : ∀ i : Fin n, ι i → R) (hc : ∀ i k, 0 < c i k) :
    IsNConeROSE (fun i k x => c i k * U i k x + b i k) F u p ↔ IsNConeROSE U F u p := by
  have heq : ∀ (i : Fin n) (q : ProbDist X R),
      coneMinRangeAttain (fun k x => c i k * U i k x + b i k) q = coneMinRangeAttain (U i) q :=
    fun i q => coneMinRangeAttain_affine_inv (U i) q (c i) (b i) (hc i)
  simp only [IsNConeROSE, heq]

omit [IsStrictOrderedRing R] in
/-- **Completion-Cloning Invariance of `IsNConeROSE`:**
duplicating completions inside any player's cone via surjections `f i : ι' i → ι i` leaves
`IsNConeROSE` identically invariant. -/
theorem nConeROSE_completion_clone_inv {ι ι' : Fin n → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Nonempty (ι' i)]
    (U : ∀ i : Fin n, ι i → X → R) (f : ∀ i : Fin n, ι' i → ι i)
    (hf : ∀ i, Function.Surjective (f i))
    (F : Set (ProbDist X R)) (u : Fin n → R) (p : ProbDist X R) :
    IsNConeROSE (fun i => U i ∘ f i) F u p ↔ IsNConeROSE U F u p := by
  have heq : ∀ (i : Fin n) (q : ProbDist X R),
      coneMinRangeAttain (U i ∘ f i) q = coneMinRangeAttain (U i) q :=
    fun i q => coneMinRangeAttain_reindex_surj (U i) (f i) (hf i) q
  simp only [IsNConeROSE, heq]

omit [IsStrictOrderedRing R] in
/-- **Arbitrary Player-Permutation Symmetry (Anonymity) of `IsNConeROSE`:** -/
theorem nConeROSE_perm_symm {ι : Fin n → Type*} [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (U : ∀ i : Fin n, ι i → X → R) (σ : Equiv.Perm (Fin n))
    (F : Set (ProbDist X R)) (u : Fin n → R) (p : ProbDist X R) :
    IsNConeROSE (fun i => U (σ i)) F (u ∘ σ) p ↔ IsNConeROSE U F u p := by
  constructor
  · rintro ⟨hpF, a, δ, ha, hsup, hdist⟩
    refine ⟨hpF, fun i => a (σ.symm i), δ, fun i => ha (σ.symm i), fun q hqF => ?_, fun i => ?_⟩
    · have h := hsup q hqF
      rw [← Equiv.sum_comp σ (fun i => a (σ.symm i) * coneMinRangeAttain (U i) q),
          ← Equiv.sum_comp σ (fun i => a (σ.symm i) * coneMinRangeAttain (U i) p)]
      simpa using h
    · obtain ⟨j, rfl⟩ := σ.surjective i
      simpa using hdist j
  · rintro ⟨hpF, a, δ, ha, hsup, hdist⟩
    refine ⟨hpF, fun i => a (σ i), δ, fun i => ha (σ i), fun q hqF => ?_, fun i => hdist (σ i)⟩
    have h := hsup q hqF
    rw [Equiv.sum_comp σ (fun i => a i * coneMinRangeAttain (U i) q),
        Equiv.sum_comp σ (fun i => a i * coneMinRangeAttain (U i) p)]
    exact h

/-- **Weak `N`-Player Cone-Pareto Optimality of `IsNConeROSE`:**
whenever `n > 0` and every completion of every player is nonconstant (`finMin < finMax`), no
feasible lottery `q ∈ F` can uniformly strictly dominate an `IsNConeROSE` lottery `p` across
all completions of all `n` players. -/
theorem nConeROSE_weak_pareto {ι : Fin n → Type*} [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (hn : 0 < n) {U : ∀ i : Fin n, ι i → X → R} {F : Set (ProbDist X R)}
    {u : Fin n → R} {p : ProbDist X R}
    (hnc : ∀ i k, finMin (U i k) < finMax (U i k))
    (hR : IsNConeROSE U F u p) :
    ∀ q ∈ F, ¬ (∀ i : Fin n, coneUniformStrict (Set.range (U i)) p q) := by
  intro q hqF hdom
  rcases hR with ⟨_, a, _, ha, hsup, _⟩
  have hlt : ∀ i : Fin n, a i * coneMinRangeAttain (U i) p < a i * coneMinRangeAttain (U i) q := by
    intro i
    refine mul_lt_mul_of_pos_left ?_ (ha i)
    unfold coneMinRangeAttain
    obtain ⟨k, hk⟩ := finMin_exists (fun j => rangeAttain (U i j) q)
    rw [hk]
    refine lt_of_le_of_lt (finMin_le (fun j => rangeAttain (U i j) p) k) ?_
    exact div_lt_div_of_pos_right (sub_lt_sub_right (hdom i (U i k) ⟨k, rfl⟩) _)
      (sub_pos.mpr (hnc i k))
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ i : Fin n, a i * coneMinRangeAttain (U i) p <
      ∑ i : Fin n, a i * coneMinRangeAttain (U i) q :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ => hlt i
  exact hsum_lt.not_ge (hsup q hqF)

omit [IsStrictOrderedRing R] in
/-- **`N`-Player Disagreement-Point Invariance ("`N`-Player Oh No Sharks"):**
Whenever shifting disagreement filters `F₁, F₂ ⊆ F` preserves every player's cautious dictator
lottery, cautious utopias stay identical and any `IsNConeROSE` lottery in `F₁ ∩ F₂` is
invariant to the disagreement shift. -/
theorem nConeROSE_disagreement_invariant {ι : Fin n → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    {U : ∀ i : Fin n, ι i → X → R} {F F₁ F₂ : Set (ProbDist X R)}
    {u u' : Fin n → R} {p : ProbDist X R}
    (hsub1 : F₁ ⊆ F) (hsub2 : F₂ ⊆ F)
    (hu : ∀ i, IsConeUtopia (U i) F (u i))
    (hu' : ∀ i, IsConeUtopia (U i) F₁ (u' i))
    (hd_in : ∀ i, ∃ p_i ∈ F₁, coneMinRangeAttain (U i) p_i = u i)
    (hpF1 : p ∈ F₁) (hpF2 : p ∈ F₂)
    (hR : IsNConeROSE U F u p) :
    u' = u ∧ IsNConeROSE U F₁ u' p ∧ IsNConeROSE U F₂ u p := by
  have heq : u' = u := funext fun i =>
    isConeUtopia_unique (hu' i) ⟨fun q hq => (hu i).1 q (hsub1 hq), hd_in i⟩
  rcases hR with ⟨_, a, δ, ha, hsup, hdist⟩
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact ⟨hpF1, a, δ, ha, fun q hq => hsup q (hsub1 hq), hdist⟩
  · exact ⟨hpF2, a, δ, ha, fun q hq => hsup q (hsub2 hq), hdist⟩

end NConeROSECore

/-! ### §2. `N`-Player Multi-Shark & Proliferation Immunity + Sharp `n ≥ 3` Boundaries -/

section NPlayerSharksAndCloning

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Outcome space for the `n`-player shark-threatened cone-proliferation cake game:
`none` = disagreement, `some ⟨i, r⟩` = player `i`'s `r`-th completion prize. -/
abbrev NProlifOutcome {n : ℕ} (k : Fin n → ℕ) := Option (Σ i : Fin n, Fin (k i))

/-- Player `i`'s `r`-th completion utility on `NProlifOutcome k` under personal shark penalty
`S i ≥ 0` on disagreement `none`. -/
def nSharkU {n : ℕ} (k : Fin n → ℕ) (S : Fin n → R) (i : Fin n) (r : Fin (k i)) :
    NProlifOutcome k → R
  | none => -S i
  | some ⟨j, s⟩ => if h : j = i then (if h ▸ s = r then 1 else 0) else 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma nSharkU_self {n : ℕ} (k : Fin n → ℕ) (S : Fin n → R) (i : Fin n) (r : Fin (k i)) :
    nSharkU k S i r (some ⟨i, r⟩) = 1 := by
  simp [nSharkU]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma nSharkU_ne {n : ℕ} (k : Fin n → ℕ) (S : Fin n → R) (i : Fin n) (r : Fin (k i))
    {x : Σ j : Fin n, Fin (k j)} (hne : x ≠ ⟨i, r⟩) :
    nSharkU k S i r (some x) = 0 := by
  rcases x with ⟨j, s⟩
  dsimp only [nSharkU]
  split_ifs with h1 h2
  · subst h1; subst h2; exact (hne rfl).elim
  · rfl
  · rfl

private lemma nSharkU_finMax {n : ℕ} (k : Fin n → ℕ) (S : Fin n → R) (hS : ∀ i, 0 ≤ S i)
    (i : Fin n) (r : Fin (k i)) :
    finMax (nSharkU k S i r) = 1 := by
  apply le_antisymm
  · rw [finMax_le_iff]
    intro x
    rcases x with _ | ⟨j, s⟩
    · simp only [nSharkU]; linarith [hS i]
    · by_cases hx : (⟨j, s⟩ : Σ l, Fin (k l)) = ⟨i, r⟩
      · rw [hx, nSharkU_self]
      · rw [nSharkU_ne k S i r hx]; norm_num
  · rw [← nSharkU_self k S i r]
    exact le_finMax (nSharkU k S i r) (some ⟨i, r⟩)

private lemma nSharkU_finMin {n : ℕ} (k : Fin n → ℕ) (S : Fin n → R) (hS : ∀ i, 0 ≤ S i)
    (i : Fin n) (r : Fin (k i)) :
    finMin (nSharkU k S i r) = -S i := by
  apply le_antisymm
  · simpa [nSharkU] using finMin_le (nSharkU k S i r) none
  · rw [le_finMin_iff]
    intro x
    rcases x with _ | ⟨j, s⟩
    · simp only [nSharkU, le_refl]
    · by_cases hx : (⟨j, s⟩ : Σ l, Fin (k l)) = ⟨i, r⟩
      · rw [hx, nSharkU_self]; linarith [hS i]
      · rw [nSharkU_ne k S i r hx]; linarith [hS i]

omit [IsStrictOrderedRing R] in
private lemma nSharkU_expect {n : ℕ} (k : Fin n → ℕ) (S : Fin n → R)
    (i : Fin n) (r : Fin (k i)) (p : ProbDist (NProlifOutcome k) R) :
    p.expect (nSharkU k S i r) = p (some ⟨i, r⟩) - S i * p none := by
  unfold ProbDist.expect
  rw [Fintype.sum_option]
  have hsum : ∑ x : Σ j : Fin n, Fin (k j), p (some x) * nSharkU k S i r (some x) =
      p (some ⟨i, r⟩) := by
    rw [Finset.sum_eq_single ⟨i, r⟩]
    · rw [nSharkU_self, mul_one]
    · intro x _ hne; rw [nSharkU_ne k S i r hne, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  simp only [nSharkU]
  ring

private lemma nSharkU_coneMinRangeAttain {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (S : Fin n → R) (hS : ∀ i, 0 ≤ S i) (i : Fin n) (p : ProbDist (NProlifOutcome k) R) :
    haveI : Nonempty (Fin (k i)) := ⟨⟨0, hk i⟩⟩
    coneMinRangeAttain (nSharkU k S i) p =
      (finMin (fun r : Fin (k i) => p (some ⟨i, r⟩)) + S i * (1 - p none)) / (1 + S i) := by
  have : Nonempty (Fin (k i)) := ⟨⟨0, hk i⟩⟩
  have hS1 : (0 : R) < 1 + S i := by linarith [hS i]
  have hrange : ∀ r : Fin (k i),
      rangeAttain (nSharkU k S i r) p = (p (some ⟨i, r⟩) + S i * (1 - p none)) / (1 + S i) := by
    intro r
    unfold rangeAttain
    rw [nSharkU_finMax k S hS i r, nSharkU_finMin k S hS i r, nSharkU_expect]
    have h1 : p (some ⟨i, r⟩) - S i * p none - -S i = p (some ⟨i, r⟩) + S i * (1 - p none) := by
      ring
    have h2 : (1 : R) - -S i = 1 + S i := by ring
    rw [h1, h2]
  unfold coneMinRangeAttain
  simp_rw [hrange]
  apply le_antisymm
  · obtain ⟨r₀, hr₀⟩ := finMin_exists (fun r : Fin (k i) => p (some ⟨i, r⟩))
    rw [hr₀]
    exact finMin_le (fun r : Fin (k i) => (p (some ⟨i, r⟩) + S i * (1 - p none)) / (1 + S i)) r₀
  · rw [le_finMin_iff]
    intro r
    exact div_le_div_of_nonneg_right
      (add_le_add_left (finMin_le (fun s : Fin (k i) => p (some ⟨i, s⟩)) r) _) hS1.le

omit [IsStrictOrderedRing R] in
private lemma nProlif_prob_total {n : ℕ} (k : Fin n → ℕ) (p : ProbDist (NProlifOutcome k) R) :
    p none + ∑ i : Fin n, ∑ r : Fin (k i), p (some ⟨i, r⟩) = 1 := by
  have h := p.sum_eq_one
  rw [Fintype.sum_option, Fintype.sum_sigma] at h
  exact h

/-- **`N`-Player Cone-ROSE Is Simultaneously Immune to Multi-Player Cone Proliferation AND
Arbitrarily Large Personal Sharks (Unique Interior Solution):**
For **every `n ≥ 1`**, arbitrary cone sizes `k : Fin n → ℕ` (`∀ i, 0 < k i`), and arbitrary
personal shark penalties `S : Fin n → R` (`∀ i, 0 ≤ S i`):
1. Each player `i`'s cautious utopia is `u_star i = (1 / k i + S i) / (1 + S i)`.
2. The uniform-per-player lottery `p_rose(some ⟨i, r⟩) = 1 / (n * k i)` (`p_rose none = 0`)
   is an `IsNConeROSE` solution — giving every player total cake `1 / n` regardless of all
   rival cone sizes `k j` and all shark penalties `S j`!
3. Among all interior lotteries (`∀ i, 0 < finMin_r p(some ⟨i, r⟩)`), `p_rose` is the
   **UNIQUE** `IsNConeROSE` solution! -/
theorem nConeROSE_immune_to_sharks_and_proliferation {n : ℕ} (hn : 0 < n)
    (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) (S : Fin n → R) (hS : ∀ i, 0 ≤ S i) :
    haveI : ∀ i : Fin n, Nonempty (Fin (k i)) := fun i => ⟨⟨0, hk i⟩⟩
    let u_star : Fin n → R := fun i => (1 / (k i : R) + S i) / (1 + S i)
    let p_rose : ProbDist (NProlifOutcome k) R :=
      ⟨fun x => match x with
        | none => 0
        | some ⟨i, _⟩ => 1 / ((n : R) * (k i : R)),
        fun x => by rcases x with _ | ⟨i, _⟩ <;> positivity,
        by
          have hnpos : (0 : R) < (n : R) := Nat.cast_pos.mpr hn
          rw [Fintype.sum_option, Fintype.sum_sigma]
          have hinner : ∀ i : Fin n, ∑ _r : Fin (k i), (1 : R) / ((n : R) * (k i : R)) =
              1 / (n : R) := fun i => by
            have hki : (0 : R) < (k i : R) := Nat.cast_pos.mpr (hk i)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hnpos.ne', hki.ne']
          simp_rw [hinner]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnpos.ne']; ring⟩
    (∀ i, IsConeUtopia (nSharkU k S i) Set.univ (u_star i)) ∧
    IsNConeROSE (nSharkU k S) Set.univ u_star p_rose ∧
    (∀ p : ProbDist (NProlifOutcome k) R,
      IsNConeROSE (nSharkU k S) Set.univ u_star p →
      (∀ i, 0 < finMin (fun r : Fin (k i) => p (some ⟨i, r⟩))) →
      p = p_rose) := by
  have : ∀ i : Fin n, Nonempty (Fin (k i)) := fun i => ⟨⟨0, hk i⟩⟩
  have hnpos : (0 : R) < (n : R) := Nat.cast_pos.mpr hn
  have hkipos : ∀ i : Fin n, (0 : R) < (k i : R) := fun i => Nat.cast_pos.mpr (hk i)
  have hS1 : ∀ i : Fin n, (0 : R) < 1 + S i := fun i => by linarith [hS i]
  let u_star : Fin n → R := fun i => (1 / (k i : R) + S i) / (1 + S i)
  let p_rose : ProbDist (NProlifOutcome k) R :=
    ⟨fun x => match x with
      | none => 0
      | some ⟨i, _⟩ => 1 / ((n : R) * (k i : R)),
      fun x => by rcases x with _ | ⟨i, _⟩ <;> positivity,
      by
        rw [Fintype.sum_option, Fintype.sum_sigma]
        have hinner : ∀ i : Fin n, ∑ _r : Fin (k i), (1 : R) / ((n : R) * (k i : R)) =
            1 / (n : R) := fun i => by
          have hki := hkipos i
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnpos.ne', hki.ne']
        simp_rw [hinner]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hnpos.ne']; ring⟩
  let p_dict : Fin n → ProbDist (NProlifOutcome k) R := fun j =>
    ⟨fun x => match x with
      | none => 0
      | some ⟨i, _⟩ => if i = j then 1 / (k j : R) else 0,
      fun x => by
        rcases x with _ | ⟨i, _⟩
        · exact le_rfl
        · dsimp only; split_ifs <;> positivity,
      by
        rw [Fintype.sum_option, Fintype.sum_sigma]
        have hinner : ∀ i : Fin n,
            ∑ _r : Fin (k i), (if i = j then (1 : R) / (k j : R) else 0) =
              if i = j then 1 else 0 := fun i => by
          by_cases hij : i = j
          · subst hij
            have hkj := hkipos i
            simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            field_simp [hkj.ne']
          · simp [hij]
        simp_rw [hinner]
        simp⟩
  have hAtt : ∀ (i : Fin n) (q : ProbDist (NProlifOutcome k) R),
      coneMinRangeAttain (nSharkU k S i) q =
        (finMin (fun r : Fin (k i) => q (some ⟨i, r⟩)) + S i * (1 - q none)) / (1 + S i) :=
    fun i q => nSharkU_coneMinRangeAttain k hk S hS i q
  have hUtopia : ∀ i : Fin n, IsConeUtopia (nSharkU k S i) Set.univ (u_star i) := by
    intro i
    refine ⟨fun q _ => ?_, p_dict i, Set.mem_univ _, ?_⟩
    · rw [hAtt]
      apply div_le_div_of_nonneg_right _ (hS1 i).le
      have htot := nProlif_prob_total k q
      have hsum_i : ∑ r : Fin (k i), q (some ⟨i, r⟩) ≤ 1 - q none := by
        have hsingle : ∑ r : Fin (k i), q (some ⟨i, r⟩) ≤
            ∑ j : Fin n, ∑ r : Fin (k j), q (some ⟨j, r⟩) :=
          Finset.single_le_sum (f := fun j : Fin n => ∑ r : Fin (k j), q (some ⟨j, r⟩))
            (fun j _ => Finset.sum_nonneg fun r _ => q.nonneg _) (Finset.mem_univ i)
        linarith
      have hm_le : (k i : R) * finMin (fun r : Fin (k i) => q (some ⟨i, r⟩)) ≤ 1 - q none := by
        have h1 : (k i : R) * finMin (fun r : Fin (k i) => q (some ⟨i, r⟩)) ≤
            ∑ r : Fin (k i), q (some ⟨i, r⟩) := by
          calc (k i : R) * finMin (fun r : Fin (k i) => q (some ⟨i, r⟩)) =
                ∑ _r : Fin (k i), finMin (fun r : Fin (k i) => q (some ⟨i, r⟩)) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ r : Fin (k i), q (some ⟨i, r⟩) := Finset.sum_le_sum fun r _ => finMin_le _ r
        linarith
      have hm_div : finMin (fun r : Fin (k i) => q (some ⟨i, r⟩)) ≤ 1 / (k i : R) := by
        rw [le_div_iff₀ (hkipos i)]; linarith [q.nonneg none]
      have hS_le : S i * (1 - q none) ≤ S i := by nlinarith [hS i, q.nonneg none]
      linarith
    · rw [hAtt]
      have hmin : finMin (fun r : Fin (k i) => p_dict i (some ⟨i, r⟩)) = 1 / (k i : R) := by
        have hf : (fun r : Fin (k i) => p_dict i (some ⟨i, r⟩)) = fun _ => 1 / (k i : R) := by
          funext r; simp [p_dict]
        rw [hf]; exact finMin_const _
      have h0 : p_dict i none = 0 := rfl
      rw [hmin, h0]; simp [u_star]
  have hAtt_rose : ∀ i : Fin n,
      coneMinRangeAttain (nSharkU k S i) p_rose =
        (1 / ((n : R) * (k i : R)) + S i) / (1 + S i) := fun i => by
    rw [hAtt]
    have hmin : finMin (fun r : Fin (k i) => p_rose (some ⟨i, r⟩)) =
        1 / ((n : R) * (k i : R)) := finMin_const _
    have h0 : p_rose none = 0 := rfl
    rw [hmin, h0]; simp
  have hROSE : IsNConeROSE (nSharkU k S) Set.univ u_star p_rose := by
    refine ⟨Set.mem_univ _, fun i => (k i : R) * (1 + S i), ((n : R) - 1) / (n : R),
      fun i => mul_pos (hkipos i) (hS1 i), fun q _ => ?_, fun i => ?_⟩
    · have hL : ∑ i : Fin n, ((k i : R) * (1 + S i)) * coneMinRangeAttain (nSharkU k S i) q =
          (∑ i : Fin n, (k i : R) * finMin (fun r : Fin (k i) => q (some ⟨i, r⟩))) +
          (1 - q none) * ∑ i : Fin n, (k i : R) * S i := by
        have hterm : ∀ i : Fin n,
            ((k i : R) * (1 + S i)) * coneMinRangeAttain (nSharkU k S i) q =
            (k i : R) * finMin (fun r : Fin (k i) => q (some ⟨i, r⟩)) +
              (1 - q none) * ((k i : R) * S i) := fun i => by
          rw [hAtt]
          have hSi := hS1 i
          field_simp [hSi.ne']
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hR : ∑ i : Fin n, ((k i : R) * (1 + S i)) * coneMinRangeAttain (nSharkU k S i) p_rose =
          1 + ∑ i : Fin n, (k i : R) * S i := by
        have hterm : ∀ i : Fin n,
            ((k i : R) * (1 + S i)) * coneMinRangeAttain (nSharkU k S i) p_rose =
            1 / (n : R) + (k i : R) * S i := fun i => by
          rw [hAtt_rose]
          have hki := hkipos i; have hSi := hS1 i
          field_simp [hnpos.ne', hki.ne', hSi.ne']
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have h1 : (n : R) * (1 / (n : R)) = 1 := by field_simp [hnpos.ne']
        rw [h1]
      rw [hL, hR]
      have htot := nProlif_prob_total k q
      have hsum_km : ∑ i : Fin n, (k i : R) * finMin (fun r : Fin (k i) => q (some ⟨i, r⟩)) ≤
          1 - q none := by
        have h1 : ∑ i : Fin n, (k i : R) * finMin (fun r : Fin (k i) => q (some ⟨i, r⟩)) ≤
            ∑ i : Fin n, ∑ r : Fin (k i), q (some ⟨i, r⟩) :=
          Finset.sum_le_sum fun i _ => by
            calc (k i : R) * finMin (fun r : Fin (k i) => q (some ⟨i, r⟩)) =
                  ∑ _r : Fin (k i), finMin (fun r : Fin (k i) => q (some ⟨i, r⟩)) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ r : Fin (k i), q (some ⟨i, r⟩) := Finset.sum_le_sum fun r _ => finMin_le _ r
        linarith
      have hSsum_nn : 0 ≤ ∑ i : Fin n, (k i : R) * S i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hkipos i).le (hS i)
      have hq0 : 0 ≤ q none := q.nonneg none
      nlinarith
    · rw [hAtt_rose]
      dsimp only [u_star]
      have hki := hkipos i; have hSi := hS1 i
      field_simp [hnpos.ne', hki.ne', hSi.ne']; ring
  refine ⟨hUtopia, hROSE, fun p hp hint => ?_⟩
  rcases hp with ⟨_, a, δ, ha, hsup, hdist⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let b : Fin n → R := fun i => a i / ((k i : R) * (1 + S i))
  have hb_pos : ∀ i : Fin n, 0 < b i := fun i =>
    div_pos (ha i) (mul_pos (hkipos i) (hS1 i))
  let m : Fin n → R := fun i => finMin (fun r : Fin (k i) => p (some ⟨i, r⟩))
  -- For each `j`, applying `hsup` to `p_dict j` and subtracting `∑ a_i S_i / (1 + S_i)` gives:
  -- `b j ≤ ∑ i, b i * (k i * m i - k i * S i * p none)`.
  have hdict_bound : ∀ j : Fin n,
      b j ≤ ∑ i : Fin n, b i * ((k i : R) * m i - (k i : R) * S i * p none) := by
    intro j
    have h := hsup (p_dict j) (Set.mem_univ _)
    have hL : ∑ i : Fin n, a i * coneMinRangeAttain (nSharkU k S i) (p_dict j) =
        b j + ∑ i : Fin n, a i * (S i / (1 + S i)) := by
      have hterm : ∀ i : Fin n,
          a i * coneMinRangeAttain (nSharkU k S i) (p_dict j) =
          (if i = j then b j else 0) + a i * (S i / (1 + S i)) := fun i => by
        rw [hAtt]
        have h0 : p_dict j none = 0 := rfl
        rw [h0]
        by_cases hij : i = j
        · subst hij
          have hmin : finMin (fun r : Fin (k i) => p_dict i (some ⟨i, r⟩)) = 1 / (k i : R) := by
            have hf : (fun r : Fin (k i) => p_dict i (some ⟨i, r⟩)) = fun _ => 1 / (k i : R) := by
              funext r; simp [p_dict]
            rw [hf]; exact finMin_const _
          rw [hmin]
          dsimp only [b]
          have hki := hkipos i; have hSi := hS1 i
          simp only [↓reduceIte, sub_zero, mul_one]
          field_simp [hki.ne', hSi.ne']
        · have hmin : finMin (fun r : Fin (k i) => p_dict j (some ⟨i, r⟩)) = 0 := by
            have hf : (fun r : Fin (k i) => p_dict j (some ⟨i, r⟩)) = fun _ => (0 : R) := by
              funext r; simp [p_dict, hij]
            rw [hf]; exact finMin_const 0
          rw [hmin]; simp [hij]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    have hR : ∑ i : Fin n, a i * coneMinRangeAttain (nSharkU k S i) p =
        (∑ i : Fin n, b i * ((k i : R) * m i - (k i : R) * S i * p none)) +
          ∑ i : Fin n, a i * (S i / (1 + S i)) := by
      have hterm : ∀ i : Fin n,
          a i * coneMinRangeAttain (nSharkU k S i) p =
          b i * ((k i : R) * m i - (k i : R) * S i * p none) + a i * (S i / (1 + S i)) := by
        intro i
        rw [hAtt]
        dsimp only [b, m]
        have hki := hkipos i; have hSi := hS1 i
        field_simp [hki.ne', hSi.ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [hL, hR] at h
    linarith
  set M := finMax b
  have hM_pos : 0 < M := lt_of_lt_of_le (hb_pos ⟨0, hn⟩) (le_finMax b ⟨0, hn⟩)
  have hM_le : M ≤ ∑ i : Fin n, b i * ((k i : R) * m i - (k i : R) * S i * p none) := by
    obtain ⟨j₀, hj₀⟩ := finMax_exists b
    dsimp only [M]; rw [hj₀]
    exact hdict_bound j₀
  have htot := nProlif_prob_total k p
  have hkm_sum : ∑ i : Fin n, (k i : R) * m i ≤ 1 - p none := by
    have h1 : ∑ i : Fin n, (k i : R) * m i ≤ ∑ i : Fin n, ∑ r : Fin (k i), p (some ⟨i, r⟩) :=
      Finset.sum_le_sum fun i _ => by
        calc (k i : R) * m i = ∑ _r : Fin (k i), m i := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r : Fin (k i), p (some ⟨i, r⟩) := Finset.sum_le_sum fun r _ => finMin_le _ r
    linarith
  have hchain1 : ∑ i : Fin n, b i * ((k i : R) * m i - (k i : R) * S i * p none) ≤
      ∑ i : Fin n, b i * ((k i : R) * m i) :=
    Finset.sum_le_sum fun i _ => by
      have hsub : (k i : R) * m i - (k i : R) * S i * p none ≤ (k i : R) * m i := by
        have hnn : 0 ≤ (k i : R) * S i * p none :=
          mul_nonneg (mul_nonneg (hkipos i).le (hS i)) (p.nonneg none)
        linarith
      exact mul_le_mul_of_nonneg_left hsub (hb_pos i).le
  have hchain2 : ∑ i : Fin n, b i * ((k i : R) * m i) ≤ ∑ i : Fin n, M * ((k i : R) * m i) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (le_finMax b i) (mul_nonneg (hkipos i).le (hint i).le)
  have hchain3 : ∑ i : Fin n, M * ((k i : R) * m i) ≤ M * (1 - p none) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hkm_sum hM_pos.le
  have hp0_nn : 0 ≤ p none := p.nonneg none
  have hp0 : p none = 0 := by nlinarith
  have hsum_km_eq : ∑ i : Fin n, (k i : R) * m i = 1 := by
    have hM_mul : M * (1 : R) ≤ M * ∑ i : Fin n, (k i : R) * m i := by
      have hpull : ∑ i : Fin n, M * ((k i : R) * m i) = M * ∑ i : Fin n, (k i : R) * m i := by
        rw [← Finset.mul_sum]
      linarith
    exact le_antisymm (by linarith) (le_of_mul_le_mul_left hM_mul hM_pos)
  -- From `∑ i, (M - b i) * (k i * m i) = 0` and `0 < k i * m i`, every `b i = M`!
  have hb_eq_M : ∀ i : Fin n, b i = M := by
    have hdiff_sum : ∑ i : Fin n, (M - b i) * ((k i : R) * m i) = 0 := by
      have h1 : ∑ i : Fin n, (M - b i) * ((k i : R) * m i) =
          ∑ i : Fin n, M * ((k i : R) * m i) - ∑ i : Fin n, b i * ((k i : R) * m i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hM_eq : ∑ i : Fin n, M * ((k i : R) * m i) = M := by
        rw [← Finset.mul_sum, hsum_km_eq, mul_one]
      rw [h1, hM_eq]; linarith
    intro i
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (sub_nonneg.mpr (le_finMax b j)) (mul_nonneg (hkipos j).le (hint j).le))).mp
        hdiff_sum i (Finset.mem_univ i)
    have hpos_km : 0 < (k i : R) * m i := mul_pos (hkipos i) (hint i)
    have hsub0 : M - b i = 0 := (mul_eq_zero.mp hzero).resolve_right hpos_km.ne'
    linarith
  -- Now `hdist` gives `M * (1 - k i * m i) = δ` for every `i`, so `k i * m i = 1 / n`!
  have hkm_const : ∀ i : Fin n, M * (1 - (k i : R) * m i) = δ := by
    intro i
    have hi := hdist i
    rw [hAtt, hp0] at hi
    have hbi := hb_eq_M i
    have ha_eq : a i = M * ((k i : R) * (1 + S i)) := by
      rw [← hbi]; dsimp only [b]
      have hki := hkipos i; have hSi := hS1 i
      field_simp [hki.ne', hSi.ne']
    rw [ha_eq] at hi
    dsimp only [u_star, m] at hi ⊢
    have hki := hkipos i; have hSi := hS1 i
    have hsimp : M * ((k i : R) * (1 + S i)) *
        ((1 / (k i : R) + S i) / (1 + S i) -
          (finMin (fun r : Fin (k i) => p (some ⟨i, r⟩)) + S i * (1 - 0)) / (1 + S i)) =
        M * (1 - (k i : R) * finMin (fun r : Fin (k i) => p (some ⟨i, r⟩))) := by
      field_simp [hki.ne', hSi.ne']; ring
    rw [hsimp] at hi
    exact hi
  have hδ : δ = M * (((n : R) - 1) / (n : R)) := by
    have hsum_d : ∑ i : Fin n, M * (1 - (k i : R) * m i) = (n : R) * δ := by
      simp_rw [hkm_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_l : ∑ i : Fin n, M * (1 - (k i : R) * m i) = M * ((n : R) - 1) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_km_eq]
    rw [hsum_l] at hsum_d
    field_simp [hnpos.ne']; linarith
  have hm_eq : ∀ i : Fin n, m i = 1 / ((n : R) * (k i : R)) := by
    intro i
    have h1 := hkm_const i
    rw [hδ] at h1
    have h2 : 1 - (k i : R) * m i = ((n : R) - 1) / (n : R) := mul_left_cancel₀ hM_pos.ne' h1
    have hki := hkipos i
    have h3 : (k i : R) * m i = 1 / (n : R) := by
      have : ((n : R) - 1) / (n : R) = 1 - 1 / (n : R) := by field_simp [hnpos.ne']
      linarith
    have h4 : (n : R) * ((k i : R) * m i) = 1 := by
      rw [h3]; field_simp [hnpos.ne']
    rw [eq_div_iff (mul_ne_zero hnpos.ne' hki.ne')]
    linarith
  -- Finally, `∑_i ∑_r (p(i, r) - m i) = 0` forces every `p(some ⟨i, r⟩) = m i = 1/(n * k i)`!
  have hp_all : ∀ (i : Fin n) (r : Fin (k i)), p (some ⟨i, r⟩) = 1 / ((n : R) * (k i : R)) := by
    have hdiff_sum : ∑ i : Fin n, ∑ r : Fin (k i), (p (some ⟨i, r⟩) - m i) = 0 := by
      have h1 : ∀ i : Fin n, ∑ r : Fin (k i), (p (some ⟨i, r⟩) - m i) =
          (∑ r : Fin (k i), p (some ⟨i, r⟩)) - (k i : R) * m i := fun i => by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      simp_rw [h1, Finset.sum_sub_distrib]
      linarith
    intro i r
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg fun s _ =>
        sub_nonneg.mpr (finMin_le (fun t : Fin (k j) => p (some ⟨j, t⟩)) s))).mp
        hdiff_sum i (Finset.mem_univ i)
    have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ =>
      sub_nonneg.mpr (finMin_le (fun t : Fin (k i) => p (some ⟨i, t⟩)) s))).mp
        hi0 r (Finset.mem_univ r)
    linarith [hm_eq i]
  ext x
  rcases x with _ | ⟨i, r⟩
  · exact hp0
  · exact hp_all i r

/-- **Sharp `n = 3` Boundary Degeneracy Caveat for Virtual-Price `IsNConeROSE`:**
On the 3-player cake simplex (`Fin 3`, player `i` values outcome `i` at `1` and others at `0`),
unlike `n = 2` (where Random-Dictator Dominance rules out boundary points), the degenerate
exclusion lottery `p_excl = (1/2, 1/2, 0)` (giving player `2` ZERO!) satisfies `IsNConeROSE`
with virtual prices `![1, 1, 1/2]` and shortfall `1/2`! -/
theorem nConeROSE_three_player_boundary_degeneracy :
    let U : Fin 3 → Fin 1 → Fin 3 → R := fun i _ x => if x = i then 1 else 0
    let p_excl : ProbDist (Fin 3) R :=
      ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num) (ProbDist.dirac 0) (ProbDist.dirac 1)
    IsNConeROSE U Set.univ ![1, 1, 1] p_excl ∧
    coneMinRangeAttain (U 2) p_excl = 0 := by
  intro U p_excl
  have hAtt : ∀ (i : Fin 3) (q : ProbDist (Fin 3) R), coneMinRangeAttain (U i) q = q i := by
    intro i q
    have hmax : finMax (U i 0) = 1 := by
      apply le_antisymm
      · rw [finMax_le_iff]; intro x; by_cases h : x = i <;> simp [U, h]
      · simpa [U] using le_finMax (U i 0) i
    have hmin : finMin (U i 0) = 0 := by
      apply le_antisymm
      · have hne : ∃ j : Fin 3, j ≠ i := by fin_cases i <;> [exact ⟨1, by decide⟩;
          exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
        obtain ⟨j, hj⟩ := hne
        simpa [U, hj] using finMin_le (U i 0) j
      · rw [le_finMin_iff]; intro x; by_cases h : x = i <;> simp [U, h]
    have hexp : q.expect (U i 0) = q i := by
      unfold ProbDist.expect
      rw [Finset.sum_eq_single i]
      · simp [U]
      · intro b _ hb; simp [U, hb]
      · intro h; exact (h (Finset.mem_univ i)).elim
    unfold coneMinRangeAttain
    have hfun : (fun k : Fin 1 => rangeAttain (U i k) q) = fun _ => q i := funext fun k => by
      rw [Fin.eq_zero k]; unfold rangeAttain; simp [hmax, hmin, hexp]
    rw [hfun, finMin_const]
  have hp0 : p_excl 0 = 1 / 2 := by
    simp [p_excl, ProbDist.mix, ProbDist.dirac_apply]; norm_num
  have hp1 : p_excl 1 = 1 / 2 := by
    simp [p_excl, ProbDist.mix, ProbDist.dirac_apply]
  have hp2 : p_excl 2 = 0 := by
    simp [p_excl, ProbDist.mix, ProbDist.dirac_apply]
  refine ⟨⟨Set.mem_univ _, ![1, 1, 1 / 2], 1 / 2, fun i => by fin_cases i <;> norm_num,
    fun q _ => ?_, fun i => ?_⟩, by rw [hAtt, hp2]⟩
  · simp_rw [hAtt]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hsum : q 0 + q 1 + q 2 = 1 := by have h := q.sum_eq_one; rwa [Fin.sum_univ_three] at h
    have hq2 := q.nonneg 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hp0, hp1, hp2]
    linarith
  · rw [hAtt]
    fin_cases i
    · simp [hp0]; norm_num
    · simp [hp1]; norm_num
    · simp [hp2]

/-- Purely algebraic ordered-field Bernoulli/AM–GM lemma (`ℝ`-free, zero calculus):
for all `m : ℕ` and `x ≥ -1`, `(1 - m * x) * (1 + x) ^ m ≤ 1`, with equality for `m ≥ 1` and
`1 + x > 0` forcing `x = 0`. -/
private lemma one_sub_mul_pow_le_one :
    ∀ (m : ℕ) {x : R}, -1 ≤ x → (1 - (m : R) * x) * (1 + x) ^ m ≤ 1
  | 0, _, _ => by simp
  | m + 1, x, hx => by
    have h1x : 0 ≤ 1 + x := by linarith
    have ih := one_sub_mul_pow_le_one m hx
    have hstep : (1 - ((m + 1 : ℕ) : R) * x) * (1 + x) ^ (m + 1) =
        (1 - (m : R) * x) * (1 + x) ^ m - ((m + 1 : ℕ) : R) * x ^ 2 * (1 + x) ^ m := by
      push_cast; rw [pow_succ]; ring
    have hnn : 0 ≤ ((m + 1 : ℕ) : R) * x ^ 2 * (1 + x) ^ m := by positivity
    linarith

private lemma one_sub_mul_pow_eq_one_imp_zero {m : ℕ} (hm : 1 ≤ m) {x : R}
    (hx : 0 < 1 + x) (heq : (1 - (m : R) * x) * (1 + x) ^ m = 1) : x = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_eq_add_one] at heq
  have ih := one_sub_mul_pow_le_one (R := R) m' (by linarith : -1 ≤ x)
  have hstep : (1 - ((m' + 1 : ℕ) : R) * x) * (1 + x) ^ (m' + 1) =
      (1 - (m' : R) * x) * (1 + x) ^ m' - ((m' + 1 : ℕ) : R) * x ^ 2 * (1 + x) ^ m' := by
    push_cast; rw [pow_succ]; ring
  have hterm0 : ((m' + 1 : ℕ) : R) * x ^ 2 * (1 + x) ^ m' ≤ 0 := by linarith
  have hpos_m : (0 : R) < ((m' + 1 : ℕ) : R) := by positivity
  have hpos_p : 0 < (1 + x) ^ m' := pow_pos hx m'
  have hx2_le : x ^ 2 ≤ 0 := by
    have h1 : (((m' + 1 : ℕ) : R) * (1 + x) ^ m') * x ^ 2 =
        ((m' + 1 : ℕ) : R) * x ^ 2 * (1 + x) ^ m' := by ring
    exact nonpos_of_mul_nonpos_right (h1.symm ▸ hterm0) (mul_pos hpos_m hpos_p)
  exact sq_eq_zero_iff.mp (le_antisymm hx2_le (sq_nonneg x))

/-- **Compatible-Cloning Separation (`IsNConeROSE` Anti-Cloning & `n ≥ 3` Random-Dictator Break
vs. `N`-Player Cone-Nash Clone Hijack):**
Consider `n = k + 1` players (`k ≥ 2`) on `Fin 2` (`0` = Alice wins, `1` = Bob's `k` identical
compatible clones all simultaneously get `1`):
1. Under **`IsNConeROSE`**, the **unique** solution awards Alice `k / (k + 1)` and each Bob clone
   `1 / (k + 1)`! Thus cloning **strictly backfires** (`1/2 → 1/(k+1)`) AND `IsNConeROSE`
   **strictly violates** `N`-player Random-Dictator Dominance (which gives each Bob clone
   `k / (k + 1) > 1 / (k + 1)`), proving Random-Dictator Dominance is strictly an `n = 2` theorem!
2. On the **exact same game**, **`IsNConeNashRange`** (`∏_i r_i`) has the **unique** solution
   awarding Alice `1 / (k + 1)` and each Bob clone `k / (k + 1)` — **cloning hijacks `N`-player
   Cone-Nash** and drives Alice toward `0`! -/
theorem nConeROSE_vs_nConeNash_compatible_cloning {k : ℕ} (hk : 2 ≤ k) :
    let U : Fin (k + 1) → Fin 1 → Fin 2 → R := fun i _ x =>
      if i.1 = 0 then (if x = 0 then 1 else 0) else (if x = 1 then 1 else 0)
    let p_rose : ProbDist (Fin 2) R :=
      ProbDist.mix (1 / ((k : R) + 1)) (by positivity)
        (by rw [div_le_one (by positivity)]; have : (2 : R) ≤ (k : R) := by exact_mod_cast hk
            linarith)
        (ProbDist.dirac 0) (ProbDist.dirac 1)
    let p_nash : ProbDist (Fin 2) R :=
      ProbDist.mix ((k : R) / ((k : R) + 1)) (by positivity)
        (by rw [div_le_one (by positivity)]; linarith)
        (ProbDist.dirac 0) (ProbDist.dirac 1)
    -- 1. `IsNConeROSE` uniquely picks `p_rose` (Alice = `k/(k+1)`, Bob clones = `1/(k+1)`):
    IsNConeROSE U Set.univ (fun _ => 1) p_rose ∧
    (∀ p, IsNConeROSE U Set.univ (fun _ => 1) p → p = p_rose) ∧
    -- 2. `IsNConeNashRange` uniquely picks `p_nash` (Alice = `1/(k+1)`, Bob clones = `k/(k+1)`):
    IsNConeNashRange U Set.univ p_nash ∧
    (∀ p, IsNConeNashRange U Set.univ p → p = p_nash) ∧
    -- 3. `p_rose` gives Bob clones strictly less than `1/2` AND less than Random Dictator:
    p_rose 1 < (1 / 2 : R) ∧ p_rose 1 < p_nash 1 := by
  have hkpos : (0 : R) < (k : R) := Nat.cast_pos.mpr (by omega)
  have hkge2 : (2 : R) ≤ (k : R) := by exact_mod_cast hk
  have hk1 : (0 : R) < (k : R) + 1 := by linarith
  let U : Fin (k + 1) → Fin 1 → Fin 2 → R := fun i _ x =>
    if i.1 = 0 then (if x = 0 then 1 else 0) else (if x = 1 then 1 else 0)
  let p_rose : ProbDist (Fin 2) R :=
    ProbDist.mix (1 / ((k : R) + 1)) (by positivity)
      (by rw [div_le_one hk1]; linarith)
      (ProbDist.dirac 0) (ProbDist.dirac 1)
  let p_nash : ProbDist (Fin 2) R :=
    ProbDist.mix ((k : R) / ((k : R) + 1)) (by positivity)
      (by rw [div_le_one hk1]; linarith)
      (ProbDist.dirac 0) (ProbDist.dirac 1)
  have hsum2 : ∀ q : ProbDist (Fin 2) R, q 0 + q 1 = 1 := fun q => by
    have h := q.sum_eq_one; rwa [Fin.sum_univ_two] at h
  have hAtt0 : ∀ q : ProbDist (Fin 2) R, coneMinRangeAttain (U 0) q = q 0 := fun q => by
    have hmax : finMax (U 0 0) = 1 := by
      apply le_antisymm
      · rw [finMax_le_iff]; intro x; fin_cases x <;> simp [U]
      · simpa [U] using le_finMax (U 0 0) 0
    have hmin : finMin (U 0 0) = 0 := by
      apply le_antisymm
      · simpa [U] using finMin_le (U 0 0) 1
      · rw [le_finMin_iff]; intro x; fin_cases x <;> simp [U]
    have hexp : q.expect (U 0 0) = q 0 := by
      unfold ProbDist.expect; rw [Fin.sum_univ_two]; simp [U]
    unfold coneMinRangeAttain
    have hfun : (fun r : Fin 1 => rangeAttain (U 0 r) q) = fun _ => q 0 := funext fun r => by
      rw [Fin.eq_zero r]; unfold rangeAttain; simp [hmax, hmin, hexp]
    rw [hfun, finMin_const]
  have hAttSucc : ∀ (j : Fin k) (q : ProbDist (Fin 2) R),
      coneMinRangeAttain (U j.succ) q = q 1 := fun j q => by
    have hmax : finMax (U j.succ 0) = 1 := by
      apply le_antisymm
      · rw [finMax_le_iff]; intro x; fin_cases x <;> simp [U]
      · simpa [U] using le_finMax (U j.succ 0) 1
    have hmin : finMin (U j.succ 0) = 0 := by
      apply le_antisymm
      · simpa [U] using finMin_le (U j.succ 0) 0
      · rw [le_finMin_iff]; intro x; fin_cases x <;> simp [U]
    have hexp : q.expect (U j.succ 0) = q 1 := by
      unfold ProbDist.expect; rw [Fin.sum_univ_two]; simp [U]
    unfold coneMinRangeAttain
    have hfun : (fun r : Fin 1 => rangeAttain (U j.succ r) q) = fun _ => q 1 := funext fun r => by
      rw [Fin.eq_zero r]; unfold rangeAttain; simp [hmax, hmin, hexp]
    rw [hfun, finMin_const]
  have hpr0 : p_rose 0 = (k : R) / ((k : R) + 1) := by
    simp [p_rose, ProbDist.mix, ProbDist.dirac_apply]
    field_simp [hk1.ne']; ring
  have hpr1 : p_rose 1 = 1 / ((k : R) + 1) := by
    simp [p_rose, ProbDist.mix, ProbDist.dirac_apply]
  have hpn0 : p_nash 0 = 1 / ((k : R) + 1) := by
    simp [p_nash, ProbDist.mix, ProbDist.dirac_apply]
    field_simp [hk1.ne']; ring
  have hpn1 : p_nash 1 = (k : R) / ((k : R) + 1) := by
    simp [p_nash, ProbDist.mix, ProbDist.dirac_apply]
  -- Part 1: `IsNConeROSE` existence and uniqueness
  have hROSE : IsNConeROSE U Set.univ (fun _ => 1) p_rose := by
    refine ⟨Set.mem_univ _, fun i => if i.1 = 0 then (k : R) else 1, (k : R) / ((k : R) + 1),
      fun i => by dsimp only; split_ifs <;> positivity, fun q _ => ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, one_mul, hAtt0,
        hAttSucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpr0, hpr1]
      have hq := hsum2 q
      have hLHS : (k : R) * q 0 + (k : R) * q 1 = (k : R) := by linear_combination (k : R) * hq
      have hRHS : (k : R) * ((k : R) / ((k : R) + 1)) + (k : R) * (1 / ((k : R) + 1)) =
          (k : R) := by
        field_simp [hk1.ne']
      rw [hLHS, hRHS]
    · cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, ↓reduceIte, hAtt0, hpr0]
        field_simp [hk1.ne']; ring
      | succ j =>
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, one_mul, hAttSucc, hpr1]
        field_simp [hk1.ne']; ring
  have hROSE_uniq : ∀ p, IsNConeROSE U Set.univ (fun _ => 1) p → p = p_rose := by
    rintro p ⟨_, a, δ, ha, hsup, hdist⟩
    have hp_sum := hsum2 p
    have h0 := hsup (ProbDist.dirac 0) (Set.mem_univ _)
    have h1 := hsup (ProbDist.dirac 1) (Set.mem_univ _)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h0 h1
    simp only [hAtt0, hAttSucc, ProbDist.dirac_apply, ↓reduceIte, Fin.reduceEq,
      mul_one, mul_zero, Finset.sum_const_zero, add_zero, zero_add] at h0 h1
    set B := ∑ j : Fin k, a j.succ
    have hB_eq : ∑ j : Fin k, a j.succ * p 1 = B * p 1 := by rw [← Finset.sum_mul]
    rw [hB_eq] at h0 h1
    -- From `a 0 ≤ a 0 * p 0 + B * p 1` and `B ≤ a 0 * p 0 + B * p 1` with `p 0 + p 1 = 1`:
    have ha0_pos : 0 < a 0 := ha 0
    have hB_pos : 0 < B := Finset.sum_pos (fun j _ => ha j.succ)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hdist0 : a 0 * p 1 = δ := by
      have h := hdist 0; rw [hAtt0] at h
      have hsub : 1 - p 0 = p 1 := by linarith
      rwa [hsub] at h
    have hdistB : B * p 0 = (k : R) * δ := by
      have hterm : ∀ j : Fin k, a j.succ * p 0 = δ := fun j => by
        have h := hdist j.succ; rw [hAttSucc] at h
        have hsub : 1 - p 1 = p 0 := by linarith
        rwa [hsub] at h
      calc B * p 0 = ∑ j : Fin k, a j.succ * p 0 := by rw [Finset.sum_mul]
        _ = ∑ _j : Fin k, δ := Finset.sum_congr rfl fun j _ => hterm j
        _ = (k : R) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
    -- Both `p 0 > 0` and `p 1 > 0` (otherwise `δ = 0` forces `p 0 = 0 ∧ p 1 = 0`, impossible!)
    have hp1_pos : 0 < p 1 := by
      rcases eq_or_lt_of_le (p.nonneg 1) with h | h
      · exfalso
        have hδ0 : δ = 0 := by rw [← hdist0, ← h, mul_zero]
        have hp00 : p 0 = 0 :=
          (mul_eq_zero.mp (by rw [hdistB, hδ0, mul_zero])).resolve_left hB_pos.ne'
        linarith
      · exact h
    have hp0_pos : 0 < p 0 := by
      rcases eq_or_lt_of_le (p.nonneg 0) with h | h
      · exfalso
        have hδ0 : δ = 0 := by
          have : (k : R) * δ = 0 := by rw [← hdistB, ← h, mul_zero]
          exact (mul_eq_zero.mp this).resolve_left hkpos.ne'
        have hp10 : p 1 = 0 := (mul_eq_zero.mp (by rw [hdist0, hδ0])).resolve_left ha0_pos.ne'
        linarith
      · exact h
    -- Hence `a 0 = B`:
    have ha0_le_B : a 0 ≤ B := by
      have : (a 0 - B) * p 1 ≤ 0 := by nlinarith
      linarith [nonpos_of_mul_nonpos_left this hp1_pos]
    have hB_le_a0 : B ≤ a 0 := by
      have : (B - a 0) * p 0 ≤ 0 := by nlinarith
      linarith [nonpos_of_mul_nonpos_left this hp0_pos]
    have haB : a 0 = B := le_antisymm ha0_le_B hB_le_a0
    have hp0_eq : p 0 = (k : R) * p 1 := by
      have hmul : a 0 * p 0 = a 0 * ((k : R) * p 1) := by rw [haB, hdistB, ← hdist0, haB]; ring
      exact mul_left_cancel₀ ha0_pos.ne' hmul
    have hp1_val : p 1 = 1 / ((k : R) + 1) := by
      have : ((k : R) + 1) * p 1 = 1 := by linarith
      field_simp [hk1.ne']; linarith
    have hp0_val : p 0 = (k : R) / ((k : R) + 1) := by
      rw [hp0_eq, hp1_val]; ring
    ext x; fin_cases x
    · dsimp; rw [hp0_val, hpr0]
    · dsimp; rw [hp1_val, hpr1]
  -- Part 2: `IsNConeNashRange` existence and uniqueness via `one_sub_mul_pow_le_one`
  have hprod_eq : ∀ q : ProbDist (Fin 2) R,
      ∏ i : Fin (k + 1), coneMinRangeAttain (U i) q = q 0 * (q 1) ^ k := fun q => by
    rw [Fin.prod_univ_succ]
    simp only [hAtt0, hAttSucc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpn_prod :
      p_nash 0 * (p_nash 1) ^ k = (1 / ((k : R) + 1)) * ((k : R) / ((k : R) + 1)) ^ k := by
    rw [hpn0, hpn1]
  have hmax_prod : ∀ q : ProbDist (Fin 2) R,
      q 0 * (q 1) ^ k ≤ (1 / ((k : R) + 1)) * ((k : R) / ((k : R) + 1)) ^ k := by
    intro q
    let tstar : R := (k : R) / ((k : R) + 1)
    have htstar_pos : 0 < tstar := div_pos hkpos hk1
    let x : R := q 1 / tstar - 1
    have hx : -1 ≤ x := by
      dsimp only [x]; have : 0 ≤ q 1 / tstar := div_nonneg (q.nonneg 1) htstar_pos.le; linarith
    have hq1_eq : q 1 = tstar * (1 + x) := by dsimp only [x]; field_simp [htstar_pos.ne']; ring
    have hq0_eq : q 0 = (1 / ((k : R) + 1)) * (1 - (k : R) * x) := by
      have hq := hsum2 q
      rw [hq1_eq] at hq
      dsimp only [tstar] at hq
      field_simp [hk1.ne'] at hq ⊢; linarith
    have hbern := one_sub_mul_pow_le_one k hx
    rw [hq0_eq, hq1_eq, mul_pow]
    have hrearr : (1 / ((k : R) + 1)) * (1 - (k : R) * x) * (tstar ^ k * (1 + x) ^ k) =
        ((1 / ((k : R) + 1)) * tstar ^ k) * ((1 - (k : R) * x) * (1 + x) ^ k) := by ring
    rw [hrearr]
    have hbase_nn : 0 ≤ (1 / ((k : R) + 1)) * tstar ^ k := by positivity
    nlinarith
  have hNash : IsNConeNashRange U Set.univ p_nash := by
    refine ⟨Set.mem_univ _, fun i => ?_, fun q _ _ => ?_⟩
    · cases i using Fin.cases with
      | zero => rw [hAtt0, hpn0]; positivity
      | succ j => rw [hAttSucc, hpn1]; positivity
    · rw [hprod_eq, hprod_eq, hpn_prod]
      exact hmax_prod q
  have hNash_uniq : ∀ p, IsNConeNashRange U Set.univ p → p = p_nash := by
    intro p hp
    have hge := hp.2.2 p_nash (Set.mem_univ _) hNash.2.1
    rw [hprod_eq, hprod_eq, hpn_prod] at hge
    have heq := le_antisymm (hmax_prod p) hge
    let tstar : R := (k : R) / ((k : R) + 1)
    have htstar_pos : 0 < tstar := div_pos hkpos hk1
    have hbase_pos : 0 < (1 / ((k : R) + 1)) * tstar ^ k := by positivity
    have hp1_pos : 0 < p 1 := by
      rcases eq_or_lt_of_le (p.nonneg 1) with h | h
      · exfalso
        have hk0 : k ≠ 0 := by omega
        rw [← h, zero_pow hk0, mul_zero] at heq
        linarith
      · exact h
    let x : R := p 1 / tstar - 1
    have hx_pos : 0 < 1 + x := by
      dsimp only [x]; have : 0 < p 1 / tstar := div_pos hp1_pos htstar_pos; linarith
    have hp1_eq : p 1 = tstar * (1 + x) := by dsimp only [x]; field_simp [htstar_pos.ne']; ring
    have hp0_eq : p 0 = (1 / ((k : R) + 1)) * (1 - (k : R) * x) := by
      have hp_s := hsum2 p; rw [hp1_eq] at hp_s; dsimp only [tstar] at hp_s
      field_simp [hk1.ne'] at hp_s ⊢; linarith
    rw [hp0_eq, hp1_eq, mul_pow] at heq
    have hrearr : (1 / ((k : R) + 1)) * (1 - (k : R) * x) * (tstar ^ k * (1 + x) ^ k) =
        ((1 / ((k : R) + 1)) * tstar ^ k) * ((1 - (k : R) * x) * (1 + x) ^ k) := by ring
    rw [hrearr] at heq
    have hbern_eq : (1 - (k : R) * x) * (1 + x) ^ k = 1 :=
      mul_left_cancel₀ hbase_pos.ne' (by simpa [mul_one] using heq)
    have hx0 : x = 0 := one_sub_mul_pow_eq_one_imp_zero (by omega) hx_pos hbern_eq
    have hp1_val : p 1 = (k : R) / ((k : R) + 1) := by rw [hp1_eq, hx0]; ring
    have hp0_val : p 0 = 1 / ((k : R) + 1) := by rw [hp0_eq, hx0]; ring
    ext z; fin_cases z
    · dsimp; rw [hp0_val, hpn0]
    · dsimp; rw [hp1_val, hpn1]
  refine ⟨hROSE, hROSE_uniq, hNash, hNash_uniq, ?_, ?_⟩
  · rw [hpr1, div_lt_div_iff₀ hk1 (by norm_num)]; linarith
  · rw [hpr1, hpn1, div_lt_div_iff₀ hk1 hk1]; nlinarith

end NPlayerSharksAndCloning

/-! ### §3. Recursive Strategic `N`-Player Incomplete-Cone ROSE: Ex-Ante vs. Ex-Post -/

section StrategicNConeROSE

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- An **`N`-Player Strategic Game with Incomplete-Value Cones**:
each player `i : Fin n` has a finite nonempty action set `A i`, a finite nonempty completion
index set `ι i`, and payoff family `U i : ι i → (∀ j, A j) → R`. -/
structure NPlayerConeGame (n : ℕ) (R : Type*) where
  A : Fin n → Type*
  [instFinA : ∀ i, Fintype (A i)]
  [instNonA : ∀ i, Nonempty (A i)]
  ι : Fin n → Type*
  [instFinI : ∀ i, Fintype (ι i)]
  [instNonI : ∀ i, Nonempty (ι i)]
  U : ∀ i : Fin n, ι i → (∀ j, A j) → R

attribute [instance] NPlayerConeGame.instFinA NPlayerConeGame.instNonA
  NPlayerConeGame.instFinI NPlayerConeGame.instNonI

/-- **Ex-Ante Cautious Strategic Game (`G.cautiousGame`)**:
each player evaluates every action profile `x` by their worst-case completion
`finMin (fun k => G.U i k x)`. -/
def NPlayerConeGame.cautiousGame (G : NPlayerConeGame n R) : NPlayerGame n R where
  A := G.A
  U x i := finMin (fun k : G.ι i => G.U i k x)

/-- **Ex-Post Completion-Profile Strategic Game (`G.atCompletion κ`)**:
fix one completion `κ i : G.ι i` for each player `i : Fin n`, yielding a sharp `NPlayerGame`. -/
def NPlayerConeGame.atCompletion (G : NPlayerConeGame n R) (κ : ∀ i : Fin n, G.ι i) :
    NPlayerGame n R where
  A := G.A
  U x i := G.U i (κ i) x

/-- Ex-ante cautious recursive `N`-player ROSE value (`ROSE(min_k U)`). -/
def cautiousRoseVal (G : NPlayerConeGame n R) (i : Fin n) : R :=
  roseVal G.cautiousGame i

/-- Ex-ante cautious weighted recursive `N`-player ROSE value. -/
def cautiousWeightedRoseVal (G : NPlayerConeGame n R) (w : Equiv.Perm (Fin n) → R)
    (i : Fin n) : R :=
  weightedRoseVal G.cautiousGame w i

/-- **Joint Credal-Order × Incomplete-Cone Lower ROSE Bound** (`min_{κ, α} weightedRoseVal`):
worst-case recursive ROSE value over BOTH a credal polytope of priority orderings `W : γ → Δ(S_n)`
AND all completion profiles `κ : ∀ j, G.ι j`. -/
def impreciseConeRoseLower {γ : Type*} [Fintype γ] [Nonempty γ]
    (G : NPlayerConeGame n R) (W : γ → Equiv.Perm (Fin n) → R) (i : Fin n) : R :=
  finMin (fun κ : ∀ j : Fin n, G.ι j => impreciseRoseLower (G.atCompletion κ) W i)

/-- **Joint Credal-Order × Incomplete-Cone Upper ROSE Bound** (`max_{κ, α} weightedRoseVal`). -/
def impreciseConeRoseUpper {γ : Type*} [Fintype γ] [Nonempty γ]
    (G : NPlayerConeGame n R) (W : γ → Equiv.Perm (Fin n) → R) (i : Fin n) : R :=
  finMax (fun κ : ∀ j : Fin n, G.ι j => impreciseRoseUpper (G.atCompletion κ) W i)

/-- Ex-post uniform-ordering (`1 / n!`) lower ROSE bound across all completion profiles `κ`. -/
def coneRoseLower (G : NPlayerConeGame n R) (i : Fin n) : R :=
  finMin (fun κ : ∀ j : Fin n, G.ι j => roseVal (G.atCompletion κ) i)

/-- Ex-post uniform-ordering (`1 / n!`) upper ROSE bound across all completion profiles `κ`. -/
def coneRoseUpper (G : NPlayerConeGame n R) (i : Fin n) : R :=
  finMax (fun κ : ∀ j : Fin n, G.ι j => roseVal (G.atCompletion κ) i)

/-- Wrap a sharp `NPlayerGame n R` as a singleton-cone `NPlayerConeGame n R`. -/
def toConeGame (G : NPlayerGame n R) : NPlayerConeGame n R where
  A := G.A
  ι := fun _ => Fin 1
  U i _ x := G.U x i

/-- Positive scaling `d • G` of an `NPlayerConeGame`. -/
def NPlayerConeGame.scale (d : R) (G : NPlayerConeGame n R) : NPlayerConeGame n R where
  A := G.A
  ι := G.ι
  U i k x := d * G.U i k x

/-- Constant per-player shift of an `NPlayerConeGame`. -/
def NPlayerConeGame.shift (c : Fin n → R) (G : NPlayerConeGame n R) : NPlayerConeGame n R where
  A := G.A
  ι := G.ι
  U i k x := G.U i k x + c i

/-- Parallel sum of two `NPlayerConeGame`s sharing the same cone index types `ι`. -/
def NPlayerConeGame.parallelAdd {ι : Fin n → Type*} [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (A₁ A₂ : Fin n → Type*) [∀ i, Fintype (A₁ i)] [∀ i, Nonempty (A₁ i)]
    [∀ i, Fintype (A₂ i)] [∀ i, Nonempty (A₂ i)]
    (U₁ : ∀ i : Fin n, ι i → (∀ j, A₁ j) → R)
    (U₂ : ∀ i : Fin n, ι i → (∀ j, A₂ j) → R) : NPlayerConeGame n R where
  A i := A₁ i × A₂ i
  ι := ι
  U i k x := U₁ i k (fun j => (x j).1) + U₂ i k (fun j => (x j).2)

/-- Reindex / clone completions inside each player's cone via `f : ∀ i, ι' i → G.ι i`. -/
def NPlayerConeGame.reindexCones (G : NPlayerConeGame n R)
    (ι' : Fin n → Type*) [∀ i, Fintype (ι' i)] [∀ i, Nonempty (ι' i)]
    (f : ∀ i : Fin n, ι' i → G.ι i) : NPlayerConeGame n R where
  A := G.A
  ι := ι'
  U i k' x := G.U i (f i k') x

/-- Add completion-specific side-action perturbations `δ i d j k` (e.g. destructive weapons that
may hit even individual completions `k` of player `j`!). -/
def NPlayerConeGame.addConePerturb (G : NPlayerConeGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ (i : Fin n), D i → ∀ (j : Fin n), G.ι j → R) : NPlayerConeGame n R where
  A i := G.A i × D i
  ι := G.ι
  U j k x := G.U j k (fun l => (x l).1) + ∑ i : Fin n, δ i (x i).2 j k

omit [IsStrictOrderedRing R] in
/-- **Exact Singleton Reduction:**
On any sharp game `toConeGame G`, `cautiousRoseVal`, `coneRoseLower`, and `coneRoseUpper` all
collapse identically to `roseVal G`, and `impreciseConeRoseLower`/`Upper` collapse identically
to `impreciseRoseLower`/`Upper`! -/
theorem coneRose_of_singletons {γ : Type*} [Fintype γ] [Nonempty γ]
    (G : NPlayerGame n R) (W : γ → Equiv.Perm (Fin n) → R) (i : Fin n) :
    cautiousRoseVal (toConeGame G) i = roseVal G i ∧
    coneRoseLower (toConeGame G) i = roseVal G i ∧
    coneRoseUpper (toConeGame G) i = roseVal G i ∧
    impreciseConeRoseLower (toConeGame G) W i = impreciseRoseLower G W i ∧
    impreciseConeRoseUpper (toConeGame G) W i = impreciseRoseUpper G W i := by
  have hcaut : (toConeGame G).cautiousGame = G := by
    cases G with
    | mk A U =>
      simp only [toConeGame, NPlayerConeGame.cautiousGame]
      congr 1
  have hat : ∀ κ : ∀ j : Fin n, (toConeGame G).ι j, (toConeGame G).atCompletion κ = G := fun κ => by
    cases G; rfl
  refine ⟨by rw [cautiousRoseVal, hcaut], ?_, ?_, ?_, ?_⟩
  · unfold coneRoseLower; simp_rw [hat]; exact finMin_const _
  · unfold coneRoseUpper; simp_rw [hat]; exact finMax_const _
  · unfold impreciseConeRoseLower; simp_rw [hat]; exact finMin_const _
  · unfold impreciseConeRoseUpper; simp_rw [hat]; exact finMax_const _

omit [IsStrictOrderedRing R] in
/-- **Completion-Cloning Invariance of Both Ex-Ante and Ex-Post Recursive Cone-ROSE:** -/
theorem coneRose_completion_clone_inv {γ : Type*} [Fintype γ] [Nonempty γ]
    (G : NPlayerConeGame n R)
    (ι' : Fin n → Type*) [∀ i, Fintype (ι' i)] [∀ i, Nonempty (ι' i)]
    (f : ∀ i : Fin n, ι' i → G.ι i) (hf : ∀ i, Function.Surjective (f i))
    (W : γ → Equiv.Perm (Fin n) → R) (i : Fin n) :
    cautiousRoseVal (G.reindexCones ι' f) i = cautiousRoseVal G i ∧
    impreciseConeRoseLower (G.reindexCones ι' f) W i = impreciseConeRoseLower G W i ∧
    impreciseConeRoseUpper (G.reindexCones ι' f) W i = impreciseConeRoseUpper G W i := by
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
  refine ⟨by rw [cautiousRoseVal, cautiousRoseVal, hcaut], ?_, ?_⟩
  · unfold impreciseConeRoseLower
    exact finMin_comp_surj (fun κ => impreciseRoseLower (G.atCompletion κ) W i) hFκ_surj
  · unfold impreciseConeRoseUpper
    exact finMax_comp_surj (fun κ => impreciseRoseUpper (G.atCompletion κ) W i) hFκ_surj

/-- **Ex-Ante Cautious Recursive Cone-ROSE Core Axioms (Pareto, Maximin, Sub-Max):** -/
theorem cautiousRoseVal_core_axioms (G : NPlayerConeGame n R) (hn : 0 < n) (i : Fin n) :
    (∑ j : Fin n, cautiousRoseVal G j =
      finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, finMin (fun k => G.U j k x))) ∧
    maximinVal G.cautiousGame i ≤ cautiousRoseVal G i ∧
    cautiousRoseVal G i ≤ maxPayoff G.cautiousGame i :=
  ⟨roseVal_pareto G.cautiousGame hn, roseVal_ge_maximin G.cautiousGame i,
    roseVal_le_max G.cautiousGame i⟩

/-- **Ex-Ante Cautious Threat-Resistance for Uniform Destruction Games:**
Adding utility-burning buttons `δ i d j ≤ 0` (uniform across player `j`'s completions) leaves
`cautiousRoseVal` identically invariant! -/
theorem cautiousRoseVal_threat_resistant (G : NPlayerConeGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hdestr : ∀ i d j, δ i d j ≤ 0) (i : Fin n) :
    cautiousRoseVal (G.addConePerturb D (fun k d j _ => δ k d j)) i = cautiousRoseVal G i := by
  have heq : (G.addConePerturb D (fun k d j _ => δ k d j)).cautiousGame =
      G.cautiousGame.addPerturb D δ := by
    cases G
    simp only [NPlayerConeGame.addConePerturb, NPlayerConeGame.cautiousGame,
      NPlayerGame.addPerturb]
    congr 1; funext x j
    exact finMin_add_const _ _
  rw [cautiousRoseVal, cautiousRoseVal, heq]
  exact roseVal_threat_resistant G.cautiousGame D δ hzero hdestr i

/-- **Completion-Specific Threat-Resistance of Ex-Post Credal Cone-ROSE (`impreciseConeRose`):**
Even when destructive buttons `δ i d j k ≤ 0` target **individual completions `k`** of player `j`
(arbitrary non-uniform completion-specific threats!), BOTH `impreciseConeRoseLower` AND
`impreciseConeRoseUpper` are **100% INVARIANT**! -/
theorem impreciseConeRose_cone_threat_resistant {γ : Type*} [Fintype γ] [Nonempty γ]
    (G : NPlayerConeGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ (i : Fin n), D i → ∀ (j : Fin n), G.ι j → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j k, δ i d₀ j k = 0)
    (hdestr : ∀ i d j k, δ i d j k ≤ 0)
    (W : γ → Equiv.Perm (Fin n) → R) (i : Fin n) :
    impreciseConeRoseLower (G.addConePerturb D δ) W i = impreciseConeRoseLower G W i ∧
    impreciseConeRoseUpper (G.addConePerturb D δ) W i = impreciseConeRoseUpper G W i := by
  have hpt : ∀ κ : ∀ j : Fin n, G.ι j,
      impreciseRoseLower ((G.addConePerturb D δ).atCompletion κ) W i =
        impreciseRoseLower (G.atCompletion κ) W i ∧
      impreciseRoseUpper ((G.addConePerturb D δ).atCompletion κ) W i =
        impreciseRoseUpper (G.atCompletion κ) W i := by
    intro κ
    have hcomp : (G.addConePerturb D δ).atCompletion κ =
        (G.atCompletion κ).addPerturb D (fun k d j => δ k d j (κ j)) := rfl
    rw [hcomp]
    exact impreciseRose_perturb_invariance (G.atCompletion κ) D (fun k d j => δ k d j (κ j))
      (fun k => let ⟨d₀, hd₀⟩ := hzero k; ⟨d₀, fun j => hd₀ j (κ j)⟩)
      (fun k d S _ => Finset.sum_nonpos fun j _ => hdestr k d j (κ j)) W i
  constructor
  · unfold impreciseConeRoseLower
    congr 1; funext κ; exact (hpt κ).1
  · unfold impreciseConeRoseUpper
    congr 1; funext κ; exact (hpt κ).2

/-- **Walley Coherent Lower/Upper Prevision Superadditivity & Subadditivity on Parallel Games:** -/
theorem impreciseConeRose_parallelAdd {γ : Type*} [Fintype γ] [Nonempty γ]
    {ι : Fin n → Type*} [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (A₁ A₂ : Fin n → Type*) [∀ i, Fintype (A₁ i)] [∀ i, Nonempty (A₁ i)]
    [∀ i, Fintype (A₂ i)] [∀ i, Nonempty (A₂ i)]
    (U₁ : ∀ i : Fin n, ι i → (∀ j, A₁ j) → R)
    (U₂ : ∀ i : Fin n, ι i → (∀ j, A₂ j) → R)
    (W : γ → Equiv.Perm (Fin n) → R) (i : Fin n) :
    let G : NPlayerConeGame n R := ⟨A₁, ι, U₁⟩
    let H : NPlayerConeGame n R := ⟨A₂, ι, U₂⟩
    let GH : NPlayerConeGame n R := NPlayerConeGame.parallelAdd A₁ A₂ U₁ U₂
    impreciseConeRoseLower G W i + impreciseConeRoseLower H W i ≤
      impreciseConeRoseLower GH W i ∧
    impreciseConeRoseUpper GH W i ≤
      impreciseConeRoseUpper G W i + impreciseConeRoseUpper H W i := by
  let G : NPlayerConeGame n R := ⟨A₁, ι, U₁⟩
  let H : NPlayerConeGame n R := ⟨A₂, ι, U₂⟩
  let GH : NPlayerConeGame n R := NPlayerConeGame.parallelAdd A₁ A₂ U₁ U₂
  have hat : ∀ κ : ∀ j : Fin n, ι j,
      GH.atCompletion κ = (G.atCompletion κ).parallelAdd (H.atCompletion κ) := fun _ => rfl
  constructor
  · unfold impreciseConeRoseLower
    rw [le_finMin_iff]
    intro κ
    rw [hat κ]
    exact le_trans
      (add_le_add
        (finMin_le (fun κ' : ∀ j : Fin n, ι j => impreciseRoseLower (G.atCompletion κ') W i) κ)
        (finMin_le (fun κ' : ∀ j : Fin n, ι j => impreciseRoseLower (H.atCompletion κ') W i) κ))
      (impreciseRoseLower_parallelAdd_ge (G.atCompletion κ) (H.atCompletion κ) W i)
  · unfold impreciseConeRoseUpper
    rw [finMax_le_iff]
    intro κ
    rw [hat κ]
    exact le_trans
      (impreciseRoseUpper_parallelAdd_le (G.atCompletion κ) (H.atCompletion κ) W i)
      (add_le_add
        (le_finMax (fun κ' : ∀ j : Fin n, ι j => impreciseRoseUpper (G.atCompletion κ') W i) κ)
        (le_finMax (fun κ' : ∀ j : Fin n, ι j => impreciseRoseUpper (H.atCompletion κ') W i) κ))

/-- **Exact `N`-Player Pareto Sum Sandwich for `impreciseConeRose`:**
for every completion profile `κ`, `∑_i lower(i) ≤ maxSurplus(G_κ) ≤ ∑_i upper(i)`. -/
theorem impreciseConeRose_pareto_sandwich {γ : Type*} [Fintype γ] [Nonempty γ]
    (G : NPlayerConeGame n R) (W : γ → Equiv.Perm (Fin n) → R)
    (hW : ∀ α, IsOrderDist (W α)) (hn : 0 < n) :
    ∑ i : Fin n, impreciseConeRoseLower G W i ≤
      finMin (fun κ : ∀ j : Fin n, G.ι j =>
        finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, (G.atCompletion κ).U x j)) ∧
    finMax (fun κ : ∀ j : Fin n, G.ι j =>
        finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, (G.atCompletion κ).U x j)) ≤
      ∑ i : Fin n, impreciseConeRoseUpper G W i := by
  constructor
  · rw [le_finMin_iff]
    intro κ
    calc ∑ i : Fin n, impreciseConeRoseLower G W i
        ≤ ∑ i : Fin n, impreciseRoseLower (G.atCompletion κ) W i :=
          Finset.sum_le_sum fun i _ => finMin_le _ κ
      _ ≤ finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, (G.atCompletion κ).U x j) :=
          (impreciseRose_pareto_sandwich (G.atCompletion κ) W hW hn).1
  · rw [finMax_le_iff]
    intro κ
    calc finMax (fun x : ∀ j, G.A j => ∑ j : Fin n, (G.atCompletion κ).U x j)
        ≤ ∑ i : Fin n, impreciseRoseUpper (G.atCompletion κ) W i :=
          (impreciseRose_pareto_sandwich (G.atCompletion κ) W hW hn).2
      _ ≤ ∑ i : Fin n, impreciseConeRoseUpper G W i :=
          Finset.sum_le_sum fun i _ =>
            le_finMax (fun κ' => impreciseRoseUpper (G.atCompletion κ') W i) κ

omit [IsStrictOrderedRing R] in
/-- **Cone-Clarification & Ordering-Refinement Monotonicity:**
narrowing any players' cones (mapping `G'.ι j → G.ι j`) AND/OR refining the credal ordering
polytope (`W' ⊆ W`) monotonically tightens `[impreciseConeRoseLower, impreciseConeRoseUpper]`
for EVERY player `i : Fin n`! -/
theorem impreciseConeRose_narrow_cone {γ γ' : Type*} [Fintype γ] [Nonempty γ]
    [Fintype γ'] [Nonempty γ'] (G : NPlayerConeGame n R)
    (ι' : Fin n → Type*) [∀ i, Fintype (ι' i)] [∀ i, Nonempty (ι' i)]
    (f : ∀ i : Fin n, ι' i → G.ι i)
    (W : γ → Equiv.Perm (Fin n) → R) (W' : γ' → Equiv.Perm (Fin n) → R)
    (hWsub : ∀ α', ∃ α, W' α' = W α) (i : Fin n) :
    impreciseConeRoseLower G W i ≤ impreciseConeRoseLower (G.reindexCones ι' f) W' i ∧
    impreciseConeRoseUpper (G.reindexCones ι' f) W' i ≤ impreciseConeRoseUpper G W i := by
  constructor
  · unfold impreciseConeRoseLower
    rw [le_finMin_iff]
    intro κ'
    have h1 : impreciseConeRoseLower G W i ≤
        impreciseRoseLower (G.atCompletion (fun j => f j (κ' j))) W i :=
      finMin_le _ (fun j => f j (κ' j))
    have h2 : impreciseRoseLower (G.atCompletion (fun j => f j (κ' j))) W i ≤
        impreciseRoseLower ((G.reindexCones ι' f).atCompletion κ') W' i := by
      unfold impreciseRoseLower
      rw [le_finMin_iff]
      intro α'
      obtain ⟨α, hα⟩ := hWsub α'
      change _ ≤ weightedRoseVal (G.atCompletion (fun j => f j (κ' j))) (W' α') i
      rw [hα]
      exact finMin_le _ α
    exact le_trans h1 h2
  · unfold impreciseConeRoseUpper
    rw [finMax_le_iff]
    intro κ'
    have h1 : impreciseRoseUpper ((G.reindexCones ι' f).atCompletion κ') W' i ≤
        impreciseRoseUpper (G.atCompletion (fun j => f j (κ' j))) W i := by
      unfold impreciseRoseUpper
      rw [finMax_le_iff]
      intro α'
      obtain ⟨α, hα⟩ := hWsub α'
      change weightedRoseVal (G.atCompletion (fun j => f j (κ' j))) (W' α') i ≤ _
      rw [hα]
      exact le_finMax (fun β => weightedRoseVal (G.atCompletion (fun j => f j (κ' j))) (W β) i) α
    have h2 : impreciseRoseUpper (G.atCompletion (fun j => f j (κ' j))) W i ≤
        impreciseConeRoseUpper G W i :=
      le_finMax (fun κ => impreciseRoseUpper (G.atCompletion κ) W i) (fun j => f j (κ' j))
    exact le_trans h1 h2

end StrategicNConeROSE

/-! ### §4. Exact Two-Way Separation: Ex-Ante `cautiousRoseVal` vs. Ex-Post `coneRoseLower` -/

section ExAnteVsExPostSeparation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Direction 1 (`cautiousRoseVal < coneRoseLower` — The Ex-Ante Hedging Tax):**
When Bob has 2 pure actions (`Bool`) and 2 incompatible completions (`U_B 0 = (10, 0)`,
`U_B 1 = (0, 10)`) against passive Alice (`U_A = 0`):
* Ex-ante `cautiousRoseVal` = `0` (neither pure action hedges both completions).
* Ex-post `coneRoseLower` = `10` (every completion independently achieves `10`!). -/
theorem cautiousRose_lt_completionRoseLower :
    ∃ G : NPlayerConeGame.{_, 0, 0} 2 R,
      cautiousRoseVal G 1 = 0 ∧ coneRoseLower G 1 = 10 ∧
      cautiousRoseVal G 1 < coneRoseLower G 1 := by
  let G : NPlayerConeGame.{_, 0, 0} 2 R :=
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
  have h1 : cautiousRoseVal G 1 = 0 := roseVal_nullPlayer G.cautiousGame 1 hcaut0
  have h2 : coneRoseLower G 1 = 10 := by
    have hcomp : ∀ κ : ∀ j : Fin 2, G.ι j, roseVal (G.atCompletion κ) 1 = 10 := by
      intro κ
      have h0null : ∀ x, (G.atCompletion κ).U x 0 = 0 := fun _ => by
        simp [NPlayerConeGame.atCompletion, G]
      have hA0 : roseVal (G.atCompletion κ) 0 = 0 := roseVal_nullPlayer _ 0 h0null
      have hpar := roseVal_pareto (G.atCompletion κ) (by omega)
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
    unfold coneRoseLower
    simp_rw [hcomp]; exact finMin_const 10
  exact ⟨G, h1, h2, by rw [h1, h2]; norm_num⟩

/-- **Direction 2 (`coneRoseLower < cautiousRoseVal` — The Adversarial-Completion Externality):**
When passive Alice gets `(10, 0)` on Bob's actions `(true, false)` while Bob's unresolved cone
has `U_B 0 = (0, 10)` and `U_B 1 = (0, 0)`:
* Ex-ante `cautiousRoseVal` gives Alice `10` (Bob's cautious utility is identically `0`!).
* Ex-post `coneRoseLower` gives Alice `0` (at completion `κ_B = 0`, Bob extracts the full `10`!). -/
theorem completionRoseLower_lt_cautiousRose :
    ∃ G : NPlayerConeGame.{_, 0, 0} 2 R,
      coneRoseLower G 0 = 0 ∧ cautiousRoseVal G 0 = 10 ∧
      coneRoseLower G 0 < cautiousRoseVal G 0 := by
  let G : NPlayerConeGame.{_, 0, 0} 2 R :=
    { A := fun _ => Bool
      ι := fun _ => Fin 2
      U := fun i k x =>
        if i = 0 then (if x 1 = true then 10 else 0)
        else if k = 0 then (if x 1 = true then 0 else 10) else 0 }
  have hBcaut0 : ∀ x, G.cautiousGame.U x 1 = 0 := fun x => by
    dsimp only [NPlayerConeGame.cautiousGame, G]
    apply le_antisymm
    · exact (finMin_le _ (1 : Fin 2)).trans (by simp)
    · rw [le_finMin_iff]; intro k; fin_cases k <;> cases (x 1 : Bool) <;> norm_num
  have hB0 : roseVal G.cautiousGame 1 = 0 := roseVal_nullPlayer G.cautiousGame 1 hBcaut0
  have hCautA : cautiousRoseVal G 0 = 10 := by
    have hpar := roseVal_pareto G.cautiousGame (by omega)
    rw [Fin.sum_univ_two, hB0, add_zero] at hpar
    rw [cautiousRoseVal, hpar]
    apply le_antisymm
    · rw [finMax_le_iff]; intro x
      rw [Fin.sum_univ_two, hBcaut0 x, add_zero]
      dsimp only [NPlayerConeGame.cautiousGame, G]
      simp only [↓reduceIte, finMin_const]
      cases (x 1 : Bool) <;> norm_num
    · let xT : ∀ j : Fin 2, G.cautiousGame.A j := fun _ => true
      have hle := le_finMax (fun x : ∀ j : Fin 2, G.cautiousGame.A j =>
        ∑ j : Fin 2, G.cautiousGame.U x j) xT
      rw [Fin.sum_univ_two, hBcaut0 xT, add_zero] at hle
      have hval : G.cautiousGame.U xT 0 = 10 := by
        dsimp only [NPlayerConeGame.cautiousGame, G, xT]
        simp [finMin_const]
      linarith
  have hCompA : coneRoseLower G 0 = 0 := by
    let κ₀ : ∀ j : Fin 2, G.ι j := fun _ => 0
    have hκ₀_0 : roseVal (G.atCompletion κ₀) 0 = 0 := by
      have hpar := roseVal_pareto (G.atCompletion κ₀) (by omega)
      rw [Fin.sum_univ_two] at hpar
      have hsum_le : finMax (fun x : ∀ j : Fin 2, (G.atCompletion κ₀).A j =>
          ∑ j : Fin 2, (G.atCompletion κ₀).U x j) ≤ 10 := by
        rw [finMax_le_iff]; intro x
        rw [Fin.sum_univ_two]
        dsimp only [NPlayerConeGame.atCompletion, G, κ₀]
        cases (x 1 : Bool) <;> norm_num
      have hB_ge : 10 ≤ roseVal (G.atCompletion κ₀) 1 := by
        refine le_trans ?_ (roseVal_ge_maximin (G.atCompletion κ₀) 1)
        unfold maximinVal
        refine le_trans ?_ (le_finMax _ (false : (G.atCompletion κ₀).A 1))
        rw [le_finMin_iff]; intro x
        dsimp only [NPlayerConeGame.atCompletion, G, κ₀]
        simp [Function.update]
      have hA_ge : 0 ≤ roseVal (G.atCompletion κ₀) 0 := by
        refine le_trans ?_ (roseVal_ge_maximin (G.atCompletion κ₀) 0)
        unfold maximinVal
        refine le_trans ?_ (le_finMax _ (true : (G.atCompletion κ₀).A 0))
        rw [le_finMin_iff]; intro x
        dsimp only [NPlayerConeGame.atCompletion, G, κ₀]
        split_ifs <;> norm_num
      linarith
    have h_all_nn : ∀ κ : ∀ j : Fin 2, G.ι j, 0 ≤ roseVal (G.atCompletion κ) 0 := fun κ => by
      refine le_trans ?_ (roseVal_ge_maximin (G.atCompletion κ) 0)
      unfold maximinVal
      refine le_trans ?_ (le_finMax _ (true : (G.atCompletion κ).A 0))
      rw [le_finMin_iff]; intro x
      dsimp only [NPlayerConeGame.atCompletion, G]
      split_ifs <;> norm_num
    apply le_antisymm
    · rw [← hκ₀_0]; exact finMin_le _ κ₀
    · exact le_finMin_iff.mpr h_all_nn
  exact ⟨G, hCompA, hCautA, by rw [hCompA, hCautA]; norm_num⟩

end ExAnteVsExPostSeparation

/-! ### §5. Conservative Utility-Splitting Clone-Proofness for Incomplete Cones -/

section ConeCarvingConservation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **`(k + 1)`-Player Conservative-Split Cooperative Unanimity Game with Incomplete Cones:**
Suppose the cooperative surplus is uncertain across `m ≥ 1` positive values `v : Fin m → R`
(`∀ r, 0 < v r`). Players `0, ..., k - 1` are `k` conservative clones of Alice (each holding
`v r / (2 k)` in completion `r`), and player `k` is Bob (holding `v r / 2` in completion `r`). -/
def unanimityConeSplitGame (k m : ℕ) [NeZero m] (v : Fin m → R) : NPlayerConeGame (k + 1) R where
  A := fun _ => Bool
  ι := fun _ => Fin m
  U i r x :=
    if ∀ j, x j = true then
      if i.1 < k then v r / (2 * (k : R)) else v r / 2
    else 0

/-- **Ex-Ante `cautiousRoseVal` Is 100% Clone-Proof Under Conservative Splitting for Incomplete
Cones (`Sub-Max` + `Pareto`):**
For every `k ≥ 1` and positive cone `v : Fin m → R`, Bob receives **exactly `finMin v / 2`**
and Alice's entire `k`-clone lineage receives **identically `finMin v / 2`**, independent of `k`! -/
theorem cautiousRose_conserved_unanimity_cloneProof {k m : ℕ} [NeZero m]
    (hk : 1 ≤ k) (v : Fin m → R) (hv : ∀ r, 0 < v r) :
    let G := unanimityConeSplitGame k m v
    cautiousRoseVal G ⟨k, Nat.lt_succ_self k⟩ = finMin v / 2 ∧
    (∑ i : Fin k, cautiousRoseVal G ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩) =
      finMin v / 2 := by
  intro G
  have hkpos : (0 : R) < (k : R) := Nat.cast_pos.mpr (by omega)
  have hmin_pos : 0 < finMin v := by
    obtain ⟨r₀, hr₀⟩ := finMin_exists v; rw [hr₀]; exact hv r₀
  have hcaut_eq : G.cautiousGame = unanimitySplitGame k (finMin v) := by
    unfold G unanimityConeSplitGame NPlayerConeGame.cautiousGame unanimitySplitGame
    congr 1; funext x i
    by_cases hall : ∀ j, x j = true
    · by_cases hik : i.1 < k
      · simp only [hall, implies_true, hik, ↓reduceIte]
        apply le_antisymm
        · obtain ⟨r₀, hr₀⟩ := finMin_exists v
          rw [hr₀]
          exact finMin_le (fun r => v r / (2 * (k : R))) r₀
        · rw [le_finMin_iff]
          intro r
          exact div_le_div_of_nonneg_right (finMin_le v r) (by positivity)
      · simp only [hall, implies_true, hik, ↓reduceIte]
        apply le_antisymm
        · obtain ⟨r₀, hr₀⟩ := finMin_exists v
          rw [hr₀]
          exact finMin_le (fun r => v r / 2) r₀
        · rw [le_finMin_iff]
          intro r
          exact div_le_div_of_nonneg_right (finMin_le v r) (by norm_num)
    · simp only [hall, ↓reduceIte]
      exact finMin_const 0
  have hclone := roseVal_conserved_unanimity_cloneProof hk hmin_pos
  unfold cautiousRoseVal
  rw [hcaut_eq]
  exact ⟨hclone.1, hclone.2⟩

/-- **Ex-Post `coneRoseLower` & `coneRoseUpper` Are 100% Clone-Proof Under Conservative Splitting
(Even Across Arbitrary Mixed Completion Profiles `κ : Fin (k + 1) → Fin m`!):**
For every `k ≥ 1` and positive cone `v : Fin m → R`:
* Bob's `[coneRoseLower, coneRoseUpper]` interval is **exact `[finMin v / 2, finMax v / 2]`**
  — completely independent of `k`!
* Every Alice clone `i < k` has `[coneRoseLower, coneRoseUpper] = [finMin v / (2 k),
  finMax v / (2 k)]`, so the sum of Alice's `k`-clone lower bounds is **`finMin v / 2`** and
  the sum of her upper bounds is **`finMax v / 2`** — 100% invariant to `k`! -/
theorem coneRoseLower_conserved_unanimity_cloneProof {k m : ℕ} [NeZero m]
    (hk : 1 ≤ k) (v : Fin m → R) (hv : ∀ r, 0 < v r) :
    let G := unanimityConeSplitGame k m v
    coneRoseLower G ⟨k, Nat.lt_succ_self k⟩ = finMin v / 2 ∧
    coneRoseUpper G ⟨k, Nat.lt_succ_self k⟩ = finMax v / 2 ∧
    (∑ i : Fin k, coneRoseLower G ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩) =
      finMin v / 2 ∧
    (∑ i : Fin k, coneRoseUpper G ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩) =
      finMax v / 2 := by
  intro G
  have hkpos : (0 : R) < (k : R) := Nat.cast_pos.mpr (by omega)
  have hcomp_exact : ∀ (κ : ∀ j : Fin (k + 1), G.ι j) (i : Fin (k + 1)),
      roseVal (G.atCompletion κ) i =
        if i.1 < k then v (κ i) / (2 * (k : R)) else v (κ i) / 2 := by
    intro κ i
    let pay : Fin (k + 1) → R := fun j =>
      if j.1 < k then v (κ j) / (2 * (k : R)) else v (κ j) / 2
    have hpay_pos : ∀ j, 0 < pay j := fun j => by
      dsimp only [pay]; split_ifs
      · exact div_pos (hv (κ j)) (by positivity)
      · exact div_pos (hv (κ j)) (by norm_num)
    have hmax_j : ∀ j, maxPayoff (G.atCompletion κ) j = pay j := fun j => by
      unfold maxPayoff
      apply le_antisymm
      · rw [finMax_le_iff]; intro x
        dsimp only [NPlayerConeGame.atCompletion, G, unanimityConeSplitGame]
        split_ifs with h1 h2
        · dsimp only [pay]; simp [h2]
        · dsimp only [pay]; simp [h2]
        · exact (hpay_pos j).le
      · have hle := le_finMax (fun x : ∀ l : Fin (k + 1), (G.atCompletion κ).A l =>
          (G.atCompletion κ).U x j) (fun _ => true)
        have hval : (G.atCompletion κ).U (fun _ => true) j = pay j := by
          simp [NPlayerConeGame.atCompletion, G, unanimityConeSplitGame, pay]
        rwa [hval] at hle
    have hsurp : finMax (fun x : ∀ l : Fin (k + 1), (G.atCompletion κ).A l =>
        ∑ j : Fin (k + 1), (G.atCompletion κ).U x j) = ∑ j : Fin (k + 1), pay j := by
      apply le_antisymm
      · rw [finMax_le_iff]; intro x
        exact Finset.sum_le_sum fun j _ => by
          rw [← hmax_j j]; exact le_finMax (fun y => (G.atCompletion κ).U y j) x
      · have hle := le_finMax (fun x : ∀ l : Fin (k + 1), (G.atCompletion κ).A l =>
          ∑ j : Fin (k + 1), (G.atCompletion κ).U x j) (fun _ => true)
        have hval : ∑ j : Fin (k + 1), (G.atCompletion κ).U (fun _ => true) j =
            ∑ j : Fin (k + 1), pay j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [NPlayerConeGame.atCompletion, G, unanimityConeSplitGame, pay]
        rwa [hval] at hle
    have hpar := roseVal_pareto (G.atCompletion κ) (Nat.succ_pos k)
    rw [hsurp] at hpar
    have hle_all : ∀ j, roseVal (G.atCompletion κ) j ≤ pay j := fun j =>
      (hmax_j j) ▸ roseVal_le_max (G.atCompletion κ) j
    have hdiff_sum : ∑ j : Fin (k + 1), (pay j - roseVal (G.atCompletion κ) j) = 0 := by
      rw [Finset.sum_sub_distrib, hpar, sub_self]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      sub_nonneg.mpr (hle_all j))).mp hdiff_sum i (Finset.mem_univ i)
    linarith
  have hBob_lo : coneRoseLower G ⟨k, Nat.lt_succ_self k⟩ = finMin v / 2 := by
    unfold coneRoseLower
    simp_rw [hcomp_exact]
    have hk_not : ¬ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).1 < k := lt_irrefl k
    simp only [hk_not, ↓reduceIte]
    apply le_antisymm
    · obtain ⟨r₀, hr₀⟩ := finMin_exists v
      rw [hr₀]
      exact finMin_le (fun κ : ∀ j : Fin (k + 1), G.ι j => v (κ ⟨k, Nat.lt_succ_self k⟩) / 2)
        (fun _ => r₀)
    · rw [le_finMin_iff]
      intro κ
      exact div_le_div_of_nonneg_right (finMin_le v (κ ⟨k, Nat.lt_succ_self k⟩)) (by norm_num)
  have hBob_hi : coneRoseUpper G ⟨k, Nat.lt_succ_self k⟩ = finMax v / 2 := by
    unfold coneRoseUpper
    simp_rw [hcomp_exact]
    have hk_not : ¬ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).1 < k := lt_irrefl k
    simp only [hk_not, ↓reduceIte]
    apply le_antisymm
    · rw [finMax_le_iff]
      intro κ
      exact div_le_div_of_nonneg_right (le_finMax v (κ ⟨k, Nat.lt_succ_self k⟩)) (by norm_num)
    · obtain ⟨r₀, hr₀⟩ := finMax_exists v
      rw [hr₀]
      exact le_finMax (fun κ : ∀ j : Fin (k + 1), G.ι j => v (κ ⟨k, Nat.lt_succ_self k⟩) / 2)
        (fun _ => r₀)
  have hClone_lo : ∀ i : Fin k,
      coneRoseLower G ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩ =
        finMin v / (2 * (k : R)) := fun i => by
    unfold coneRoseLower
    simp_rw [hcomp_exact]
    have hi_lt : (⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)).1 < k := i.2
    simp only [hi_lt, ↓reduceIte]
    apply le_antisymm
    · obtain ⟨r₀, hr₀⟩ := finMin_exists v
      rw [hr₀]
      exact finMin_le (fun κ : ∀ j : Fin (k + 1), G.ι j =>
        v (κ ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩) / (2 * (k : R))) (fun _ => r₀)
    · rw [le_finMin_iff]
      intro κ
      exact div_le_div_of_nonneg_right (finMin_le v _) (by positivity)
  have hClone_hi : ∀ i : Fin k,
      coneRoseUpper G ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩ =
        finMax v / (2 * (k : R)) := fun i => by
    unfold coneRoseUpper
    simp_rw [hcomp_exact]
    have hi_lt : (⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩ : Fin (k + 1)).1 < k := i.2
    simp only [hi_lt, ↓reduceIte]
    apply le_antisymm
    · rw [finMax_le_iff]
      intro κ
      exact div_le_div_of_nonneg_right (le_finMax v _) (by positivity)
    · obtain ⟨r₀, hr₀⟩ := finMax_exists v
      rw [hr₀]
      exact le_finMax (fun κ : ∀ j : Fin (k + 1), G.ι j =>
        v (κ ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩) / (2 * (k : R))) (fun _ => r₀)
  refine ⟨hBob_lo, hBob_hi, ?_, ?_⟩
  · simp_rw [hClone_lo, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkpos.ne']
  · simp_rw [hClone_hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkpos.ne']

end ConeCarvingConservation

end Rati.Values
