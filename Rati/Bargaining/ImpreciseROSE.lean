/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.WeightedROSE
import Rati.Bargaining.NonProductive

/-!
# Imprecise / Credal ROSE & Causal-DAG Order Polytopes

Rather than committing to a single uniform `1 / n!` prior over logical priority orderings `S_n`,
this module treats logical commitment priority as **Knightian / imprecise uncertainty** over a
finitely-generated credal polytope `conv { W α | α : ι } ⊆ Δ(S_n)` — completely `ℝ`-free over any
linearly ordered field `R`:

1. **§1 Credal Ordering Envelopes & Exact Polytope Extrema**:
   * `IsOrderDist w`: probability distribution over `S_n` (`0 ≤ w σ` and `∑ w = 1`).
   * `impreciseRoseLower G W i` and `impreciseRoseUpper G W i`: exact lower/upper ROSE bounds over
     the entire convex hull `conv { W α | α : ι }` (`impreciseRoseLower_le_convexWeight`,
     `convexWeight_le_impreciseRoseUpper`).

2. **§2 Walley Coherent Lower/Upper Prevision Properties**:
   * Sandwich bounds: `maximinVal G i ≤ lower ≤ upper ≤ maxPayoff G i` and Pareto sum sandwich
     `∑ lower ≤ maxSurplus ≤ ∑ upper`.
   * Positive homogeneity (`_scale`), constant shift equivariance (`_shift`), **Walley
     superadditivity of lower / subadditivity of upper** on parallel game sums
     (`impreciseRoseLower_parallelAdd_ge`, `impreciseRoseUpper_parallelAdd_le`), `ℝ`-free
     Lipschitz continuity (`2 ^ n * n * ε`), surjection/redundancy invariance, unified
     non-productive perturbation invariance, harm-independent side-action proportionality, null
     player, and credal-refinement monotonicity.

3. **§3 Full ROSE Order Polytope & Exact 2-Player Ambiguity Width `|Λ(G)|`**:
   * `diracOrder σ`, `fullPolytopeLower G i`, `fullPolytopeUpper G i` spanning `conv { initVal σ }`.
   * Contains standard `roseVal` (`fullPolytopeLower_le_roseVal`, `roseVal_le_fullPolytopeUpper`).
   * **`fullPolytope_two_spread_eq_abs_commitmentPremium`**: For every 2-player game `G`, both
     players' imprecise ambiguity spread equals `|commitmentPremium G|` identically!
   * **`fullPolytope_two_sharp_iff_commitmentPremium_zero`**: The polytope collapses to a sharp
     point iff `Λ(G) = 0`.
   * **`fullPolytope_timingMetaGame_sharp`**: One round of endogenous timing collapses the entire
     order polytope onto `rose2 G`.

4. **§4 Causal-DAG Linear Extensions & DAG-Automorphism Symmetry**:
   * `LinearExt prec`: permutations respecting causal precedence `prec : Fin n → Fin n → Prop`.
   * `dagPolytopeLower`, `dagPolytopeUpper`: imprecise ROSE over all linear extensions `L(prec)`.
   * **`dagPolytope_tighten`**: Adding causal edges narrows the imprecise ROSE interval.
   * **`dagPolytope_aut_symm`**: Any player permutation that is both a game symmetry and an
     automorphism of the causal DAG preserves both lower and upper DAG-ROSE bounds!
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Credal Ordering Envelopes & Exact Polytope Extrema -/

section ImpreciseCore

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A probability distribution over player commitment orderings `S_n`. -/
def IsOrderDist (w : Equiv.Perm (Fin n) → R) : Prop :=
  (∀ σ, 0 ≤ w σ) ∧ ∑ σ : Equiv.Perm (Fin n), w σ = 1

/-- Lower (conservative / Walley bid) ROSE bound over a credal family `W : ι → Δ(S_n)`. -/
def impreciseRoseLower {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R) (i : Fin n) : R :=
  finMin (fun α => weightedRoseVal G (W α) i)

/-- Upper (optimistic / Walley ask) ROSE bound over a credal family `W : ι → Δ(S_n)`. -/
def impreciseRoseUpper {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R) (i : Fin n) : R :=
  finMax (fun α => weightedRoseVal G (W α) i)

/-- Imprecise ambiguity spread (bid–ask width) `upper - lower` for player `i`. -/
def impreciseRoseSpread {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R) (i : Fin n) : R :=
  impreciseRoseUpper G W i - impreciseRoseLower G W i

/-- Convex combination of ordering distributions `W : ι → Δ(S_n)` with weights `c : ι → R`. -/
def convexOrderWeight {ι : Type*} [Fintype ι]
    (W : ι → Equiv.Perm (Fin n) → R) (c : ι → R) : Equiv.Perm (Fin n) → R :=
  fun σ => ∑ α : ι, c α * W α σ

theorem isOrderDist_convexOrderWeight {ι : Type*} [Fintype ι]
    (W : ι → Equiv.Perm (Fin n) → R) (hW : ∀ α, IsOrderDist (W α))
    (c : ι → R) (hc0 : ∀ α, 0 ≤ c α) (hc1 : ∑ α : ι, c α = 1) :
    IsOrderDist (convexOrderWeight W c) := by
  constructor
  · intro σ
    exact Finset.sum_nonneg fun α _ => mul_nonneg (hc0 α) ((hW α).1 σ)
  · unfold convexOrderWeight
    rw [Finset.sum_comm]
    have hinner : ∀ α : ι, ∑ σ : Equiv.Perm (Fin n), c α * W α σ = c α := by
      intro α
      rw [← Finset.mul_sum, (hW α).2, mul_one]
    simp_rw [hinner]
    exact hc1

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem weightedRoseVal_convexOrderWeight {ι : Type*} [Fintype ι]
    [LinearOrder R] [IsStrictOrderedRing R]
    (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R) (c : ι → R) (i : Fin n) :
    weightedRoseVal G (convexOrderWeight W c) i =
      ∑ α : ι, c α * weightedRoseVal G (W α) i := by
  unfold weightedRoseVal convexOrderWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => by ring

/-- **Exact Polytope Lower Bound**: Every distribution in the convex hull `conv { W α }` gives
player `i` at least `impreciseRoseLower G W i`. -/
theorem impreciseRoseLower_le_convexWeight {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R)
    (c : ι → R) (hc0 : ∀ α, 0 ≤ c α) (hc1 : ∑ α : ι, c α = 1) (i : Fin n) :
    impreciseRoseLower G W i ≤ weightedRoseVal G (convexOrderWeight W c) i := by
  rw [weightedRoseVal_convexOrderWeight]
  have hle : ∑ α : ι, c α * impreciseRoseLower G W i ≤
      ∑ α : ι, c α * weightedRoseVal G (W α) i :=
    Finset.sum_le_sum fun α _ =>
      mul_le_mul_of_nonneg_left (finMin_le (fun β => weightedRoseVal G (W β) i) α) (hc0 α)
  rw [← Finset.sum_mul, hc1, one_mul] at hle
  exact hle

/-- **Exact Polytope Upper Bound**: Every distribution in the convex hull `conv { W α }` gives
player `i` at most `impreciseRoseUpper G W i`. -/
theorem convexWeight_le_impreciseRoseUpper {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R)
    (c : ι → R) (hc0 : ∀ α, 0 ≤ c α) (hc1 : ∑ α : ι, c α = 1) (i : Fin n) :
    weightedRoseVal G (convexOrderWeight W c) i ≤ impreciseRoseUpper G W i := by
  rw [weightedRoseVal_convexOrderWeight]
  have hle : ∑ α : ι, c α * weightedRoseVal G (W α) i ≤
      ∑ α : ι, c α * impreciseRoseUpper G W i :=
    Finset.sum_le_sum fun α _ =>
      mul_le_mul_of_nonneg_left (le_finMax (fun β => weightedRoseVal G (W β) i) α) (hc0 α)
  rw [← Finset.sum_mul, hc1, one_mul] at hle
  exact hle

end ImpreciseCore

/-! ### §2 Walley Coherent Lower/Upper Prevision Properties -/

section WalleyCoherence

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem abs_finMin_sub_le {α : Type*} [Fintype α] [Nonempty α]
    {f g : α → R} {ε : R} (h : ∀ a, |f a - g a| ≤ ε) :
    |finMin f - finMin g| ≤ ε := by
  rw [abs_le]
  constructor
  · rcases finMin_exists f with ⟨a, ha⟩
    rw [ha]
    have h1 : finMin g ≤ g a := finMin_le g a
    have h2 := (abs_le.mp (h a)).1
    linarith
  · rcases finMin_exists g with ⟨a, ha⟩
    rw [ha]
    have h1 : finMin f ≤ f a := finMin_le f a
    have h2 := (abs_le.mp (h a)).2
    linarith

omit [IsStrictOrderedRing R] in
theorem impreciseRoseLower_le_upper (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R)
    (i : Fin n) :
    impreciseRoseLower G W i ≤ impreciseRoseUpper G W i :=
  finMin_le_finMax _

theorem impreciseRoseSpread_nonneg (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R)
    (i : Fin n) :
    0 ≤ impreciseRoseSpread G W i :=
  sub_nonneg.mpr (impreciseRoseLower_le_upper G W i)

theorem maximin_le_impreciseRoseLower (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R)
    (hW : ∀ α, IsOrderDist (W α)) (i : Fin n) :
    maximinVal G i ≤ impreciseRoseLower G W i :=
  le_finMin_iff.mpr fun α => weightedRoseVal_ge_maximin G (W α) (hW α).1 (hW α).2 i

theorem impreciseRoseUpper_le_maxPayoff (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R)
    (hW : ∀ α, IsOrderDist (W α)) (i : Fin n) :
    impreciseRoseUpper G W i ≤ maxPayoff G i :=
  finMax_le_iff.mpr fun α => weightedRoseVal_le_max G (W α) (hW α).1 (hW α).2 i

/-- **Pareto Sum Sandwich**: The sum of lower ROSE bounds never exceeds max surplus, and the sum
of upper ROSE bounds is always at least max surplus. -/
theorem impreciseRose_pareto_sandwich (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R)
    (hW : ∀ α, IsOrderDist (W α)) (hn : 0 < n) :
    ∑ i : Fin n, impreciseRoseLower G W i ≤
      finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) ∧
    finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) ≤
      ∑ i : Fin n, impreciseRoseUpper G W i := by
  let α₀ : ι := Classical.arbitrary ι
  have hpar := weightedRoseVal_pareto G (W α₀) (hW α₀).2 hn
  constructor
  · rw [← hpar]
    exact Finset.sum_le_sum fun i _ => finMin_le (fun α => weightedRoseVal G (W α) i) α₀
  · rw [← hpar]
    exact Finset.sum_le_sum fun i _ => le_finMax (fun α => weightedRoseVal G (W α) i) α₀

theorem impreciseRoseLower_scale (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R)
    (i : Fin n) {d : R} (hd : 0 ≤ d) :
    impreciseRoseLower (G.scale d) W i = d * impreciseRoseLower G W i := by
  unfold impreciseRoseLower
  simp_rw [weightedRoseVal_scale G _ i hd]
  exact finMin_mul_nonneg hd _

theorem impreciseRoseUpper_scale (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R)
    (i : Fin n) {d : R} (hd : 0 ≤ d) :
    impreciseRoseUpper (G.scale d) W i = d * impreciseRoseUpper G W i := by
  unfold impreciseRoseUpper
  simp_rw [weightedRoseVal_scale G _ i hd]
  exact finMax_mul_nonneg hd _

theorem impreciseRoseLower_shift (G : NPlayerGame n R) (c : Fin n → R)
    (W : ι → Equiv.Perm (Fin n) → R) (hW : ∀ α, IsOrderDist (W α)) (i : Fin n) :
    impreciseRoseLower (G.shift c) W i = impreciseRoseLower G W i + c i := by
  unfold impreciseRoseLower
  have hfn : (fun α => weightedRoseVal (G.shift c) (W α) i) =
      fun α => weightedRoseVal G (W α) i + c i :=
    funext fun α => weightedRoseVal_shift G c (W α) (hW α).2 i
  rw [hfn, finMin_add_const]

theorem impreciseRoseUpper_shift (G : NPlayerGame n R) (c : Fin n → R)
    (W : ι → Equiv.Perm (Fin n) → R) (hW : ∀ α, IsOrderDist (W α)) (i : Fin n) :
    impreciseRoseUpper (G.shift c) W i = impreciseRoseUpper G W i + c i := by
  unfold impreciseRoseUpper
  have hfn : (fun α => weightedRoseVal (G.shift c) (W α) i) =
      fun α => weightedRoseVal G (W α) i + c i :=
    funext fun α => weightedRoseVal_shift G c (W α) (hW α).2 i
  rw [hfn, finMax_add_const]

private theorem weightedRoseVal_parallelAdd (G H : NPlayerGame n R)
    (w : Equiv.Perm (Fin n) → R) (i : Fin n) :
    weightedRoseVal (G.parallelAdd H) w i = weightedRoseVal G w i + weightedRoseVal H w i := by
  unfold weightedRoseVal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [initVal_parallelAdd]
  ring

/-- **Walley Superadditivity of Lower ROSE on Parallel Games**:
`lower(G + H) ≥ lower(G) + lower(H)` — exact coherent lower prevision superadditivity! -/
theorem impreciseRoseLower_parallelAdd_ge (G H : NPlayerGame n R)
    (W : ι → Equiv.Perm (Fin n) → R) (i : Fin n) :
    impreciseRoseLower G W i + impreciseRoseLower H W i ≤
      impreciseRoseLower (G.parallelAdd H) W i := by
  unfold impreciseRoseLower
  refine le_finMin_iff.mpr fun α => ?_
  rw [weightedRoseVal_parallelAdd]
  exact add_le_add (finMin_le _ α) (finMin_le _ α)

/-- **Walley Subadditivity of Upper ROSE on Parallel Games**:
`upper(G + H) ≤ upper(G) + upper(H)` — exact coherent upper prevision subadditivity! -/
theorem impreciseRoseUpper_parallelAdd_le (G H : NPlayerGame n R)
    (W : ι → Equiv.Perm (Fin n) → R) (i : Fin n) :
    impreciseRoseUpper (G.parallelAdd H) W i ≤
      impreciseRoseUpper G W i + impreciseRoseUpper H W i := by
  unfold impreciseRoseUpper
  refine finMax_le_iff.mpr fun α => ?_
  rw [weightedRoseVal_parallelAdd]
  exact add_le_add (le_finMax (fun β => weightedRoseVal G (W β) i) α)
    (le_finMax (fun β => weightedRoseVal H (W β) i) α)

theorem impreciseRoseLower_lipschitz
    {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → R)
    (W : ι → Equiv.Perm (Fin n) → R) (hW : ∀ α, IsOrderDist (W α))
    {ε : R} (hε : 0 ≤ ε) (hclose : ∀ x j, |U₁ x j - U₂ x j| ≤ ε) (i : Fin n) :
    |impreciseRoseLower ⟨A, U₁⟩ W i - impreciseRoseLower ⟨A, U₂⟩ W i| ≤
      ((2 : R) ^ n * (n : R)) * ε :=
  abs_finMin_sub_le fun α =>
    weightedRoseVal_lipschitz U₁ U₂ (W α) (hW α).1 (hW α).2 hε hclose i

theorem impreciseRoseUpper_lipschitz
    {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → R)
    (W : ι → Equiv.Perm (Fin n) → R) (hW : ∀ α, IsOrderDist (W α))
    {ε : R} (hε : 0 ≤ ε) (hclose : ∀ x j, |U₁ x j - U₂ x j| ≤ ε) (i : Fin n) :
    |impreciseRoseUpper ⟨A, U₁⟩ W i - impreciseRoseUpper ⟨A, U₂⟩ W i| ≤
      ((2 : R) ^ n * (n : R)) * ε :=
  abs_finMax_sub_le fun α =>
    weightedRoseVal_lipschitz U₁ U₂ (W α) (hW α).1 (hW α).2 hε hclose i

omit [IsStrictOrderedRing R] in
theorem impreciseRose_surjective_invariance (G G' : NPlayerGame n R)
    (f : ∀ i, G'.A i → G.A i) (hsurj : ∀ i, Function.Surjective (f i))
    (hU : ∀ x i, G'.U x i = G.U (fun j => f j (x j)) i)
    (W : ι → Equiv.Perm (Fin n) → R) (i : Fin n) :
    impreciseRoseLower G' W i = impreciseRoseLower G W i ∧
    impreciseRoseUpper G' W i = impreciseRoseUpper G W i := by
  unfold impreciseRoseLower impreciseRoseUpper
  simp_rw [weightedRoseVal_surjective_invariance G G' f hsurj hU _ i]
  exact ⟨trivial, trivial⟩

theorem impreciseRose_perturb_invariance (G : NPlayerGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
    (W : ι → Equiv.Perm (Fin n) → R) (i : Fin n) :
    impreciseRoseLower (G.addPerturb D δ) W i = impreciseRoseLower G W i ∧
    impreciseRoseUpper (G.addPerturb D δ) W i = impreciseRoseUpper G W i := by
  unfold impreciseRoseLower impreciseRoseUpper
  simp_rw [weightedRoseVal_perturb_invariance G D δ hzero hnonpos _ i]
  exact ⟨trivial, trivial⟩

/-- **Harm-Independent Side-Action Proportionality for Imprecise ROSE**:
Both lower and upper credal ROSE bounds shift by at most `2 ^ n * n * posExcess i₀ δ` under any
single-player side-action `δ`, completely independent of collateral victim harm. -/
theorem impreciseRose_singlePerturb_proportional (G : NPlayerGame n R) (i₀ : Fin n) (δ : Fin n → R)
    (W : ι → Equiv.Perm (Fin n) → R) (hW : ∀ α, IsOrderDist (W α)) (k : Fin n) :
    |impreciseRoseLower (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)) W k -
      impreciseRoseLower G W k| ≤ (2 : R) ^ n * (n : R) * posExcess i₀ δ ∧
    |impreciseRoseUpper (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)) W k -
      impreciseRoseUpper G W k| ≤ (2 : R) ^ n * (n : R) * posExcess i₀ δ := by
  let δ' := Function.update δ i₀ (δ i₀ - posExcess i₀ δ)
  have hnp : IsNonProductive i₀ δ' := isNonProductive_sub_posExcess i₀ δ
  have hinv := impreciseRose_perturb_invariance G (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ')
    (fun j => ⟨.noop, fun _ => rfl⟩) (fun j d S hjS => by
      cases d with
      | noop => simp [singlePerturbDelta]
      | act h => exact hnp S (h ▸ hjS)) W k
  rw [← hinv.1, ← hinv.2]
  exact ⟨impreciseRoseLower_lipschitz _ _ W hW (posExcess_nonneg i₀ δ)
      (singlePerturb_sub_posExcess_diff_le G i₀ δ) k,
    impreciseRoseUpper_lipschitz _ _ W hW (posExcess_nonneg i₀ δ)
      (singlePerturb_sub_posExcess_diff_le G i₀ δ) k⟩

theorem impreciseRose_nullPlayer (G : NPlayerGame n R) (W : ι → Equiv.Perm (Fin n) → R)
    (i : Fin n) (hnull : ∀ x, G.U x i = 0) :
    impreciseRoseLower G W i = 0 ∧ impreciseRoseUpper G W i = 0 := by
  unfold impreciseRoseLower impreciseRoseUpper
  simp_rw [weightedRoseVal_nullPlayer G _ i hnull]
  exact ⟨finMin_const 0, finMax_const 0⟩

omit [IsStrictOrderedRing R] in
/-- **Credal Refinement (Monotonicity in Uncertainty)**:
Restricting the credal ordering set `W₁ ⊆ W₂` tightens the imprecise ROSE interval:
`lower(W₂) ≤ lower(W₁) ≤ upper(W₁) ≤ upper(W₂)`. -/
theorem impreciseRose_refine {ι₁ ι₂ : Type*} [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
    (G : NPlayerGame n R)
    (W₁ : ι₁ → Equiv.Perm (Fin n) → R) (W₂ : ι₂ → Equiv.Perm (Fin n) → R)
    (emb : ι₁ → ι₂) (hemb : ∀ α, W₁ α = W₂ (emb α)) (i : Fin n) :
    impreciseRoseLower G W₂ i ≤ impreciseRoseLower G W₁ i ∧
    impreciseRoseUpper G W₁ i ≤ impreciseRoseUpper G W₂ i := by
  unfold impreciseRoseLower impreciseRoseUpper
  constructor
  · refine le_finMin_iff.mpr fun α => ?_
    rw [hemb α]
    exact finMin_le (fun β => weightedRoseVal G (W₂ β) i) (emb α)
  · refine finMax_le_iff.mpr fun α => ?_
    rw [hemb α]
    exact le_finMax (fun β => weightedRoseVal G (W₂ β) i) (emb α)

end WalleyCoherence

/-! ### §3 Full ROSE Order Polytope & Exact 2-Player Ambiguity Width `|Λ(G)|` -/

section FullPolytope

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Dirac point-mass ordering distribution concentrated on permutation `σ ∈ S_n`. -/
def diracOrder (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) → R :=
  fun τ => if τ = σ then 1 else 0

theorem isOrderDist_diracOrder (σ : Equiv.Perm (Fin n)) :
    IsOrderDist (diracOrder (R := R) σ) := by
  constructor
  · intro τ; unfold diracOrder; split_ifs <;> norm_num
  · unfold diracOrder
    simp

omit [IsStrictOrderedRing R] in
theorem weightedRoseVal_diracOrder (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    weightedRoseVal G (diracOrder σ) i = initVal G σ (σ.symm i) := by
  unfold weightedRoseVal diracOrder
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ σ) h

/-- Lower bound across the **entire ROSE Order Polytope** `Δ(S_n)`: `min_{σ ∈ S_n} initVal G σ`. -/
def fullPolytopeLower (G : NPlayerGame n R) (i : Fin n) : R :=
  impreciseRoseLower G diracOrder i

/-- Upper bound across the **entire ROSE Order Polytope** `Δ(S_n)`: `max_{σ ∈ S_n} initVal G σ`. -/
def fullPolytopeUpper (G : NPlayerGame n R) (i : Fin n) : R :=
  impreciseRoseUpper G diracOrder i

omit [IsStrictOrderedRing R] in
theorem fullPolytopeLower_eq (G : NPlayerGame n R) (i : Fin n) :
    fullPolytopeLower G i = finMin (fun σ : Equiv.Perm (Fin n) => initVal G σ (σ.symm i)) := by
  unfold fullPolytopeLower impreciseRoseLower
  simp_rw [weightedRoseVal_diracOrder]

omit [IsStrictOrderedRing R] in
theorem fullPolytopeUpper_eq (G : NPlayerGame n R) (i : Fin n) :
    fullPolytopeUpper G i = finMax (fun σ : Equiv.Perm (Fin n) => initVal G σ (σ.symm i)) := by
  unfold fullPolytopeUpper impreciseRoseUpper
  simp_rw [weightedRoseVal_diracOrder]

/-- Standard uniform `roseVal` always lies inside the full ROSE Order Polytope interval. -/
theorem roseVal_mem_fullPolytope (G : NPlayerGame n R) (i : Fin n) :
    fullPolytopeLower G i ≤ roseVal G i ∧ roseVal G i ≤ fullPolytopeUpper G i := by
  have hfact_pos : (0 : R) < (Nat.factorial n : R) := by exact_mod_cast Nat.factorial_pos n
  let c : Equiv.Perm (Fin n) → R := fun _ => (1 : R) / (Nat.factorial n : R)
  have hc0 : ∀ σ, 0 ≤ c σ := fun _ => div_nonneg (by norm_num) hfact_pos.le
  have hc1 : ∑ σ : Equiv.Perm (Fin n), c σ = 1 := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hconv : convexOrderWeight (diracOrder (R := R)) c =
      fun _ => (1 : R) / (Nat.factorial n : R) := by
    funext τ
    unfold convexOrderWeight diracOrder
    rw [Finset.sum_eq_single τ]
    · simp [c]
    · intro σ _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ τ) h
  have hlo := impreciseRoseLower_le_convexWeight G diracOrder c hc0 hc1 i
  have hhi := convexWeight_le_impreciseRoseUpper G diracOrder c hc0 hc1 i
  rw [hconv, weightedRoseVal_uniform] at hlo hhi
  exact ⟨hlo, hhi⟩

private theorem perm_fin2_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

omit [Field R] [IsStrictOrderedRing R] in
private theorem finMin_perm2 (f : Equiv.Perm (Fin 2) → R) :
    finMin f = min (f 1) (f (Equiv.swap 0 1)) := by
  apply le_antisymm
  · exact le_min (finMin_le f 1) (finMin_le f (Equiv.swap 0 1))
  · refine le_finMin_iff.mpr fun σ => ?_
    rcases perm_fin2_cases σ with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

omit [Field R] [IsStrictOrderedRing R] in
private theorem finMax_perm2 (f : Equiv.Perm (Fin 2) → R) :
    finMax f = max (f 1) (f (Equiv.swap 0 1)) := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun σ => ?_
    rcases perm_fin2_cases σ with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_finMax f 1) (le_finMax f (Equiv.swap 0 1))

/-- Exact closed form of the full 2-player ROSE Order Polytope endpoints. -/
theorem fullPolytope_two_eq {A B : Type u} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) :
    fullPolytopeLower G.toNPlayer 0 = min (initROSE₁ G) (yieldROSE₁ G) ∧
    fullPolytopeUpper G.toNPlayer 0 = max (initROSE₁ G) (yieldROSE₁ G) ∧
    fullPolytopeLower G.toNPlayer 1 = min (yieldROSE₂ G) (initROSE₂ G) ∧
    fullPolytopeUpper G.toNPlayer 1 = max (yieldROSE₂ G) (initROSE₂ G) := by
  have h := initVal_two_eq G
  rw [fullPolytopeLower_eq, fullPolytopeUpper_eq, fullPolytopeLower_eq, fullPolytopeUpper_eq]
  rw [finMin_perm2, finMax_perm2, finMin_perm2, finMax_perm2]
  have h10 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := rfl
  have h11 : (1 : Equiv.Perm (Fin 2)).symm 1 = 1 := rfl
  have hs0 : (Equiv.swap (0 : Fin 2) 1).symm 0 = 1 := by decide
  have hs1 : (Equiv.swap (0 : Fin 2) 1).symm 1 = 0 := by decide
  simp only [h10, h11, hs0, hs1]
  exact ⟨by rw [h.1, h.2.2.2], by rw [h.1, h.2.2.2],
    by rw [h.2.1, h.2.2.1], by rw [h.2.1, h.2.2.1]⟩

/-- **Exact 2-Player Ambiguity Width Theorem (`fullPolytope_two_spread_eq_abs_commitmentPremium`)**:
Across the entire 2-player ROSE Order Polytope, both players' imprecise spread `upper - lower`
equals `|commitmentPremium G|` identically! -/
theorem fullPolytope_two_spread_eq_abs_commitmentPremium
    {A B : Type u} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) (i : Fin 2) :
    impreciseRoseSpread G.toNPlayer diracOrder i = |commitmentPremium G| := by
  have h := fullPolytope_two_eq G
  have hΛ := init_sub_yield_eq_commitmentPremium G
  unfold impreciseRoseSpread
  change fullPolytopeUpper G.toNPlayer i - fullPolytopeLower G.toNPlayer i = |commitmentPremium G|
  fin_cases i
  · change fullPolytopeUpper G.toNPlayer 0 - fullPolytopeLower G.toNPlayer 0 = _
    rw [h.2.1, h.1, ← hΛ.1]
    rcases le_total (yieldROSE₁ G) (initROSE₁ G) with hle | hle
    · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  · change fullPolytopeUpper G.toNPlayer 1 - fullPolytopeLower G.toNPlayer 1 = _
    rw [h.2.2.2, h.2.2.1, ← hΛ.2]
    rcases le_total (yieldROSE₂ G) (initROSE₂ G) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [max_eq_left hle, min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring

/-- **Sharp Collapse iff Order-Invariant**:
The 2-player ROSE Order Polytope collapses to a single sharp point iff `commitmentPremium G = 0`. -/
theorem fullPolytope_two_sharp_iff_commitmentPremium_zero
    {A B : Type u} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) (i : Fin 2) :
    fullPolytopeLower G.toNPlayer i = fullPolytopeUpper G.toNPlayer i ↔
      commitmentPremium G = 0 := by
  have hsp := fullPolytope_two_spread_eq_abs_commitmentPremium G i
  unfold impreciseRoseSpread at hsp
  change fullPolytopeUpper G.toNPlayer i - fullPolytopeLower G.toNPlayer i =
    |commitmentPremium G| at hsp
  constructor
  · intro heq
    rw [heq, sub_self] at hsp
    exact abs_eq_zero.mp hsp.symm
  · intro h0
    rw [h0, abs_zero] at hsp
    linarith

/-- **Endogenous Timing Collapses the Entire Order Polytope**:
After one round of symmetric endogenous timing (`timingMetaGame G`), both lower and upper bounds
over the full ROSE Order Polytope collapse identically onto `rose2 G`! -/
theorem fullPolytope_timingMetaGame_sharp
    {A B : Type u} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) :
    fullPolytopeLower (timingMetaGame G).toNPlayer 0 = rose2₁ G ∧
    fullPolytopeUpper (timingMetaGame G).toNPlayer 0 = rose2₁ G ∧
    fullPolytopeLower (timingMetaGame G).toNPlayer 1 = rose2₂ G ∧
    fullPolytopeUpper (timingMetaGame G).toNPlayer 1 = rose2₂ G := by
  have hsh0 := (fullPolytope_two_sharp_iff_commitmentPremium_zero (timingMetaGame G) 0).mpr
    (timingMetaGame_commitmentPremium_zero G)
  have hsh1 := (fullPolytope_two_sharp_iff_commitmentPremium_zero (timingMetaGame G) 1).mpr
    (timingMetaGame_commitmentPremium_zero G)
  have hmem0 := roseVal_mem_fullPolytope (timingMetaGame G).toNPlayer 0
  have hmem1 := roseVal_mem_fullPolytope (timingMetaGame G).toNPlayer 1
  have hr0 : roseVal (timingMetaGame G).toNPlayer 0 = rose2₁ G := by
    rw [(roseVal_two_eq_rose2 (timingMetaGame G)).1, (rose2_timingMetaGame_fixedPoint G).1]
  have hr1 : roseVal (timingMetaGame G).toNPlayer 1 = rose2₂ G := by
    rw [(roseVal_two_eq_rose2 (timingMetaGame G)).2, (rose2_timingMetaGame_fixedPoint G).2]
  rw [hr0] at hmem0
  rw [hr1] at hmem1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end FullPolytope

/-! ### §4 Causal-DAG Linear Extensions & Automorphism Symmetry -/

section CausalDAG

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Linear extensions `L(prec) ⊆ S_n` of a causal precedence relation `prec : Fin n → Fin n → Prop`:
permutations `σ` in which `prec i j` forces player `i` to commit strictly before player `j`. -/
def LinearExt (prec : Fin n → Fin n → Prop) : Type :=
  {σ : Equiv.Perm (Fin n) // ∀ i j, prec i j → (σ.symm i).val < (σ.symm j).val}

instance (prec : Fin n → Fin n → Prop) [DecidablePred (fun σ : Equiv.Perm (Fin n) =>
    ∀ i j, prec i j → (σ.symm i).val < (σ.symm j).val)] : Fintype (LinearExt prec) :=
  Subtype.fintype _

/-- Vertex distributions of the Causal-DAG ROSE polytope: Dirac masses on all linear extensions. -/
def dagWeights (prec : Fin n → Fin n → Prop) : LinearExt prec → Equiv.Perm (Fin n) → R :=
  fun σ => diracOrder σ.1

/-- Lower ROSE bound over all linear extensions of a causal DAG `prec`. -/
def dagPolytopeLower (G : NPlayerGame n R) (prec : Fin n → Fin n → Prop)
    [Fintype (LinearExt prec)] [Nonempty (LinearExt prec)] (i : Fin n) : R :=
  impreciseRoseLower G (dagWeights prec) i

/-- Upper ROSE bound over all linear extensions of a causal DAG `prec`. -/
def dagPolytopeUpper (G : NPlayerGame n R) (prec : Fin n → Fin n → Prop)
    [Fintype (LinearExt prec)] [Nonempty (LinearExt prec)] (i : Fin n) : R :=
  impreciseRoseUpper G (dagWeights prec) i

omit [IsStrictOrderedRing R] in
/-- **Causal Tightening**: Adding causal precedence edges (`prec₁ ≤ prec₂`) shrinks the set of
admissible linear extensions and monotonically tightens the imprecise ROSE interval. -/
theorem dagPolytope_tighten (G : NPlayerGame n R)
    (prec₁ prec₂ : Fin n → Fin n → Prop)
    [Fintype (LinearExt prec₁)] [Nonempty (LinearExt prec₁)]
    [Fintype (LinearExt prec₂)] [Nonempty (LinearExt prec₂)]
    (himp : ∀ i j, prec₁ i j → prec₂ i j) (i : Fin n) :
    dagPolytopeLower G prec₁ i ≤ dagPolytopeLower G prec₂ i ∧
    dagPolytopeUpper G prec₂ i ≤ dagPolytopeUpper G prec₁ i := by
  refine impreciseRose_refine G (dagWeights prec₂) (dagWeights prec₁)
    (fun σ => ⟨σ.1, fun a b hab => σ.2 a b (himp a b hab)⟩) (fun _ => rfl) i

omit [IsStrictOrderedRing R] in
/-- **Total-Order Collapse**: When a causal relation admits a unique linear extension `σ₀`, both
lower and upper DAG-ROSE bounds collapse onto `initVal G σ₀`. -/
theorem dagPolytope_unique_eq_initVal (G : NPlayerGame n R)
    (prec : Fin n → Fin n → Prop) [Fintype (LinearExt prec)] [Nonempty (LinearExt prec)]
    (σ₀ : LinearExt prec) (huniq : ∀ σ : LinearExt prec, σ = σ₀) (i : Fin n) :
    dagPolytopeLower G prec i = initVal G σ₀.1 (σ₀.1.symm i) ∧
    dagPolytopeUpper G prec i = initVal G σ₀.1 (σ₀.1.symm i) := by
  unfold dagPolytopeLower dagPolytopeUpper impreciseRoseLower impreciseRoseUpper dagWeights
  have hfn : (fun σ : LinearExt prec => weightedRoseVal G (diracOrder σ.1) i) =
      fun _ => initVal G σ₀.1 (σ₀.1.symm i) := by
    funext σ
    rw [huniq σ, weightedRoseVal_diracOrder]
  rw [hfn]
  exact ⟨finMin_const _, finMax_const _⟩

omit [IsStrictOrderedRing R] in
/-- **Per-Ordering Symmetry Conjugation**: Under a player-relabeling game symmetry `(τ, e, hU)`,
relabelling an ordering `σ` to `τ * σ` preserves every rank's initiative value identically. -/
theorem initVal_mul_symm (G : NPlayerGame n R) (τ : Equiv.Perm (Fin n))
    (e : ∀ j, G.A (τ.symm j) ≃ G.A j)
    (hU : ∀ (x : ∀ j, G.A j) (i : Fin n),
      G.U (fun j => e j (x (τ.symm j))) (τ i) = G.U x i)
    (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    initVal G (τ * σ) b = initVal G σ b := by
  let push : (∀ j, G.A j) → (∀ j, G.A j) := fun x j => e j (x (τ.symm j))
  have hpush_surj : Function.Surjective push := by
    intro y
    refine ⟨fun k => cast (congrArg G.A (τ.symm_apply_apply k)) ((e (τ k)).symm (y (τ k))),
      funext fun j => ?_⟩
    dsimp [push]
    have hcast : ∀ (m : Fin n) (hm : τ m = j),
        cast (congrArg G.A (τ.symm_apply_apply m)) ((e (τ m)).symm (y (τ m))) =
        cast (congrArg G.A (by rw [← hm, τ.symm_apply_apply])) ((e j).symm (y j)) := by
      intro m hm; subst hm; rfl
    rw [hcast (τ.symm j) (τ.apply_symm_apply j)]
    exact Equiv.apply_symm_apply (e j) (y j)
  let e_fwd : ∀ k, G.A k ≃ G.A (τ k) := fun k =>
    (Equiv.cast (congrArg G.A (τ.symm_apply_apply k).symm)).trans (e (τ k))
  have he_fwd : ∀ (x : ∀ j, G.A j) (k : Fin n) (v : G.A k),
      Function.update (push x) (τ k) (e_fwd k v) = push (Function.update x k v) := by
    intro x k v
    funext j
    by_cases hj : j = τ k
    · subst hj
      simp only [Function.update_self, push, e_fwd, Equiv.trans_apply, Equiv.cast_apply]
      congr 1
      have harg : ∀ (m : Fin n) (hm : m = k),
          cast (congrArg G.A hm.symm) v = Function.update x k v m := by
        intro m hm; subst hm; simp
      exact harg (τ.symm (τ k)) (τ.symm_apply_apply k)
    · have hne : τ.symm j ≠ k := fun h => hj (by simpa using congrArg τ h)
      simp only [Function.update_of_ne hj, push, Function.update_of_ne hne]
  have hctx : ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ j, G.A j),
      contextValAux G (τ * σ) a r hr (push x) = contextValAux G σ a r hr x := by
    intro r
    induction r with
    | zero =>
      intro hr a x
      unfold contextValAux
      let b' : Fin n := ⟨n - 1, by omega⟩
      change finMax (fun v : G.A (τ (σ b')) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update (push x) (τ (σ b')) v) (τ (σ k))) = _
      rw [← finMax_comp_surj
        (fun v : G.A (τ (σ b')) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update (push x) (τ (σ b')) v) (τ (σ k)))
        (e_fwd (σ b')).surjective]
      congr 1; funext v
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [he_fwd]
      exact hU (Function.update x (σ b') v) (σ k)
    | succ r ih =>
      intro hr a x
      unfold contextValAux
      let b' : Fin n := ⟨n - 1 - (r + 1), by omega⟩
      change finMax (fun v : G.A (τ (σ b')) =>
          contextValAux G (τ * σ) a r (by omega) (Function.update (push x) (τ (σ b')) v) -
          contextValAux G (τ * σ) (n - 1 - r) r (by omega)
            (Function.update (push x) (τ (σ b')) v)) = _
      rw [← finMax_comp_surj
        (fun v : G.A (τ (σ b')) =>
          contextValAux G (τ * σ) a r (by omega) (Function.update (push x) (τ (σ b')) v) -
          contextValAux G (τ * σ) (n - 1 - r) r (by omega)
            (Function.update (push x) (τ (σ b')) v))
        (e_fwd (σ b')).surjective]
      congr 1; funext v
      rw [he_fwd, ih (by omega) a, ih (by omega) (n - 1 - r)]
  have hpm : ∀ k : ℕ, prefixMax G (τ * σ) k = prefixMax G σ k := by
    intro k
    unfold prefixMax
    split_ifs with hk
    · rw [← finMax_comp_surj (fun x => contextVal G (τ * σ) 0 ⟨k - 1, by omega⟩ x) hpush_surj]
      congr 1; funext x
      exact hctx (n - 1 - (k - 1)) (by omega) 0 x
    · rfl
  unfold initVal
  rw [hpm (b.val + 1), hpm b.val]

omit [IsStrictOrderedRing R] in
/-- **Causal-DAG Automorphism Symmetry**:
If `τ` is simultaneously a game symmetry of `G` and an automorphism of the causal DAG `prec`, then
both the lower and upper DAG-ROSE bounds are invariant under `τ`! -/
theorem dagPolytope_aut_symm (G : NPlayerGame n R)
    (prec : Fin n → Fin n → Prop) [Fintype (LinearExt prec)] [Nonempty (LinearExt prec)]
    (τ : Equiv.Perm (Fin n))
    (e : ∀ j, G.A (τ.symm j) ≃ G.A j)
    (hU : ∀ (x : ∀ j, G.A j) (i : Fin n),
      G.U (fun j => e j (x (τ.symm j))) (τ i) = G.U x i)
    (hprec : ∀ a b, prec (τ a) (τ b) ↔ prec a b) (i : Fin n) :
    dagPolytopeLower G prec (τ i) = dagPolytopeLower G prec i ∧
    dagPolytopeUpper G prec (τ i) = dagPolytopeUpper G prec i := by
  have hsymm_mul : ∀ (p q : Equiv.Perm (Fin n)) (x : Fin n),
      (p * q).symm x = q.symm (p.symm x) := fun p q x => by
    apply (p * q).injective
    simp [Equiv.Perm.mul_apply]
  let act : LinearExt prec → LinearExt prec := fun σ =>
    ⟨τ * σ.1, fun a b hab => by
      have hab' : prec (τ.symm a) (τ.symm b) :=
        (hprec (τ.symm a) (τ.symm b)).mp (by simpa using hab)
      have h := σ.2 (τ.symm a) (τ.symm b) hab'
      rw [hsymm_mul, hsymm_mul]
      exact h⟩
  have hsurj : Function.Surjective act := by
    intro σ
    refine ⟨⟨τ.symm * σ.1, fun a b hab => by
      have hab' : prec (τ a) (τ b) := (hprec a b).mpr hab
      have h := σ.2 (τ a) (τ b) hab'
      rw [hsymm_mul, hsymm_mul]
      simpa using h⟩, ?_⟩
    apply Subtype.ext
    ext x
    simp [act, Equiv.Perm.mul_apply]
  have hval : ∀ σ : LinearExt prec,
      weightedRoseVal G (dagWeights prec (act σ)) (τ i) =
        weightedRoseVal G (dagWeights prec σ) i := by
    intro σ
    unfold dagWeights
    rw [weightedRoseVal_diracOrder, weightedRoseVal_diracOrder]
    have hsymm : (τ * σ.1).symm (τ i) = σ.1.symm i := by
      rw [hsymm_mul]
      simp
    change initVal G (τ * σ.1) ((τ * σ.1).symm (τ i)) = initVal G σ.1 (σ.1.symm i)
    rw [hsymm]
    exact initVal_mul_symm G τ e hU σ.1 (σ.1.symm i)
  unfold dagPolytopeLower dagPolytopeUpper impreciseRoseLower impreciseRoseUpper
  constructor
  · rw [← finMin_comp_surj (fun σ : LinearExt prec => weightedRoseVal G (dagWeights prec σ) (τ i))
      hsurj]
    simp_rw [hval]
  · rw [← finMax_comp_surj (fun σ : LinearExt prec => weightedRoseVal G (dagWeights prec σ) (τ i))
      hsurj]
    simp_rw [hval]

end CausalDAG

end Rati.Bargaining
