/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.ConeROSE
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Agent-Relative, Interdependent, & Self-Referential Value Cones

Extends `Rati.Values` from independent self-contained value cones to **agent-relative and
self-referential value systems**, where an agent's valuation references other agents' utilities,
other agents' incomplete preference cones, or its own/others' reciprocity states — 100% `ℝ`-free
over any linearly ordered field `R` (`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`, zero
calculus, zero real numbers).

## Core Results

1. **General `I`-Agent Interdependent Value Networks & Positive Resolvent (§1):**
   * `IsInterdepFixedPoint W V U`: `∀ i x, U i x = V i x + ∑ j, W i j * U j x`.
   * `IsStrictRowContractive W`: `∀ i, ∑ j, |W i j| < 1`.
   * `interdep_exists_unique`: for any finite agent set `I` and strictly row-contractive empathy/
     spite matrix `W`, the interdependent fixed-point system `(I - W) U = V` has a **unique**
     solution `interdepSolve W V` over any ordered field `R` (via finite-dimensional injectivity
     ↔ surjectivity, no Neumann limits required).
   * `interdep_nonneg_of_nonneg` & `interdep_mono_intrinsic`: purely algebraic `M`-matrix /
     Leontief positive-resolvent theorem (`W ≥ 0`, `∑ j, W i j < 1` ⇒ `V ≥ 0 → U ≥ 0`).
   * `interdepSolve_eq_sum_resolvent`, `resolventCoeff_nonneg`, `one_le_resolventCoeff_self`, &
     `resolventCoeff_pos_of_carePath`: exact resolvent expansion
     `U i = ∑ j, resolventCoeff W i j * V j` with `resolventCoeff W i i ≥ 1` and strictly
     positive weight `resolventCoeff W i j > 0` along every directed care path `CarePath W i j`.

2. **Self-Referential Resonance, Echo Indeterminacy, Over-Care Self-Inversion & Liar Obstruction
   (§2):**
   * `interdep_two_exact_classification`: exact 2-agent trichotomy for `U_A = V_A + w_A U_B`,
     `U_B = V_B + w_B U_A`:
     - `w_A * w_B ≠ 1`: unique solution `(V_A + w_A V_B) / (1 - w_A w_B)`.
     - `w_A * w_B = 1` (**Resonance Singularity**): solution exists iff `V_A + w_A V_B = 0`, and
       whenever it exists, every shift `(c, c / w_A)` is a solution (**total echo indeterminacy**).
   * `over_care_or_spite_inverts_intrinsic`: past `w_A * w_B > 1` (either mutual over-altruism
     `w_A, w_B > 1` OR mutual over-spite `w_A, w_B < -1`), strictly raising Alice's own intrinsic
     value `V_A` strictly **lowers** her equilibrium utility `U_A`! By contrast, asymmetric
     care-vs-spite (`w_A > 0, w_B < 0`) never resonates and never self-inverts.
   * `odd_spite_cycle_no_strict_sign_fixedPoint`: no strict binary preference profile on an odd
     cycle `Fin (2 k + 1)` can satisfy anti-reciprocity `P i ↔ ¬ P (i + 1)` (capturing direct
     self-anti-endorsement at `k = 0` and odd spite cycles for all `k ≥ 0`).

3. **Interdependent Incomplete Cones: De Re vs. Cautious-De-Dicto Care & Foreign-Value Contagion
   (§3):**
   * `interdepCone`: lifts an `I`-agent family of intrinsic cones `V i : ι i → X → R` and a cone
     of contractive care networks `W : ω → I → I → R` into each agent's De Re equilibrium cone.
   * `interdepCone_preserves_joint_pareto`: under any nonnegative contractive care-network cone,
     joint intrinsic cone Pareto dominance implies equilibrium interdependent cone dominance.
   * `deReCare_incomparable_with_cautiousCare`: exact two-way separation between De Re
     completionwise care (`deReCareCone`) and De Dicto cautious-floor care (`cautiousCareEval`)
     for any `w > 0` (hedging-unlocked cautious gain vs. non-binding completion improvement), plus
     `spite_flips_cautious_to_anti_hedging` (`w < 0` flips cautious care into polarization).
   * `foreign_value_trojan_horse_propagation`: along any positive directed care path
     `CarePath W i j`, a single unbounded foreign completion in agent `j`'s cone enters agent `i`'s
     De Re equilibrium cone with strictly positive weight `resolventCoeff W i j > 0` and overrides
     arbitrarily large intrinsic stakes `M > 0` of agent `i`.

4. **Unified Empathy–Spite Spectrum `(-∞, 1)` in Incomplete-Cone Bargaining: `ConeROSE` Immunity
   vs. `ConeNash` Altruism Exploitation & Spite Extortion (§4):**
   On `CareOutcome := Option (Fin 2)` (`none` = disagreement, `some 0` = Alice, `some 1` = Bob),
   where Alice holds an arbitrary finite nonempty empathy/spite cone `w : ι → R` with `∀ r, w r < 1`
   (covering pure spite `w < 0`, selfishness `w = 0`, altruism `0 < w < 1`, OR incomplete
   uncertainty spanning spite and altruism simultaneously):
   * `empathy_spite_coneROSE_uniquely_immune`: **`IsConeROSE`** has the **UNIQUE** solution
     `(1/2 Alice, 1/2 Bob)` across the ENTIRE spectrum `∀ r, w r < 1` — simultaneously immune to
     altruism exploitation, immune to spite extortion, and invariant to clarifying care weights!
   * `empathy_spite_coneNash_exploits_altruism_and_rewards_spite`: on the exact same game with
     disagreement `dirac none`, letting `w_min = finMin w < 1`:
     - **Moderate altruism (`0 < w_min < 1/2`)**: `IsConeNash` uniquely exploits Alice down to
       `(1 - 2 w_min) / (2 (1 - w_min)) < 1/2` (and punishes upward care clarification!).
     - **High altruism (`1/2 ≤ w_min < 1`)**: `IsConeNash` uniquely forces **100% surrender** to
       Bob (`dirac (some 1)`, Alice gets `0`!).
     - **Spite (`w_min < 0`)**: `IsConeNash` uniquely **rewards spite** with
       `(1 - 2 w_min) / (2 (1 - w_min)) > 1/2` (driving Bob to `0` as `w_min → -∞`)!

5. **Monotone Reciprocity Equilibria & Agent-Relative Context Dependence (§5):**
   * `reciprocity_least_greatest_fixedPoint`: exact finite-step Knaster–Tarski / Kleene
     convergence (in `≤ card I * L` steps) of any monotone reciprocity rule on `I → Fin (L + 1)`
     to its least (defensive) and greatest (trusting) self-consistent care equilibria, plus an
     explicit 2-agent mutual-reciprocity witness exhibiting both equilibria (`mutual_reciprocity_
     two_equilibria`).
   * `agentRelative_breaks_agentNeutral_utility`: exact separation showing that strictly
     agent-relative preferences cannot be represented by any agent-neutral utility or cone, while
     context/role-indexed cones preserve full mixture independence (`agentRelative_context_cone_
     mix_iff`).
-/

namespace Rati.Values

open Rati.Learning Rati.Math Rati.Bargaining Rati.Bridge.NormativeBargaining

/-! ### §1. General `I`-Agent Interdependent Value Networks & Positive Resolvent -/

section InterdependentNetworks

variable {I X R : Type*} [Fintype I] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `U : I → X → R` is an **interdependent value fixed point** for intrinsic values `V : I → X → R`
and empathy/spite matrix `W : I → I → R` when `U i x = V i x + ∑ j, W i j * U j x` for all
agents `i` and outcomes `x`. -/
def IsInterdepFixedPoint (W : I → I → R) (V U : I → X → R) : Prop :=
  ∀ i x, U i x = V i x + ∑ j : I, W i j * U j x

/-- Strict row-sum contractivity (`‖W‖_∞ < 1`): every agent's total absolute weight placed on all
agents' utilities (including self) is strictly less than `1`. -/
def IsStrictRowContractive (W : I → I → R) : Prop :=
  ∀ i : I, ∑ j : I, |W i j| < 1

/-- The linear operator `L_W(u)_i = u_i - ∑_j W_{ij} u_j` on `I → R`. -/
def interdepOp (W : I → I → R) : (I → R) →ₗ[R] (I → R) where
  toFun u i := u i - ∑ j : I, W i j * u j
  map_add' u v := by
    funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c u := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h : ∑ j : I, W i j * (c * u j) = c * ∑ j : I, W i j * u j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h]; ring

/-- Injectivity of `I - W` under strict row-sum contractivity (`‖W‖_∞ < 1`). -/
theorem interdepOp_injective {W : I → I → R} (hW : IsStrictRowContractive W) :
    Function.Injective (interdepOp W) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  by_cases hne : Nonempty I
  · have : Nonempty I := hne
    obtain ⟨i₀, hi₀⟩ := finMax_exists (fun i : I => |u i|)
    have hM_nonneg : 0 ≤ |u i₀| := abs_nonneg _
    have hM_zero : |u i₀| = 0 := by
      by_contra hne0
      have hM_pos : 0 < |u i₀| := lt_of_le_of_ne hM_nonneg (Ne.symm hne0)
      have hui₀ : u i₀ = ∑ j : I, W i₀ j * u j := by
        have h0 := congr_fun hu i₀
        simp only [interdepOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
        linarith
      have hle1 : |u i₀| ≤ ∑ j : I, |W i₀ j * u j| := by
        rw [hui₀]; exact Finset.abs_sum_le_sum_abs _ _
      have hle2 : ∑ j : I, |W i₀ j * u j| ≤ (∑ j : I, |W i₀ j|) * |u i₀| := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (hi₀ ▸ le_finMax (fun k : I => |u k|) j) (abs_nonneg _)
      have hlt : (∑ j : I, |W i₀ j|) * |u i₀| < 1 * |u i₀| :=
        mul_lt_mul_of_pos_right (hW i₀) hM_pos
      linarith
    funext i
    have hi_le : |u i| ≤ 0 := by
      calc |u i| ≤ finMax (fun k : I => |u k|) := le_finMax (fun k : I => |u k|) i
        _ = |u i₀| := hi₀
        _ = 0 := hM_zero
    exact abs_eq_zero.mp (le_antisymm hi_le (abs_nonneg _))
  · funext i; exact (hne ⟨i⟩).elim

/-- **Bijectivity of `I - W` over any ordered field `R` (zero limits, zero calculus):**
since `I → R` is finite-dimensional over `R`, injectivity immediately implies bijectivity. -/
theorem interdepOp_bijective {W : I → I → R} (hW : IsStrictRowContractive W) :
    Function.Bijective (interdepOp W) :=
  ⟨interdepOp_injective hW, LinearMap.injective_iff_surjective.mp (interdepOp_injective hW)⟩

/-- **Unique Equilibrium Solver** for a single outcome vector `v : I → R`:
`interdepSolve W hW v` is the unique `u : I → R` satisfying `u i = v i + ∑ j, W i j * u j`. -/
noncomputable def interdepSolve (W : I → I → R) (hW : IsStrictRowContractive W) (v : I → R) :
    I → R :=
  Classical.choose ((interdepOp_bijective hW).2 v)

theorem interdepSolve_spec {W : I → I → R} (hW : IsStrictRowContractive W) (v : I → R) :
    interdepOp W (interdepSolve W hW v) = v :=
  Classical.choose_spec ((interdepOp_bijective hW).2 v)

theorem interdepSolve_eq {W : I → I → R} (hW : IsStrictRowContractive W) (v : I → R) (i : I) :
    interdepSolve W hW v i = v i + ∑ j : I, W i j * interdepSolve W hW v j := by
  have h := congr_fun (interdepSolve_spec hW v) i
  simp only [interdepOp, LinearMap.coe_mk, AddHom.coe_mk] at h
  linarith

theorem interdepSolve_unique {W : I → I → R} (hW : IsStrictRowContractive W) {v u : I → R}
    (hu : ∀ i, u i = v i + ∑ j : I, W i j * u j) :
    u = interdepSolve W hW v := by
  apply interdepOp_injective hW
  rw [interdepSolve_spec hW v]
  funext i
  simp only [interdepOp, LinearMap.coe_mk, AddHom.coe_mk]
  linarith [hu i]

theorem interdepSolve_add {W : I → I → R} (hW : IsStrictRowContractive W) (v₁ v₂ : I → R) :
    interdepSolve W hW (v₁ + v₂) = interdepSolve W hW v₁ + interdepSolve W hW v₂ := by
  symm
  apply interdepSolve_unique hW
  intro i
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  linarith [interdepSolve_eq hW v₁ i, interdepSolve_eq hW v₂ i]

theorem interdepSolve_smul {W : I → I → R} (hW : IsStrictRowContractive W) (c : R) (v : I → R) :
    interdepSolve W hW (c • v) = c • interdepSolve W hW v := by
  symm
  apply interdepSolve_unique hW
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  have h : ∑ j : I, W i j * (c * interdepSolve W hW v j) =
      c * ∑ j : I, W i j * interdepSolve W hW v j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [h, interdepSolve_eq hW v i]; ring

/-- **Existence & Uniqueness of Interdependent Value Fixed Points (`I`-Agent, Polymorphic):**
for any finite agent set `I`, arbitrary outcome space `X`, arbitrary ordered field `R`, and
strictly row-contractive empathy/spite matrix `W`, there exists a **unique** `U : I → X → R`
satisfying `U i x = V i x + ∑ j, W i j * U j x`. -/
theorem interdep_exists_unique {W : I → I → R} (hW : IsStrictRowContractive W)
    (V : I → X → R) :
    ∃! U : I → X → R, IsInterdepFixedPoint W V U := by
  refine ⟨fun i x => interdepSolve W hW (fun j => V j x) i,
    fun i x => interdepSolve_eq hW (fun j => V j x) i, ?_⟩
  intro U' hU'
  funext i x
  have h := interdepSolve_unique hW (v := fun j => V j x) (u := fun j => U' j x)
    (fun j => hU' j x)
  exact congr_fun h i

/-- **Algebraic `M`-Matrix / Leontief Positive-Resolvent Theorem (`ℝ`-free):**
if empathy weights are nonnegative (`W i j ≥ 0`) and strictly substochastic (`∑_j W i j < 1`),
then nonnegative intrinsic values (`V ≥ 0`) force nonnegative equilibrium values (`U ≥ 0`). -/
theorem interdep_nonneg_of_nonneg {W : I → I → R}
    (hnn : ∀ i j, 0 ≤ W i j) (hsub : ∀ i, ∑ j : I, W i j < 1)
    {v u : I → R} (hv : ∀ i, 0 ≤ v i)
    (hu : ∀ i, u i = v i + ∑ j : I, W i j * u j) :
    ∀ i, 0 ≤ u i := by
  intro i
  have : Nonempty I := ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := finMin_exists u
  have hi₀_nn : 0 ≤ u i₀ := by
    by_contra hlt
    have hneg : u i₀ < 0 := lt_of_not_ge hlt
    have hsum_ge : (∑ j : I, W i₀ j) * u i₀ ≤ ∑ j : I, W i₀ j * u j := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (hi₀ ▸ finMin_le u j) (hnn i₀ j)
    have hlt_mul : u i₀ < (∑ j : I, W i₀ j) * u i₀ := by
      have hpos : 0 < (1 - ∑ j : I, W i₀ j) * (-u i₀) :=
        mul_pos (sub_pos.mpr (hsub i₀)) (neg_pos.mpr hneg)
      linarith
    linarith [hu i₀, hv i₀]
  exact le_trans hi₀_nn (hi₀ ▸ finMin_le u i)

/-- **Monotonicity in Intrinsic Values under Nonnegative Care Networks:**
raising any agent's intrinsic value weakly raises every agent's equilibrium utility. -/
theorem interdep_mono_intrinsic {W : I → I → R}
    (hnn : ∀ i j, 0 ≤ W i j) (hsub : ∀ i, ∑ j : I, W i j < 1)
    {v₁ v₂ u₁ u₂ : I → R} (hv : ∀ i, v₁ i ≤ v₂ i)
    (hu₁ : ∀ i, u₁ i = v₁ i + ∑ j : I, W i j * u₁ j)
    (hu₂ : ∀ i, u₂ i = v₂ i + ∑ j : I, W i j * u₂ j) :
    ∀ i, u₁ i ≤ u₂ i := by
  have hdiff : ∀ i, 0 ≤ u₂ i - u₁ i :=
    interdep_nonneg_of_nonneg hnn hsub (v := fun i => v₂ i - v₁ i) (u := fun i => u₂ i - u₁ i)
      (fun i => sub_nonneg.mpr (hv i))
      (fun i => by
        simp only [mul_sub, Finset.sum_sub_distrib]
        linarith [hu₁ i, hu₂ i])
  intro i; linarith [hdiff i]

/-- **Explicit Resolvent Matrix Entry `((I - W)⁻¹)_{ij}`:**
the equilibrium weight placed by agent `i` on agent `j`'s intrinsic utility. -/
noncomputable def resolventCoeff [DecidableEq I] (W : I → I → R)
    (hW : IsStrictRowContractive W) (i j : I) : R :=
  interdepSolve W hW (fun k => if k = j then 1 else 0) i

/-- **Exact Resolvent Expansion Theorem:**
every agent `i`'s equilibrium utility is an exact linear combination of all agents' intrinsic
utilities with weights `resolventCoeff W hW i j`. -/
theorem interdepSolve_eq_sum_resolvent [DecidableEq I] {W : I → I → R}
    (hW : IsStrictRowContractive W) (v : I → R) (i : I) :
    interdepSolve W hW v i = ∑ j : I, resolventCoeff W hW i j * v j := by
  have hu : (fun k => ∑ j : I, resolventCoeff W hW k j * v j) = interdepSolve W hW v := by
    apply interdepSolve_unique hW
    intro k
    have hstep : ∀ j : I, resolventCoeff W hW k j =
        (if k = j then 1 else 0) + ∑ l : I, W k l * resolventCoeff W hW l j :=
      fun j => interdepSolve_eq hW (fun m => if m = j then 1 else 0) k
    calc ∑ j : I, resolventCoeff W hW k j * v j
        = ∑ j : I, ((if k = j then 1 else 0) + ∑ l : I, W k l * resolventCoeff W hW l j) * v j :=
            Finset.sum_congr rfl fun j _ => by rw [hstep j]
      _ = (∑ j : I, (if k = j then 1 else 0) * v j) +
            ∑ j : I, (∑ l : I, W k l * resolventCoeff W hW l j) * v j := by
            simp only [add_mul, Finset.sum_add_distrib]
      _ = v k + ∑ l : I, W k l * ∑ j : I, resolventCoeff W hW l j * v j := by
            congr 1
            · rw [Finset.sum_eq_single k]
              · simp
              · intro j _ hjk; simp [Ne.symm hjk]
              · intro hk; exact (hk (Finset.mem_univ k)).elim
            · simp only [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
  exact (congr_fun hu i).symm

/-- Nonnegative contractive care weights satisfy `IsStrictRowContractive`. -/
lemma isStrictRowContractive_of_nonneg {W : I → I → R}
    (hnn : ∀ i j, 0 ≤ W i j) (hsub : ∀ i, ∑ j : I, W i j < 1) :
    IsStrictRowContractive W := fun i => by
  have heq : ∑ j : I, |W i j| = ∑ j : I, W i j :=
    Finset.sum_congr rfl fun j _ => abs_of_nonneg (hnn i j)
  rw [heq]; exact hsub i

/-- Every resolvent entry `((I - W)⁻¹)_{ij}` is nonnegative under nonnegative contractive care. -/
theorem resolventCoeff_nonneg [DecidableEq I] {W : I → I → R}
    (hnn : ∀ i j, 0 ≤ W i j) (hsub : ∀ i, ∑ j : I, W i j < 1) (i j : I) :
    0 ≤ resolventCoeff W (isStrictRowContractive_of_nonneg hnn hsub) i j :=
  interdep_nonneg_of_nonneg hnn hsub
    (fun k => by split_ifs <;> norm_num)
    (fun k => interdepSolve_eq (isStrictRowContractive_of_nonneg hnn hsub) _ k) i

/-- Every agent's self-resolvent weight satisfies `1 ≤ ((I - W)⁻¹)_{ii}` (care feedback never
reduces an agent's own intrinsic weight below `1`). -/
theorem one_le_resolventCoeff_self [DecidableEq I] {W : I → I → R}
    (hnn : ∀ i j, 0 ≤ W i j) (hsub : ∀ i, ∑ j : I, W i j < 1) (i : I) :
    1 ≤ resolventCoeff W (isStrictRowContractive_of_nonneg hnn hsub) i i := by
  have hW := isStrictRowContractive_of_nonneg hnn hsub
  have heq := interdepSolve_eq hW (fun k => if k = i then (1 : R) else 0) i
  simp only [↓reduceIte] at heq
  have hsum_nn : 0 ≤ ∑ j : I, W i j * resolventCoeff W hW j i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (resolventCoeff_nonneg hnn hsub j i)
  unfold resolventCoeff at hsum_nn ⊢
  linarith

/-- Directed positive-weight care reachability: `CarePath W i j` holds iff there is a directed
path `i = p_0 → p_1 → ... → p_k = j` along strictly positive empathy links `W p_t p_{t+1} > 0`. -/
def CarePath (W : I → I → R) (i j : I) : Prop :=
  Relation.ReflTransGen (fun a b => 0 < W a b) i j

/-- **Strict Care-Path Propagation Theorem:**
whenever there is a directed positive-weight care path from agent `i` to agent `j`, agent `j`'s
intrinsic utility enters agent `i`'s equilibrium utility with **strictly positive** resolvent
weight `resolventCoeff W hW i j > 0`! -/
theorem resolventCoeff_pos_of_carePath [DecidableEq I] {W : I → I → R}
    (hnn : ∀ i j, 0 ≤ W i j) (hsub : ∀ i, ∑ j : I, W i j < 1)
    {i j : I} (hpath : CarePath W i j) :
    0 < resolventCoeff W (isStrictRowContractive_of_nonneg hnn hsub) i j := by
  have hW := isStrictRowContractive_of_nonneg hnn hsub
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact lt_of_lt_of_le zero_lt_one (one_le_resolventCoeff_self hnn hsub j)
  | @head a b hab _ ih =>
    have heq : resolventCoeff W hW a j =
        (if a = j then (1 : R) else 0) + ∑ k : I, W a k * resolventCoeff W hW k j :=
      interdepSolve_eq hW (fun m => if m = j then 1 else 0) a
    have h0 : 0 ≤ (if a = j then (1 : R) else 0) := by split_ifs <;> norm_num
    have hterm : W a b * resolventCoeff W hW b j ≤
        ∑ k : I, W a k * resolventCoeff W hW k j :=
      Finset.single_le_sum (f := fun k => W a k * resolventCoeff W hW k j)
        (fun k _ => mul_nonneg (hnn a k) (resolventCoeff_nonneg hnn hsub k j))
        (Finset.mem_univ b)
    have hpos : 0 < W a b * resolventCoeff W hW b j := mul_pos hab ih
    linarith

end InterdependentNetworks

/-! ### §2. Self-Referential Resonance, Echo Indeterminacy, Over-Care Self-Inversion & Paradox -/

section SelfRefPathologies

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Exact 2-Agent Interdependence Classification (Unique Solution vs. Resonance Singularity &
Echo Indeterminacy):**
For two agents `U_A = V_A + w_A * U_B`, `U_B = V_B + w_B * U_A`:
1. Whenever `w_A * w_B ≠ 1`, there is a **unique** fixed point
   `(U_A, U_B) = ((V_A + w_A V_B) / (1 - w_A w_B), (V_B + w_B V_A) / (1 - w_A w_B))`.
2. At the **Resonance Singularity (`w_A * w_B = 1`)**:
   - A fixed point exists **iff** `V_A + w_A * V_B = 0`.
   - Whenever `V_A + w_A * V_B = 0`, EVERY shift `(U_A + c, U_B + w_B * c)` (for arbitrary `c : R`)
     is also a fixed point (**complete echo-chamber indeterminacy**)! -/
theorem interdep_two_exact_classification (wA wB vA vB : R) :
    (wA * wB ≠ 1 →
      (∃! p : R × R, p.1 = vA + wA * p.2 ∧ p.2 = vB + wB * p.1) ∧
      ∀ uA uB : R, uA = vA + wA * uB → uB = vB + wB * uA →
        uA = (vA + wA * vB) / (1 - wA * wB) ∧ uB = (vB + wB * vA) / (1 - wA * wB)) ∧
    (wA * wB = 1 →
      ((∃ uA uB : R, uA = vA + wA * uB ∧ uB = vB + wB * uA) ↔ vA + wA * vB = 0) ∧
      (∀ uA uB c : R, uA = vA + wA * uB → uB = vB + wB * uA →
        (uA + c) = vA + wA * (uB + wB * c) ∧ (uB + wB * c) = vB + wB * (uA + c))) := by
  constructor
  · intro hne
    have hd : 1 - wA * wB ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hsol1 : (vA + wA * vB) / (1 - wA * wB) =
        vA + wA * ((vB + wB * vA) / (1 - wA * wB)) := by
      rw [div_eq_iff hd, add_mul, mul_div_assoc', div_mul_cancel₀ _ hd]; ring
    have hsol2 : (vB + wB * vA) / (1 - wA * wB) =
        vB + wB * ((vA + wA * vB) / (1 - wA * wB)) := by
      rw [div_eq_iff hd, add_mul, mul_div_assoc', div_mul_cancel₀ _ hd]; ring
    have huniq : ∀ uA uB : R, uA = vA + wA * uB → uB = vB + wB * uA →
        uA = (vA + wA * vB) / (1 - wA * wB) ∧ uB = (vB + wB * vA) / (1 - wA * wB) := by
      intro uA uB h1 h2
      constructor
      · rw [eq_div_iff hd]; linear_combination h1 + wA * h2
      · rw [eq_div_iff hd]; linear_combination h2 + wB * h1
    refine ⟨⟨((vA + wA * vB) / (1 - wA * wB), (vB + wB * vA) / (1 - wA * wB)),
      ⟨hsol1, hsol2⟩, ?_⟩, huniq⟩
    rintro ⟨uA, uB⟩ ⟨h1, h2⟩
    obtain ⟨rfl, rfl⟩ := huniq uA uB h1 h2
    rfl
  · intro hres
    constructor
    · constructor
      · rintro ⟨uA, uB, h1, h2⟩
        have hlin : (1 - wA * wB) * uA = vA + wA * vB := by linear_combination h1 + wA * h2
        rw [hres, sub_self, zero_mul] at hlin
        exact hlin.symm
      · intro hsum
        refine ⟨vA, 0, ?_, ?_⟩
        · linarith
        · have hwA_ne : wA ≠ 0 := fun h0 => by rw [h0, zero_mul] at hres; norm_num at hres
          have : wA * (vB + wB * vA) = 0 := by
            calc wA * (vB + wB * vA) = wA * vB + (wA * wB) * vA := by ring
              _ = vA + wA * vB := by rw [hres]; ring
              _ = 0 := hsum
          have hv : vB + wB * vA = 0 := (mul_eq_zero.mp this).resolve_left hwA_ne
          linarith
    · intro uA uB c h1 h2
      constructor
      · calc uA + c = vA + wA * uB + (wA * wB) * c := by rw [h1, hres, one_mul]
          _ = vA + wA * (uB + wB * c) := by ring
      · calc uB + wB * c = vB + wB * uA + wB * c := by rw [h2]
          _ = vB + wB * (uA + c) := by ring

/-- **Over-Altruism & Over-Spite Self-Inversion vs. Asymmetric Care–Spite Stability:**
1. Whenever `wA * wB > 1` (either **mutual over-altruism** `wA > 1, wB > 1` OR **mutual over-spite**
   `wA < -1, wB < -1`), the unique equilibrium fixed point **strictly inverts** Alice's own
   intrinsic preferences: strictly raising `vA < vA'` strictly **lowers** her equilibrium utility
   `uA' < uA`!
2. By contrast, whenever Alice cares positively (`wA > 0`) and Bob is spiteful (`wB < 0`),
   `1 - wA * wB > 1` unconditionally: the fixed point ALWAYS exists uniquely and preserves Alice's
   intrinsic ordering (`vA < vA' → uA < uA'`), damped by `0 < 1 / (1 - wA * wB) < 1`. -/
theorem over_care_or_spite_inverts_intrinsic (wA wB vA vA' vB : R) (hv : vA < vA') :
    (1 < wA * wB →
      (vA' + wA * vB) / (1 - wA * wB) < (vA + wA * vB) / (1 - wA * wB)) ∧
    (0 < wA → wB < 0 →
      (vA + wA * vB) / (1 - wA * wB) < (vA' + wA * vB) / (1 - wA * wB) ∧
      (vA' + wA * vB) / (1 - wA * wB) - (vA + wA * vB) / (1 - wA * wB) < vA' - vA) := by
  constructor
  · intro hgt
    have hneg : 1 - wA * wB < 0 := sub_neg.mpr hgt
    have hpos_neg : 0 < -(1 - wA * wB) := neg_pos.mpr hneg
    have hrew : ∀ x : R, x / (1 - wA * wB) = (-x) / (-(1 - wA * wB)) := fun x => by
      rw [neg_div_neg_eq]
    rw [hrew, hrew]
    exact div_lt_div_of_pos_right (by linarith) hpos_neg
  · intro hwA hwB
    have hprod_neg : wA * wB < 0 := mul_neg_of_pos_of_neg hwA hwB
    have hden_gt1 : 1 < 1 - wA * wB := by linarith
    have hden_pos : 0 < 1 - wA * wB := by linarith
    refine ⟨div_lt_div_of_pos_right (by linarith) hden_pos, ?_⟩
    have hdiff : (vA' + wA * vB) / (1 - wA * wB) - (vA + wA * vB) / (1 - wA * wB) =
        (vA' - vA) / (1 - wA * wB) := by ring
    rw [hdiff, div_lt_iff₀ hden_pos]
    have hpos : 0 < vA' - vA := sub_pos.mpr hv
    nlinarith

/-- **Odd Anti-Reciprocity / Self-Anti-Endorsement Liar Obstruction:**
On any odd cycle of `2 k + 1` agents (`k = 0` = a single self-anti-endorsing agent `P 0 ↔ ¬ P 0`;
`k ≥ 1` = an odd spite/anti-reciprocity cycle), NO Boolean preference profile `P : Fin (2 k + 1) →
Prop` can satisfy `∀ i, P i ↔ ¬ P ⟨(i.1 + 1) % (2 k + 1), ...⟩`! -/
theorem odd_spite_cycle_no_strict_sign_fixedPoint (k : ℕ) :
    ¬ ∃ P : Fin (2 * k + 1) → Prop,
        ∀ i : Fin (2 * k + 1), P i ↔ ¬ P ⟨(i.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
  rintro ⟨P, hP⟩
  have hstep : ∀ m : ℕ, m ≤ 2 * k + 1 →
      (Even m → (P ⟨0, by omega⟩ ↔ P ⟨m % (2 * k + 1), Nat.mod_lt _ (by omega)⟩)) ∧
      (Odd m → (P ⟨0, by omega⟩ ↔ ¬ P ⟨m % (2 * k + 1), Nat.mod_lt _ (by omega)⟩)) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨fun _ => Iff.rfl, fun hodd => by rcases hodd with ⟨r, hr⟩; omega⟩
    | succ m ih =>
      obtain ⟨ihe, iho⟩ := ih (by omega)
      have hmod : ((m % (2 * k + 1)) + 1) % (2 * k + 1) = (m + 1) % (2 * k + 1) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hnext : P ⟨m % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ ↔
          ¬ P ⟨(m + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
        have h := hP ⟨m % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
        simpa only [hmod] using h
      constructor
      · intro heven
        have hodd : Odd m := by rcases heven with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        have h1 := iho hodd
        constructor
        · intro h0
          by_contra hnp
          exact (h1.mp h0) (hnext.mpr hnp)
        · intro hp
          exact h1.mpr (fun hm => hnext.mp hm hp)
      · intro hodd
        have heven : Even m := by rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
        exact (ihe heven).trans hnext
  have hodd_n : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hcontra := (hstep (2 * k + 1) le_rfl).2 hodd_n
  simp only [Nat.mod_self] at hcontra
  exact iff_not_self hcontra

end SelfRefPathologies

/-! ### §3. Interdependent Incomplete Cones: De Re vs. Cautious Care & Foreign-Value Contagion -/

section InterdependentCones

variable {I X R : Type*} [Fintype I] [Fintype X]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **De Re Interdependent Value Cone (`interdepCone`):**
Given an `I`-agent family of intrinsic cones `V i : ι i → X → R` and a cone of strictly
row-contractive care/empathy networks `W : ω → I → I → R`, agent `i`'s **De Re equilibrium cone**
evaluates every joint completion profile `(w, κ) : ω × (∀ j, ι j)` at the unique interdependent
fixed point `interdepSolve (W w) (hW w) (fun j => V j (κ j) x) i`. -/
noncomputable def interdepCone {ι : I → Type*} {ω : Type*}
    (W : ω → I → I → R) (hW : ∀ w, IsStrictRowContractive (W w))
    (V : ∀ i : I, ι i → X → R) (i : I) :
    (ω × (∀ j : I, ι j)) → X → R :=
  fun ⟨w, κ⟩ x => interdepSolve (W w) (hW w) (fun j => V j (κ j) x) i

/-- **Exact Expected-Utility Commutation with Interdependent Fixed Points:**
for any lottery `p : ProbDist X R` and contractive network `W`, taking expectation commutes
identically with solving `(I - W) U = V`! -/
theorem expect_interdepSolve {W : I → I → R} (hW : IsStrictRowContractive W)
    (V : I → X → R) (p : ProbDist X R) (i : I) :
    p.expect (fun x => interdepSolve W hW (fun j => V j x) i) =
      interdepSolve W hW (fun j => p.expect (V j)) i := by
  have hu : (fun k => p.expect (fun x => interdepSolve W hW (fun j => V j x) k)) =
      interdepSolve W hW (fun j => p.expect (V j)) := by
    apply interdepSolve_unique hW
    intro k
    have hpt : ∀ x, interdepSolve W hW (fun j => V j x) k =
        V k x + ∑ j : I, W k j * interdepSolve W hW (fun l => V l x) j :=
      fun x => interdepSolve_eq hW (fun j => V j x) k
    rw [p.expect_congr hpt, p.expect_add]
    congr 1
    simp only [ProbDist.expect, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun x _ => by ring
  exact congr_fun hu i

/-- **Equilibrium Pareto Preservation Across Nonnegative Contractive Care-Network Cones:**
if `q` jointly Pareto-dominates `p` across all agents' **intrinsic** cones `V j`, then `q`
automatically jointly Pareto-dominates `p` across all agents' **De Re equilibrium interdependent
cones** `interdepCone W hW V i`, even when empathy weights `W w` are themselves uncertain! -/
theorem interdepCone_preserves_joint_pareto {ι : I → Type*} {ω : Type*}
    (W : ω → I → I → R)
    (hnn : ∀ w i j, 0 ≤ W w i j) (hsub : ∀ w i, ∑ j : I, W w i j < 1)
    (V : ∀ i : I, ι i → X → R) (p q : ProbDist X R)
    (hpar : jointConeLe (fun i => Set.range (V i)) p q) :
    jointConeLe
      (fun i => Set.range (interdepCone W (fun w => isStrictRowContractive_of_nonneg
        (hnn w) (hsub w)) V i)) p q := by
  intro i u hu
  rcases hu with ⟨⟨w, κ⟩, rfl⟩
  have hWw := isStrictRowContractive_of_nonneg (hnn w) (hsub w)
  change p.expect (fun x => interdepSolve (W w) hWw (fun j => V j (κ j) x) i) ≤
    q.expect (fun x => interdepSolve (W w) hWw (fun j => V j (κ j) x) i)
  rw [expect_interdepSolve hWw, expect_interdepSolve hWw]
  exact interdep_mono_intrinsic (hnn w) (hsub w)
    (fun j => hpar j (V j (κ j)) ⟨κ j, rfl⟩)
    (fun j => interdepSolve_eq hWw _ j)
    (fun j => interdepSolve_eq hWw _ j) i

/-- **Completion- & Network-Cloning Invariance of `interdepCone`:**
cloning completions in any agent's intrinsic cone OR cloning care networks leaves every agent's
De Re interdependent cone preference identically invariant. -/
theorem interdepCone_clone_inv {ι ι' : I → Type*} {ω ω' : Type*}
    (W : ω → I → I → R) (hW : ∀ w, IsStrictRowContractive (W w))
    (V : ∀ i : I, ι i → X → R)
    (g : ω' → ω) (hg : Function.Surjective g)
    (f : ∀ i : I, ι' i → ι i) (hf : ∀ i, Function.Surjective (f i))
    (i : I) (p q : ProbDist X R) :
    coneLe (Set.range (interdepCone (W ∘ g) (fun w' => hW (g w')) (fun j k' => V j (f j k')) i))
      p q ↔
    coneLe (Set.range (interdepCone W hW V i)) p q := by
  let F : (ω' × (∀ j : I, ι' j)) → (ω × (∀ j : I, ι j)) :=
    fun ⟨w', κ'⟩ => ⟨g w', fun j => f j (κ' j)⟩
  have hF_surj : Function.Surjective F := fun ⟨w, κ⟩ => by
    obtain ⟨w', rfl⟩ := hg w
    choose κ' hκ' using fun j => hf j (κ j)
    exact ⟨⟨w', κ'⟩, Prod.ext rfl (funext hκ')⟩
  exact coneLe_reindex_surj (interdepCone W hW V i) F hF_surj p q

/-- **One-Way De Re Care Cone (`deReCareCone`):**
Alice has intrinsic utility `vA : X → R` and cares at weight `w : R` about Bob's unresolved cone
`VB : ιB → X → R` completion-by-completion (`vA + w * VB k`). -/
def deReCareCone {ιB : Type*} (vA : X → R) (VB : ιB → X → R) (w : R) : ιB → X → R :=
  fun k x => vA x + w * VB k x

/-- **One-Way De Dicto Cautious-Floor Care Evaluation (`cautiousCareEval`):**
Alice evaluates a lottery `p` by her own expected utility plus `w` times Bob's **guaranteed
cautious floor** `finMin (fun k => p.expect (VB k))`. -/
def cautiousCareEval {ιB : Type*} [Fintype ιB] [Nonempty ιB]
    (vA : X → R) (VB : ιB → X → R) (w : R) (p : ProbDist X R) : R :=
  p.expect vA + w * finMin (fun k => p.expect (VB k))

/-- **Exact Two-Way Separation Between De Re Completionwise Care & De Dicto Cautious Care:**
For **every** positive care weight `w > 0`:
1. **Hedging-Unlocked Cautious Gain:** there exist lotteries `p, q` where `cautiousCareEval`
   **strictly prefers `q` over `p`** (because mixing hedges Bob's incompatible completions), yet
   `deReCareCone` unanimity **refuses to rank `q` above `p`** (one completion of Bob drops)!
2. **Non-Binding Completion Gain:** there exist lotteries `p, q` where `deReCareCone` unanimity
   **strictly prefers `q` over `p`** (improving a non-binding completion of Bob without hurting
   the minimum), yet `cautiousCareEval` is **completely indifferent** (`eval p = eval q`)! -/
theorem deReCare_incomparable_with_cautiousCare {w : R} (hw : 0 < w) :
    (∃ (vA : Fin 2 → R) (VB : Fin 2 → Fin 2 → R) (p q : ProbDist (Fin 2) R),
      cautiousCareEval vA VB w p < cautiousCareEval vA VB w q ∧
      ¬ coneLe (Set.range (deReCareCone vA VB w)) p q) ∧
    (∃ (vA : Fin 2 → R) (VB : Fin 2 → Fin 2 → R) (p q : ProbDist (Fin 2) R),
      StrictPref (coneLe (Set.range (deReCareCone vA VB w))) p q ∧
      cautiousCareEval vA VB w p = cautiousCareEval vA VB w q) := by
  constructor
  · -- Witness 1: `vA = 0`, `VB 0 = (1, 0)`, `VB 1 = (0, 1)`; `p = dirac 0`, `q = 50/50 mix`
    let vA : Fin 2 → R := fun _ => 0
    let VB : Fin 2 → Fin 2 → R := fun k x => if x = k then 1 else 0
    let p : ProbDist (Fin 2) R := ProbDist.dirac 0
    let q : ProbDist (Fin 2) R :=
      ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num) (ProbDist.dirac 0) (ProbDist.dirac 1)
    have hp0 : p.expect (VB 0) = 1 := by simp [p, VB]
    have hp1 : p.expect (VB 1) = 0 := by simp [p, VB]
    have hq0 : q.expect (VB 0) = 1 / 2 := by
      rw [expect_mix, expect_dirac, expect_dirac]; simp [VB]; norm_num
    have hq1 : q.expect (VB 1) = 1 / 2 := by
      rw [expect_mix, expect_dirac, expect_dirac]; simp [VB]
    have hmin_p : finMin (fun k : Fin 2 => p.expect (VB k)) = 0 := by
      apply le_antisymm
      · exact (finMin_le _ 1).trans (by rw [hp1])
      · rw [le_finMin_iff]; intro k; fin_cases k <;> simp [hp0, hp1]
    have hmin_q : finMin (fun k : Fin 2 => q.expect (VB k)) = 1 / 2 := by
      apply le_antisymm
      · exact (finMin_le _ 0).trans (by rw [hq0])
      · rw [le_finMin_iff]; intro k; fin_cases k <;> simp [hq0, hq1]
    refine ⟨vA, VB, p, q, ?_, ?_⟩
    · unfold cautiousCareEval
      have hpA : p.expect vA = 0 := p.expect_const 0
      have hqA : q.expect vA = 0 := q.expect_const 0
      rw [hpA, hqA, hmin_p, hmin_q]; linarith
    · intro hle
      have h0 := hle (deReCareCone vA VB w 0) ⟨0, rfl⟩
      have hpe : p.expect (deReCareCone vA VB w 0) = w := by
        simp [deReCareCone, vA, p, VB]
      have hqe : q.expect (deReCareCone vA VB w 0) = w / 2 := by
        rw [expect_mix, expect_dirac, expect_dirac]
        simp only [deReCareCone, vA, VB, ↓reduceIte, Fin.reduceEq, zero_add, mul_one, mul_zero]
        ring
      rw [hpe, hqe] at h0; linarith
  · -- Witness 2: `vA = 0`, `VB 0 = (0, 0)` (always binding min `0`), `VB 1 = (0, 1)`;
    -- `p = dirac 0`, `q = dirac 1`
    let vA : Fin 2 → R := fun _ => 0
    let VB : Fin 2 → Fin 2 → R := fun k x => if k = 1 ∧ x = 1 then 1 else 0
    let p : ProbDist (Fin 2) R := ProbDist.dirac 0
    let q : ProbDist (Fin 2) R := ProbDist.dirac 1
    have hp0 : p.expect (VB 0) = 0 := by simp [p, VB]
    have hp1 : p.expect (VB 1) = 0 := by simp [p, VB]
    have hq0 : q.expect (VB 0) = 0 := by simp [q, VB]
    have hq1 : q.expect (VB 1) = 1 := by simp [q, VB]
    have hmin_p : finMin (fun k : Fin 2 => p.expect (VB k)) = 0 := by
      apply le_antisymm
      · exact (finMin_le _ 0).trans (by rw [hp0])
      · rw [le_finMin_iff]; intro k; fin_cases k <;> simp [hp0, hp1]
    have hmin_q : finMin (fun k : Fin 2 => q.expect (VB k)) = 0 := by
      apply le_antisymm
      · exact (finMin_le _ 0).trans (by rw [hq0])
      · rw [le_finMin_iff]; intro k; fin_cases k <;> simp [hq0, hq1]
    refine ⟨vA, VB, p, q, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨k, rfl⟩
      fin_cases k
      · simp [deReCareCone, vA, VB, p, q]
      · simp [deReCareCone, vA, VB, p, q, hw.le]
    · intro hqp
      have h1 := hqp (deReCareCone vA VB w 1) ⟨1, rfl⟩
      simp [deReCareCone, vA, VB, p, q] at h1
      linarith
    · unfold cautiousCareEval
      rw [p.expect_const 0, q.expect_const 0, hmin_p, hmin_q]

/-- **Spite Flips Cautious-Floor Care into Anti-Hedging Polarization:**
under negative empathy `w < 0`, `cautiousCareEval` strictly prefers a polarized outcome (`dirac 0`)
over a 50/50 hedge across Bob's incompatible completions (because polarization crushes Bob's
minimum!). -/
theorem spite_flips_cautious_to_anti_hedging {w : R} (hw : w < 0) :
    ∃ (vA : Fin 2 → R) (VB : Fin 2 → Fin 2 → R) (p_pol p_hedge : ProbDist (Fin 2) R),
      cautiousCareEval vA VB w p_hedge < cautiousCareEval vA VB w p_pol := by
  let vA : Fin 2 → R := fun _ => 0
  let VB : Fin 2 → Fin 2 → R := fun k x => if x = k then 1 else 0
  let p_pol : ProbDist (Fin 2) R := ProbDist.dirac 0
  let p_hedge : ProbDist (Fin 2) R :=
    ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num) (ProbDist.dirac 0) (ProbDist.dirac 1)
  have hmin_pol : finMin (fun k : Fin 2 => p_pol.expect (VB k)) = 0 := by
    apply le_antisymm
    · exact (finMin_le _ 1).trans (by simp [p_pol, VB])
    · rw [le_finMin_iff]; intro k; fin_cases k <;> simp [p_pol, VB]
  have hmin_hedge : finMin (fun k : Fin 2 => p_hedge.expect (VB k)) = 1 / 2 := by
    have h0 : p_hedge.expect (VB 0) = 1 / 2 := by
      rw [expect_mix, expect_dirac, expect_dirac]; simp [VB]; norm_num
    have h1 : p_hedge.expect (VB 1) = 1 / 2 := by
      rw [expect_mix, expect_dirac, expect_dirac]; simp [VB]
    apply le_antisymm
    · exact (finMin_le _ 0).trans (by rw [h0])
    · rw [le_finMin_iff]; intro k; fin_cases k <;> simp [h0, h1]
  refine ⟨vA, VB, p_pol, p_hedge, ?_⟩
  unfold cautiousCareEval
  rw [p_pol.expect_const 0, p_hedge.expect_const 0, hmin_pol, hmin_hedge]
  linarith

/-- **Transitive Foreign-Value Trojan Horse Theorem (`I`-Agent Care Chain Contagion):**
Suppose `W : I → I → R` is any nonnegative contractive care network (`W ≥ 0`, `∑_l W a l < 1`),
and there is a directed positive-weight care path `CarePath W i j` from agent `i` to agent `j`
(possibly through arbitrarily many intermediaries!).
Then for ANY intrinsic stakes `M > 0` of agent `i`, there exists a single foreign completion
in agent `j`'s cone (assigning reward `K` to an outcome `x_bad` that agent `i` intrinsically hates
by `-M`) such that in the unique De Re equilibrium `(I - W)⁻¹ V`:
* Agent `i`'s equilibrium utility at that completion **strictly prefers `x_bad` over `x_good`**
  — linear empathetic care is **unboundedly hijackable** by a single scale-amplified foreign
  completion anywhere downstream in the care graph! -/
theorem foreign_value_trojan_horse_propagation [DecidableEq I] {W : I → I → R}
    (hnn : ∀ a b, 0 ≤ W a b) (hsub : ∀ a, ∑ b : I, W a b < 1)
    {i j : I} (hne : i ≠ j) (hpath : CarePath W i j)
    {M : R} (hM : 0 < M) :
    let hW := isStrictRowContractive_of_nonneg hnn hsub
    ∃ K : R, 0 < K ∧
      let V : I → Fin 2 → R := fun a x =>
        if a = i then (if x = 0 then M else 0)
        else if a = j then (if x = 1 then K else 0)
        else 0
      interdepSolve W hW (fun a => V a 0) i < interdepSolve W hW (fun a => V a 1) i := by
  intro hW
  have hrij : 0 < resolventCoeff W hW i j := resolventCoeff_pos_of_carePath hnn hsub hpath
  have hrii : 1 ≤ resolventCoeff W hW i i := one_le_resolventCoeff_self hnn hsub i
  let K : R := (resolventCoeff W hW i i * M + 1) / resolventCoeff W hW i j
  have hKpos : 0 < K := div_pos (by nlinarith) hrij
  refine ⟨K, hKpos, ?_⟩
  dsimp only
  rw [interdepSolve_eq_sum_resolvent hW, interdepSolve_eq_sum_resolvent hW]
  have h0 : (∑ a : I, resolventCoeff W hW i a *
      (if a = i then (if (0 : Fin 2) = 0 then M else 0)
       else if a = j then (if (0 : Fin 2) = 1 then K else 0) else 0)) =
      resolventCoeff W hW i i * M := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai; simp [hai]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have h1 : (∑ a : I, resolventCoeff W hW i a *
      (if a = i then (if (1 : Fin 2) = 0 then M else 0)
       else if a = j then (if (1 : Fin 2) = 1 then K else 0) else 0)) =
      resolventCoeff W hW i j * K := by
    rw [Finset.sum_eq_single j]
    · simp [Ne.symm hne]
    · intro a _ haj
      by_cases hai : a = i <;> simp [hai, haj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [h0, h1]
  have hmul : resolventCoeff W hW i j * K = resolventCoeff W hW i i * M + 1 := by
    dsimp only [K]; field_simp [hrij.ne']
  linarith

end InterdependentCones

/-! ### §4. Unified Empathy–Spite Spectrum `(-∞, 1)` in Incomplete-Cone Bargaining:
`ConeROSE` Immunity vs. `ConeNash` Altruism Exploitation & Spite Extortion -/

section EmpathySpiteBargaining

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Three-outcome cake game with explicit disagreement:
* `none` = disagreement `(0, 0)`
* `some 0` = Alice's cake `(1, 0)`
* `some 1` = Bob's cake `(0, 1)` -/
abbrev CareOutcome := Option (Fin 2)

/-- Alice's empathy/spite completion utility at weight `w r < 1`:
`none ↦ 0`, `some 0 ↦ 1`, `some 1 ↦ w r` (`w r > 0` = altruism, `w r = 0` = selfish,
`w r < 0` = spite). -/
def careCakeU {ι : Type*} (w : ι → R) (r : ι) : CareOutcome → R
  | none => 0
  | some 0 => 1
  | some 1 => w r

/-- Bob's sharp selfish utility on `CareOutcome`: `some 1 ↦ 1`, others `↦ 0`. -/
def bobCakeU : CareOutcome → R
  | some 1 => 1
  | _ => 0

private lemma careOutcome_sum_eq_one (q : ProbDist CareOutcome R) :
    q none + q (some 0) + q (some 1) = 1 := by
  have h := q.sum_eq_one
  rw [Fintype.sum_option, Fin.sum_univ_two] at h
  linarith

omit [IsStrictOrderedRing R] in
private lemma careCakeU_expect {ι : Type*} (w : ι → R) (r : ι) (q : ProbDist CareOutcome R) :
    q.expect (careCakeU w r) = q (some 0) + w r * q (some 1) := by
  unfold ProbDist.expect
  rw [Fintype.sum_option, Fin.sum_univ_two]
  simp only [careCakeU]
  ring

omit [IsStrictOrderedRing R] in
private lemma bobCakeU_expect (q : ProbDist CareOutcome R) :
    q.expect bobCakeU = q (some 1) := by
  unfold ProbDist.expect
  rw [Fintype.sum_option, Fin.sum_univ_two]
  simp only [bobCakeU]
  ring

private lemma careCakeU_finMax {ι : Type*} (w : ι → R) (r : ι) (hw : w r < 1) :
    finMax (careCakeU w r) = 1 := by
  apply le_antisymm
  · rw [finMax_le_iff]; intro x
    rcases x with _ | x
    · simp [careCakeU]
    · fin_cases x <;> simp [careCakeU, hw.le]
  · simpa [careCakeU] using le_finMax (careCakeU w r) (some 0)

private lemma careCakeU_finMin_nonneg {ι : Type*} (w : ι → R) (r : ι) (hw : 0 ≤ w r) :
    finMin (careCakeU w r) = 0 := by
  apply le_antisymm
  · simpa [careCakeU] using finMin_le (careCakeU w r) none
  · rw [le_finMin_iff]; intro x
    rcases x with _ | x
    · simp [careCakeU]
    · fin_cases x <;> simp [careCakeU, hw]

private lemma careCakeU_finMin_neg {ι : Type*} (w : ι → R) (r : ι) (hw : w r ≤ 0) :
    finMin (careCakeU w r) = w r := by
  apply le_antisymm
  · simpa [careCakeU] using finMin_le (careCakeU w r) (some 1)
  · rw [le_finMin_iff]; intro x
    rcases x with _ | x
    · simp [careCakeU, hw]
    · fin_cases x
      · simp [careCakeU]; linarith
      · simp [careCakeU]

private lemma bobCakeU_rangeAttain (q : ProbDist CareOutcome R) :
    coneMinRangeAttain (fun _ : Fin 1 => (bobCakeU : CareOutcome → R)) q = q (some 1) := by
  have hmax : finMax (bobCakeU : CareOutcome → R) = 1 := by
    apply le_antisymm
    · rw [finMax_le_iff]; intro x
      rcases x with _ | x
      · simp [bobCakeU]
      · fin_cases x <;> simp [bobCakeU]
    · simpa [bobCakeU] using le_finMax (bobCakeU : CareOutcome → R) (some 1)
  have hmin : finMin (bobCakeU : CareOutcome → R) = 0 := by
    apply le_antisymm
    · simpa [bobCakeU] using finMin_le (bobCakeU : CareOutcome → R) none
    · rw [le_finMin_iff]; intro x
      rcases x with _ | x
      · simp [bobCakeU]
      · fin_cases x <;> simp [bobCakeU]
  unfold coneMinRangeAttain
  have hfun : (fun _ : Fin 1 => rangeAttain (bobCakeU : CareOutcome → R) q) = fun _ => q (some 1) :=
    funext fun _ => by unfold rangeAttain; rw [hmax, hmin, bobCakeU_expect]; simp
  rw [hfun, finMin_const]

private lemma careCakeU_rangeAttain_nonneg {ι : Type*} (w : ι → R) (r : ι)
    (hw0 : 0 ≤ w r) (hw1 : w r < 1) (q : ProbDist CareOutcome R) :
    rangeAttain (careCakeU w r) q = q (some 0) + w r * q (some 1) := by
  unfold rangeAttain
  rw [careCakeU_finMax w r hw1, careCakeU_finMin_nonneg w r hw0, careCakeU_expect]
  simp

private lemma careCakeU_rangeAttain_neg {ι : Type*} (w : ι → R) (r : ι)
    (hw0 : w r ≤ 0) (hw1 : w r < 1) (q : ProbDist CareOutcome R) :
    rangeAttain (careCakeU w r) q = q (some 0) + (-w r) / (1 - w r) * q none := by
  unfold rangeAttain
  rw [careCakeU_finMax w r hw1, careCakeU_finMin_neg w r hw0, careCakeU_expect]
  have hden : (0 : R) < 1 - w r := sub_pos.mpr hw1
  have hsum := careOutcome_sum_eq_one q
  rw [div_eq_iff hden.ne', add_mul, mul_right_comm, div_mul_cancel₀ _ hden.ne']
  linear_combination w r * hsum

private lemma careCakeU_coneMinRelSurplus {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → R) (hw : ∀ r, w r < 1) (q : ProbDist CareOutcome R) :
    coneMinRelSurplus (careCakeU w) (ProbDist.dirac none) q =
      q (some 0) + finMin w * q (some 1) := by
  have hpt : ∀ r : ι, relSurplus (careCakeU w r) (ProbDist.dirac none) q =
      q (some 0) + w r * q (some 1) := fun r => by
    unfold relSurplus
    rw [careCakeU_finMax w r (hw r), careCakeU_expect, expect_dirac]
    simp [careCakeU]
  unfold coneMinRelSurplus
  simp_rw [hpt]
  apply le_antisymm
  · obtain ⟨r₀, hr₀⟩ := finMin_exists w
    rw [hr₀]; exact finMin_le (fun r => q (some 0) + w r * q (some 1)) r₀
  · rw [le_finMin_iff]; intro r
    exact add_le_add_right (mul_le_mul_of_nonneg_right (finMin_le w r) (q.nonneg (some 1))) _

private lemma bobCakeU_coneMinRelSurplus (q : ProbDist CareOutcome R) :
    coneMinRelSurplus (fun _ : Fin 1 => (bobCakeU : CareOutcome → R))
      (ProbDist.dirac none) q = q (some 1) := by
  have hmax : finMax (bobCakeU : CareOutcome → R) = 1 := by
    apply le_antisymm
    · rw [finMax_le_iff]; intro x
      rcases x with _ | x
      · simp [bobCakeU]
      · fin_cases x <;> simp [bobCakeU]
    · simpa [bobCakeU] using le_finMax (bobCakeU : CareOutcome → R) (some 1)
  unfold coneMinRelSurplus
  have hfun : (fun _ : Fin 1 => relSurplus (bobCakeU : CareOutcome → R) (ProbDist.dirac none) q) =
      fun _ => q (some 1) := funext fun _ => by
    unfold relSurplus; rw [hmax, bobCakeU_expect, expect_dirac]; simp [bobCakeU]
  rw [hfun, finMin_const]

/-- **Unified Empathy–Spite Immunity of `IsConeROSE` Across the Entire Spectrum `(-∞, 1)`:**
Suppose Alice holds ANY finite nonempty empathy/spite cone `w : ι → R` with `∀ r, w r < 1`
(pure spite `w < 0`, selfishness `w = 0`, altruism `0 < w < 1`, OR incomplete uncertainty spanning
spite and altruism simultaneously!) against sharp selfish Bob.
Then **`IsConeROSE` has the UNIQUE solution `p_fair = (1/2 Alice, 1/2 Bob)`**:
* **100% immune to altruism exploitation** (unlike `ConeNash`),
* **100% immune to spite extortion** (unlike `ConeNash`), and
* **100% invariant to clarifying Alice's care weights** inside `(-∞, 1)`! -/
theorem empathy_spite_coneROSE_uniquely_immune {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → R) (hw : ∀ r, w r < 1) :
    let p_fair : ProbDist CareOutcome R :=
      ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num)
        (ProbDist.dirac (some 0)) (ProbDist.dirac (some 1))
    IsConeROSE (careCakeU w) (fun _ : Fin 1 => bobCakeU) Set.univ 1 1 p_fair ∧
    ∀ p, IsConeROSE (careCakeU w) (fun _ : Fin 1 => bobCakeU) Set.univ 1 1 p → p = p_fair := by
  intro p_fair
  have hpf_none : p_fair none = 0 := by simp [p_fair, ProbDist.mix, ProbDist.dirac_apply]
  have hpf0 : p_fair (some 0) = 1 / 2 := by
    simp [p_fair, ProbDist.mix, ProbDist.dirac_apply]; norm_num
  have hpf1 : p_fair (some 1) = 1 / 2 := by
    simp [p_fair, ProbDist.mix, ProbDist.dirac_apply]
  have hAtt_dirac0 : coneMinRangeAttain (careCakeU w) (ProbDist.dirac (some 0)) = 1 := by
    unfold coneMinRangeAttain
    have hpt : ∀ r : ι, rangeAttain (careCakeU w r) (ProbDist.dirac (some 0)) = 1 := fun r => by
      by_cases hr : 0 ≤ w r
      · rw [careCakeU_rangeAttain_nonneg w r hr (hw r)]; simp [ProbDist.dirac_apply]
      · rw [careCakeU_rangeAttain_neg w r (le_of_not_ge hr) (hw r)]; simp [ProbDist.dirac_apply]
    simp_rw [hpt]; exact finMin_const 1
  obtain ⟨r₀, hr₀⟩ := finMin_exists w
  have hwmin_lt : finMin w < 1 := hr₀ ▸ hw r₀
  by_cases hsign : 0 ≤ finMin w
  · -- Case A: purely nonnegative care (`0 ≤ w r < 1` for all `r`)
    have hr_all : ∀ q : ProbDist CareOutcome R,
        coneMinRangeAttain (careCakeU w) q = q (some 0) + finMin w * q (some 1) := fun q => by
      have hpt : ∀ r : ι, rangeAttain (careCakeU w r) q = q (some 0) + w r * q (some 1) :=
        fun r => careCakeU_rangeAttain_nonneg w r (le_trans hsign (finMin_le w r)) (hw r) q
      unfold coneMinRangeAttain; simp_rw [hpt]
      apply le_antisymm
      · rw [hr₀]; exact finMin_le (fun r => q (some 0) + w r * q (some 1)) r₀
      · rw [le_finMin_iff]; intro r
        exact add_le_add_right (mul_le_mul_of_nonneg_right (finMin_le w r) (q.nonneg (some 1))) _
    constructor
    · refine ⟨Set.mem_univ _, 1, 1 - finMin w, zero_lt_one, sub_pos.mpr hwmin_lt,
        fun q _ => ?_, ?_⟩
      · rw [hr_all q, hr_all p_fair, bobCakeU_rangeAttain, bobCakeU_rangeAttain, hpf0, hpf1]
        have hq := careOutcome_sum_eq_one q
        have hqn := q.nonneg none
        linarith
      · rw [hr_all p_fair, bobCakeU_rangeAttain, hpf0, hpf1]; ring
    · rintro p ⟨_, a₁, a₂, ha₁, ha₂, hsup, heq⟩
      have h0 := hsup (ProbDist.dirac (some 0)) (Set.mem_univ _)
      have h1 := hsup (ProbDist.dirac (some 1)) (Set.mem_univ _)
      rw [hr_all, hr_all, bobCakeU_rangeAttain, bobCakeU_rangeAttain] at h0 h1
      rw [hr_all, bobCakeU_rangeAttain] at heq
      simp only [ProbDist.dirac_apply, ↓reduceIte, Option.some.injEq, Fin.reduceEq,
        mul_one, mul_zero, add_zero, zero_add] at h0 h1
      have h1_le : a₁ * (1 - (p (some 0) + finMin w * p (some 1))) ≤ a₂ * p (some 1) := by
        linarith
      have hp1_ge : 1 / 2 ≤ p (some 1) := by
        have : a₂ * (1 - p (some 1)) ≤ a₂ * p (some 1) := by linarith
        have : 1 - p (some 1) ≤ p (some 1) := (mul_le_mul_iff_right₀ ha₂).mp this
        linarith
      have h2_le : a₂ * (1 - p (some 1)) ≤
          a₁ * (p (some 0) + finMin w * p (some 1) - finMin w) := by linarith
      have hr1_ge : (1 + finMin w) / 2 ≤ p (some 0) + finMin w * p (some 1) := by
        have : a₁ * (1 - (p (some 0) + finMin w * p (some 1))) ≤
            a₁ * (p (some 0) + finMin w * p (some 1) - finMin w) := by linarith
        have := (mul_le_mul_iff_right₀ ha₁).mp this
        linarith
      have hp_sum := careOutcome_sum_eq_one p
      have hpn_nn := p.nonneg none
      have h1mw_pos : 0 < 1 - finMin w := sub_pos.mpr hwmin_lt
      have hp_comb : p (some 0) + finMin w * p (some 1) + (1 - finMin w) * p (some 1) =
          1 - p none := by linarith
      have hge1 : 1 ≤ p (some 0) + finMin w * p (some 1) + (1 - finMin w) * p (some 1) := by
        have : (1 - finMin w) * (1 / 2) ≤ (1 - finMin w) * p (some 1) :=
          mul_le_mul_of_nonneg_left hp1_ge h1mw_pos.le
        linarith
      have hpn0 : p none = 0 := by linarith
      have hp1_eq : p (some 1) = 1 / 2 := by nlinarith
      have hp0_eq : p (some 0) = 1 / 2 := by linarith
      ext x
      rcases x with _ | x
      · rw [hpn0, hpf_none]
      · fin_cases x
        · dsimp; rw [hp0_eq, hpf0]
        · dsimp; rw [hp1_eq, hpf1]
  · -- Case B: at least one spiteful completion `w r₀ = finMin w < 0`
    have hwr0_neg : w r₀ < 0 := hr₀ ▸ lt_of_not_ge hsign
    have hden_pos : 0 < 1 - w r₀ := by linarith
    have hub_all : ∀ q : ProbDist CareOutcome R,
        coneMinRangeAttain (careCakeU w) q + q (some 1) ≤ 1 - q none / (1 - w r₀) := fun q => by
      have hle : coneMinRangeAttain (careCakeU w) q ≤ rangeAttain (careCakeU w r₀) q :=
        finMin_le _ r₀
      rw [careCakeU_rangeAttain_neg w r₀ hwr0_neg.le (hw r₀) q] at hle
      have hsum := careOutcome_sum_eq_one q
      have hcomb : q (some 0) + (-w r₀) / (1 - w r₀) * q none + q (some 1) =
          1 - q none / (1 - w r₀) := by
        field_simp [hden_pos.ne']
        linear_combination (1 - w r₀) * hsum
      linarith
    have hr1_pf : coneMinRangeAttain (careCakeU w) p_fair = 1 / 2 := by
      unfold coneMinRangeAttain
      apply le_antisymm
      · have hle := finMin_le (fun r => rangeAttain (careCakeU w r) p_fair) r₀
        rw [careCakeU_rangeAttain_neg w r₀ hwr0_neg.le (hw r₀), hpf0, hpf_none] at hle
        linarith
      · rw [le_finMin_iff]; intro r
        by_cases hr : 0 ≤ w r
        · rw [careCakeU_rangeAttain_nonneg w r hr (hw r), hpf0, hpf1]; linarith
        · rw [careCakeU_rangeAttain_neg w r (le_of_not_ge hr) (hw r), hpf0, hpf_none]; linarith
    have hr1_dirac1 : coneMinRangeAttain (careCakeU w) (ProbDist.dirac (some 1)) = 0 := by
      unfold coneMinRangeAttain
      apply le_antisymm
      · have hle := finMin_le (fun r => rangeAttain (careCakeU w r) (ProbDist.dirac (some 1))) r₀
        rw [careCakeU_rangeAttain_neg w r₀ hwr0_neg.le (hw r₀)] at hle
        simpa [ProbDist.dirac_apply] using hle
      · rw [le_finMin_iff]; intro r
        by_cases hr : 0 ≤ w r
        · rw [careCakeU_rangeAttain_nonneg w r hr (hw r)]; simp [ProbDist.dirac_apply, hr]
        · rw [careCakeU_rangeAttain_neg w r (le_of_not_ge hr) (hw r)]; simp [ProbDist.dirac_apply]
    constructor
    · refine ⟨Set.mem_univ _, 1, 1, zero_lt_one, zero_lt_one, fun q _ => ?_, ?_⟩
      · rw [bobCakeU_rangeAttain, bobCakeU_rangeAttain, hr1_pf, hpf1]
        have hq_nn : 0 ≤ q none / (1 - w r₀) := div_nonneg (q.nonneg none) hden_pos.le
        linarith [hub_all q]
      · rw [hr1_pf, bobCakeU_rangeAttain, hpf1]
    · rintro p ⟨_, a₁, a₂, ha₁, ha₂, hsup, heq⟩
      have h0 := hsup (ProbDist.dirac (some 0)) (Set.mem_univ _)
      have h1 := hsup (ProbDist.dirac (some 1)) (Set.mem_univ _)
      rw [hAtt_dirac0, bobCakeU_rangeAttain, bobCakeU_rangeAttain] at h0
      rw [hr1_dirac1, bobCakeU_rangeAttain, bobCakeU_rangeAttain] at h1
      rw [bobCakeU_rangeAttain] at heq
      simp only [ProbDist.dirac_apply, ↓reduceIte, Option.some.injEq, Fin.reduceEq,
        mul_one, mul_zero, add_zero, zero_add] at h0 h1
      have hp1_ge : 1 / 2 ≤ p (some 1) := by
        have : a₂ * (1 - p (some 1)) ≤ a₂ * p (some 1) := by linarith
        have := (mul_le_mul_iff_right₀ ha₂).mp this
        linarith
      have hr1_ge : 1 / 2 ≤ coneMinRangeAttain (careCakeU w) p := by
        have : a₁ * (1 - coneMinRangeAttain (careCakeU w) p) ≤
            a₁ * coneMinRangeAttain (careCakeU w) p := by linarith
        have := (mul_le_mul_iff_right₀ ha₁).mp this
        linarith
      have hub := hub_all p
      have hpn_div_nn : 0 ≤ p none / (1 - w r₀) := div_nonneg (p.nonneg none) hden_pos.le
      have hpn_div0 : p none / (1 - w r₀) = 0 := by linarith
      have hpn0 : p none = 0 := (div_eq_zero_iff.mp hpn_div0).resolve_right hden_pos.ne'
      have hp1_eq : p (some 1) = 1 / 2 := by linarith
      have hp0_eq : p (some 0) = 1 / 2 := by linarith [careOutcome_sum_eq_one p]
      ext x
      rcases x with _ | x
      · rw [hpn0, hpf_none]
      · fin_cases x
        · dsimp; rw [hp0_eq, hpf0]
        · dsimp; rw [hp1_eq, hpf1]

/-- **Unified `ConeNash` Altruism-Exploitation & Spite-Reward Theorem Across `(-∞, 1)`:**
On the **exact same game** `careCakeU w` vs. `bobCakeU` with disagreement `d = dirac none`,
letting `w_min := finMin w < 1`:
1. **Interior Regime (`w_min < 1/2`, covering BOTH spite `w_min < 0` AND moderate altruism
   `0 ≤ w_min < 1/2`):** `IsConeNash` has the **UNIQUE** solution
   `p*(some 1) = 1 / (2 (1 - w_min))`, `p*(some 0) = (1 - 2 w_min) / (2 (1 - w_min))`!
   - If `0 < w_min < 1/2` (**altruism**): Bob exploits Alice (`p*(some 1) > 1/2 > p*(some 0)`).
   - If `w_min < 0` (**spite**): `IsConeNash` rewards spite (`p*(some 0) > 1/2 > p*(some 1)`).
2. **Total Surrender Regime (`1/2 ≤ w_min < 1`):** `IsConeNash` has the **UNIQUE** solution
   `dirac (some 1)` — Bob captures **100% of the cake** and Alice receives **zero**! -/
theorem empathy_spite_coneNash_exploits_altruism_and_rewards_spite
    {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → R) (hw : ∀ r, w r < 1) :
    let w_min := finMin w
    let d : ProbDist CareOutcome R := ProbDist.dirac none
    -- 1. Interior regime (`w_min < 1/2`): unique solution `b* = 1 / (2 (1 - w_min))`
    (∀ hlt : w_min < 1 / 2,
      let b_star : R := 1 / (2 * (1 - w_min))
      have hb0 : 0 ≤ b_star := by
        dsimp only [b_star]; have : 0 < 1 - w_min := by linarith
        positivity
      have hb1 : b_star ≤ 1 := by
        dsimp only [b_star]
        have hpos : 0 < 2 * (1 - w_min) := by linarith
        rw [div_le_one hpos]; linarith
      let p_star : ProbDist CareOutcome R :=
        ProbDist.mix b_star hb0 hb1 (ProbDist.dirac (some 0)) (ProbDist.dirac (some 1))
      IsConeNash (careCakeU w) (fun _ : Fin 1 => bobCakeU) d Set.univ p_star ∧
      (∀ p, IsConeNash (careCakeU w) (fun _ : Fin 1 => bobCakeU) d Set.univ p → p = p_star) ∧
      (0 < w_min → 1 / 2 < p_star (some 1) ∧ p_star (some 0) < 1 / 2) ∧
      (w_min < 0 → 1 / 2 < p_star (some 0) ∧ p_star (some 1) < 1 / 2)) ∧
    -- 2. Total surrender regime (`1/2 ≤ w_min < 1`): unique `dirac (some 1)` (Alice gets 0!)
    (1 / 2 ≤ w_min →
      IsConeNash (careCakeU w) (fun _ : Fin 1 => bobCakeU) d Set.univ (ProbDist.dirac (some 1)) ∧
      ∀ p, IsConeNash (careCakeU w) (fun _ : Fin 1 => bobCakeU) d Set.univ p →
        p = ProbDist.dirac (some 1)) := by
  intro w_min d
  obtain ⟨r₀, hr₀⟩ := finMin_exists w
  have hwmin_lt : w_min < 1 := by rw [show w_min = w r₀ from hr₀]; exact hw r₀
  have hc_pos : 0 < 1 - w_min := sub_pos.mpr hwmin_lt
  constructor
  · intro hlt b_star hb0 hb1 p_star
    have h2c_pos : 0 < 2 * (1 - w_min) := by linarith
    have hbs_pos : 0 < b_star := div_pos zero_lt_one h2c_pos
    have hps_none : p_star none = 0 := by simp [p_star, ProbDist.mix, ProbDist.dirac_apply]
    have hps0 : p_star (some 0) = 1 - b_star := by
      simp [p_star, ProbDist.mix, ProbDist.dirac_apply]
    have hps1 : p_star (some 1) = b_star := by
      simp [p_star, ProbDist.mix, ProbDist.dirac_apply]
    have hps_sA : p_star (some 0) + w_min * p_star (some 1) = 1 / 2 := by
      rw [hps0, hps1]; dsimp only [b_star]; field_simp [h2c_pos.ne']; ring
    have hps_prod : (p_star (some 0) + w_min * p_star (some 1)) * p_star (some 1) =
        1 / (4 * (1 - w_min)) := by
      rw [hps_sA, hps1]; dsimp only [b_star]; field_simp [h2c_pos.ne']; ring
    have hbound : ∀ q : ProbDist CareOutcome R,
        (q (some 0) + w_min * q (some 1)) * q (some 1) ≤ 1 / (4 * (1 - w_min)) := fun q => by
      have hsum := careOutcome_sum_eq_one q
      have hq0_le : q (some 0) ≤ 1 - q (some 1) := by linarith [q.nonneg none]
      have h1 : (q (some 0) + w_min * q (some 1)) * q (some 1) ≤
          (1 - (1 - w_min) * q (some 1)) * q (some 1) := by
        have := mul_le_mul_of_nonneg_right hq0_le (q.nonneg (some 1))
        linarith
      have h2 : (1 - (1 - w_min) * q (some 1)) * q (some 1) =
          1 / (4 * (1 - w_min)) - (1 - w_min) * (q (some 1) - b_star) ^ 2 := by
        dsimp only [b_star]; field_simp [hc_pos.ne']; ring
      have hsq : 0 ≤ (1 - w_min) * (q (some 1) - b_star) ^ 2 := by positivity
      linarith
    have hNash : IsConeNash (careCakeU w) (fun _ : Fin 1 => bobCakeU) d Set.univ p_star := by
      refine ⟨Set.mem_univ _, ?_, ?_, fun q _ _ _ => ?_⟩
      · rw [careCakeU_coneMinRelSurplus w hw, hps_sA]; norm_num
      · rw [bobCakeU_coneMinRelSurplus, hps1]; exact hb0
      · rw [careCakeU_coneMinRelSurplus w hw, careCakeU_coneMinRelSurplus w hw,
          bobCakeU_coneMinRelSurplus, bobCakeU_coneMinRelSurplus, hps_prod]
        exact hbound q
    refine ⟨hNash, ?_, ?_, ?_⟩
    · rintro p ⟨_, _, _, hmax⟩
      have hge := hmax p_star (Set.mem_univ _) hNash.2.1 hNash.2.2.1
      rw [careCakeU_coneMinRelSurplus w hw, careCakeU_coneMinRelSurplus w hw,
        bobCakeU_coneMinRelSurplus, bobCakeU_coneMinRelSurplus, hps_prod] at hge
      have hsum := careOutcome_sum_eq_one p
      have hpn_nn := p.nonneg none
      have hp1_nn := p.nonneg (some 1)
      have hident : (1 - (1 - w_min) * p (some 1)) * p (some 1) =
          1 / (4 * (1 - w_min)) - (1 - w_min) * (p (some 1) - b_star) ^ 2 := by
        dsimp only [b_star]; field_simp [hc_pos.ne']; ring
      have hgap : (p (some 0) + w_min * p (some 1)) * p (some 1) =
          (1 - (1 - w_min) * p (some 1)) * p (some 1) - p none * p (some 1) := by
        linear_combination p (some 1) * hsum
      have hsum0 : (1 - w_min) * (p (some 1) - b_star) ^ 2 + p none * p (some 1) ≤ 0 := by
        linarith
      have hterm1_nn : 0 ≤ (1 - w_min) * (p (some 1) - b_star) ^ 2 := by positivity
      have hterm2_nn : 0 ≤ p none * p (some 1) := mul_nonneg hpn_nn hp1_nn
      have hsq0 : (p (some 1) - b_star) ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith) hc_pos
      have hp1_eq : p (some 1) = b_star := by
        have := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)); linarith
      have hpn0 : p none = 0 := by
        have : p none * b_star = 0 := by rw [← hp1_eq]; linarith
        exact (mul_eq_zero.mp this).resolve_right hbs_pos.ne'
      have hp0_eq : p (some 0) = 1 - b_star := by linarith
      ext x
      rcases x with _ | x
      · rw [hpn0, hps_none]
      · fin_cases x
        · dsimp; rw [hp0_eq, hps0]
        · dsimp; rw [hp1_eq, hps1]
    · intro hwpos
      rw [hps0, hps1]; dsimp only [b_star]
      have hgt : (1 / 2 : R) < 1 / (2 * (1 - w_min)) := by
        rw [div_lt_div_iff₀ (by norm_num) h2c_pos]; linarith
      exact ⟨hgt, by linarith⟩
    · intro hwneg
      rw [hps0, hps1]; dsimp only [b_star]
      have hlt' : 1 / (2 * (1 - w_min)) < (1 / 2 : R) := by
        rw [div_lt_div_iff₀ h2c_pos (by norm_num)]; linarith
      exact ⟨by linarith, hlt'⟩
  · -- Regime 2: `1/2 ≤ w_min < 1` ⇒ unique `IsConeNash` solution is `dirac (some 1)`!
    intro hge
    have hc_le : 1 - w_min ≤ 1 / 2 := by linarith
    have hd1_sA : coneMinRelSurplus (careCakeU w) d (ProbDist.dirac (some 1)) = w_min := by
      rw [careCakeU_coneMinRelSurplus w hw]; simp [ProbDist.dirac_apply, w_min]
    have hd1_sB :
        coneMinRelSurplus (fun _ : Fin 1 => bobCakeU) d (ProbDist.dirac (some 1)) = 1 := by
      rw [bobCakeU_coneMinRelSurplus]; simp [ProbDist.dirac_apply]
    have hNash : IsConeNash (careCakeU w) (fun _ : Fin 1 => bobCakeU) d Set.univ
        (ProbDist.dirac (some 1)) := by
      refine ⟨Set.mem_univ _, by rw [hd1_sA]; linarith, by rw [hd1_sB]; norm_num,
        fun q _ _ _ => ?_⟩
      rw [hd1_sA, hd1_sB, mul_one, careCakeU_coneMinRelSurplus w hw, bobCakeU_coneMinRelSurplus]
      have hsum := careOutcome_sum_eq_one q
      have hq1_le : q (some 1) ≤ 1 := by linarith [q.nonneg none, q.nonneg (some 0)]
      have h1 : (q (some 0) + w_min * q (some 1)) * q (some 1) ≤
          (1 - (1 - w_min) * q (some 1)) * q (some 1) := by
        have := mul_le_mul_of_nonneg_right (by linarith [q.nonneg none] :
          q (some 0) ≤ 1 - q (some 1)) (q.nonneg (some 1))
        linarith
      have h2 : w_min - (1 - (1 - w_min) * q (some 1)) * q (some 1) =
          (1 - q (some 1)) * (1 - (1 - w_min) * (1 + q (some 1))) := by ring
      have hfac1 : 0 ≤ 1 - q (some 1) := by linarith
      have hfac2 : 0 ≤ 1 - (1 - w_min) * (1 + q (some 1)) := by nlinarith
      nlinarith
    refine ⟨hNash, ?_⟩
    rintro p ⟨_, _, _, hmax⟩
    have hge_p := hmax (ProbDist.dirac (some 1)) (Set.mem_univ _) hNash.2.1 hNash.2.2.1
    rw [hd1_sA, hd1_sB, mul_one, careCakeU_coneMinRelSurplus w hw, bobCakeU_coneMinRelSurplus]
      at hge_p
    have hsum := careOutcome_sum_eq_one p
    have hp1_le : p (some 1) ≤ 1 := by linarith [p.nonneg none, p.nonneg (some 0)]
    have hp1_eq : p (some 1) = 1 := by
      by_contra hne
      have hp1_lt : p (some 1) < 1 := lt_of_le_of_ne hp1_le hne
      have h1 : (p (some 0) + w_min * p (some 1)) * p (some 1) ≤
          (1 - (1 - w_min) * p (some 1)) * p (some 1) := by
        have := mul_le_mul_of_nonneg_right (by linarith [p.nonneg none] :
          p (some 0) ≤ 1 - p (some 1)) (p.nonneg (some 1))
        linarith
      have h2 : w_min - (1 - (1 - w_min) * p (some 1)) * p (some 1) =
          (1 - p (some 1)) * (1 - (1 - w_min) * (1 + p (some 1))) := by ring
      have hfac1 : 0 < 1 - p (some 1) := by linarith
      have hfac2 : 0 < 1 - (1 - w_min) * (1 + p (some 1)) := by nlinarith
      nlinarith
    have hpn0 : p none = 0 := by linarith [p.nonneg none, p.nonneg (some 0)]
    have hp00 : p (some 0) = 0 := by linarith [p.nonneg none, p.nonneg (some 0)]
    ext x
    rcases x with _ | x
    · simp [hpn0, ProbDist.dirac_apply]
    · fin_cases x
      · simp [hp00, ProbDist.dirac_apply]
      · simp [hp1_eq, ProbDist.dirac_apply]

end EmpathySpiteBargaining

/-! ### §5. Monotone Reciprocity Equilibria & Agent-Relative Context Dependence -/

section ReciprocityAndContext

/-- Total care-tier rank of a profile `s : I → Fin (L + 1)` (used as a strict Nat Lyapunov
measure proving finite-step Kleene convergence). -/
def tierRank {I : Type*} [Fintype I] {L : ℕ} (s : I → Fin (L + 1)) : ℕ :=
  ∑ i : I, (s i).1

private lemma tierRank_le_max {I : Type*} [Fintype I] {L : ℕ} (s : I → Fin (L + 1)) :
    tierRank s ≤ Fintype.card I * L := by
  calc tierRank s = ∑ i : I, (s i).1 := rfl
    _ ≤ ∑ _i : I, L := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (s i).2
    _ = Fintype.card I * L := by simp [Finset.sum_const, smul_eq_mul]

private lemma tierRank_lt_of_lt {I : Type*} [Fintype I] {L : ℕ} {s t : I → Fin (L + 1)}
    (hle : s ≤ t) (hne : s ≠ t) : tierRank s < tierRank t := by
  have hlt_ex : ∃ i : I, (s i).1 < (t i).1 := by
    by_contra hall
    push Not at hall
    apply hne
    funext i
    exact Fin.ext (le_antisymm (hle i) (hall i))
  obtain ⟨i₀, hi₀⟩ := hlt_ex
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- **Finite-Step Kleene / Knaster–Tarski Reciprocity Fixed-Point Theorem:**
Let `Φ : (I → Fin (L + 1)) → (I → Fin (L + 1))` be ANY monotone reciprocity rule (e.g., each
agent raises their empathy/trust tier weakly when others raise theirs).
Then in at most `N := Fintype.card I * L` iterations:
1. Iterating `Φ` from total distrust (`fun _ => 0`) hits the **exact least fixed point `s_min`**
   (the defensive reciprocity equilibrium): `Φ s_min = s_min` and `∀ s, Φ s = s → s_min ≤ s`.
2. Iterating `Φ` from full trust (`fun _ => Fin.last L`) hits the **exact greatest fixed point
   `s_max`** (the trusting reciprocity equilibrium): `Φ s_max = s_max` and
   `∀ s, Φ s = s → s ≤ s_max`. -/
theorem reciprocity_least_greatest_fixedPoint {I : Type*} [Fintype I] {L : ℕ}
    (Φ : (I → Fin (L + 1)) → (I → Fin (L + 1))) (hΦ : Monotone Φ) :
    let N := Fintype.card I * L
    let bot : I → Fin (L + 1) := fun _ => 0
    let top : I → Fin (L + 1) := fun _ => Fin.last L
    let s_min := Φ^[N] bot
    let s_max := Φ^[N] top
    (Φ s_min = s_min ∧ ∀ s, Φ s = s → s_min ≤ s) ∧
    (Φ s_max = s_max ∧ ∀ s, Φ s = s → s ≤ s_max) := by
  intro N bot top s_min s_max
  have hbot_le : ∀ s : I → Fin (L + 1), bot ≤ s := fun s i => Fin.zero_le (s i)
  have hle_top : ∀ s : I → Fin (L + 1), s ≤ top := fun s i => Fin.le_last (s i)
  have hmono_iter : ∀ n, Monotone (Φ^[n]) := fun n => by
    induction n with
    | zero => exact monotone_id
    | succ n ih => exact ih.comp hΦ
  have hchain_up : ∀ n, Φ^[n] bot ≤ Φ^[n + 1] bot := fun n => by
    rw [Function.iterate_succ_apply]
    exact hmono_iter n (hbot_le (Φ bot))
  have hchain_dn : ∀ n, Φ^[n + 1] top ≤ Φ^[n] top := fun n => by
    rw [Function.iterate_succ_apply]
    exact hmono_iter n (hle_top (Φ top))
  have hfix_up : ∀ k n, Φ (Φ^[k] bot) = Φ^[k] bot → k ≤ n → Φ^[n] bot = Φ^[k] bot := by
    intro k n hfk hkn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega), hfk]
  have hfix_dn : ∀ k n, Φ (Φ^[k] top) = Φ^[k] top → k ≤ n → Φ^[n] top = Φ^[k] top := by
    intro k n hfk hkn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega), hfk]
  have hmin_fix : Φ s_min = s_min := by
    by_contra hne
    have hstrict : ∀ k ≤ N, tierRank (Φ^[k] bot) ≥ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        have hk_ne : Φ^[k] bot ≠ Φ^[k + 1] bot := by
          intro heq
          have hfk : Φ (Φ^[k] bot) = Φ^[k] bot := by
            rw [Function.iterate_succ_apply'] at heq; exact heq.symm
          have hN := hfix_up k N hfk (by omega)
          exact hne (by dsimp only [s_min]; rw [hN, hfk])
        have hlt := tierRank_lt_of_lt (hchain_up k) hk_ne
        have := ih (by omega)
        omega
    have hN_ge := hstrict N le_rfl
    have hN_lt := tierRank_lt_of_lt (hchain_up N) (by
      intro heq; apply hne
      rw [Function.iterate_succ_apply'] at heq; exact heq.symm)
    have hN1_le := tierRank_le_max (Φ^[N + 1] bot)
    omega
  have hmax_fix : Φ s_max = s_max := by
    by_contra hne
    have hstrict : ∀ k ≤ N, tierRank (Φ^[k] top) + k ≤ N := by
      intro k hk
      induction k with
      | zero => simpa using tierRank_le_max top
      | succ k ih =>
        have hk_ne : Φ^[k + 1] top ≠ Φ^[k] top := by
          intro heq
          have hfk : Φ (Φ^[k] top) = Φ^[k] top := by
            rw [Function.iterate_succ_apply'] at heq; exact heq
          have hN := hfix_dn k N hfk (by omega)
          exact hne (by dsimp only [s_max]; rw [hN, hfk])
        have hlt := tierRank_lt_of_lt (hchain_dn k) hk_ne
        have := ih (by omega)
        omega
    have hN_le := hstrict N le_rfl
    have hN_lt := tierRank_lt_of_lt (hchain_dn N) (by
      intro heq; apply hne
      rw [Function.iterate_succ_apply'] at heq; exact heq)
    omega
  refine ⟨⟨hmin_fix, fun s hs => ?_⟩, ⟨hmax_fix, fun s hs => ?_⟩⟩
  · have hiter : ∀ n, Φ^[n] bot ≤ s := fun n => by
      induction n with
      | zero => exact hbot_le s
      | succ n ih => rw [Function.iterate_succ_apply', ← hs]; exact hΦ ih
    exact hiter N
  · have hiter : ∀ n, s ≤ Φ^[n] top := fun n => by
      induction n with
      | zero => exact hle_top s
      | succ n ih => rw [Function.iterate_succ_apply', ← hs]; exact hΦ ih
    exact hiter N

/-- **Multiple Self-Consistent Reciprocity Equilibria (Defensive Indifference vs. Mutual Care):**
On 2 agents with binary reciprocity (`s : Fin 2 → Fin 2`, where each agent reciprocates iff the
other cares: `Φ s i = s (1 - i)`), BOTH mutual indifference `(0, 0)` (least fixed point) AND mutual
care `(1, 1)` (greatest fixed point) are self-consistent equilibria, yielding strictly different
contractive interdependent care networks! -/
theorem mutual_reciprocity_two_equilibria :
    let Φ : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) := fun s i => if i = 0 then s 1 else s 0
    Monotone Φ ∧
    Φ (fun _ => 0) = (fun _ => 0) ∧
    Φ (fun _ => 1) = (fun _ => 1) ∧
    (fun _ : Fin 2 => (0 : Fin 2)) < (fun _ : Fin 2 => (1 : Fin 2)) := by
  intro Φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hst i
    dsimp only [Φ]; split_ifs <;> exact hst _
  · funext i; dsimp only [Φ]; split_ifs <;> rfl
  · funext i; dsimp only [Φ]; split_ifs <;> rfl
  · exact ⟨fun _ => Fin.zero_le 1, fun h => by
      have h0 := h 0
      exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) h0⟩

section AgentRelativeContext

variable {A C X R : Type*} [Fintype X] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Agent-Relative Context-Indexed Value Cone:**
each evaluator `a : A` in role/context `c : C` holds an unresolved cone `U a c : Set (X → R)`
(capturing indexical duties, promises, and role-dependent care). -/
def agentRelConeLe (U : A → C → Set (X → R)) (a : A) (c : C) (p q : ProbDist X R) : Prop :=
  coneLe (U a c) p q

/-- **Context-Indexed Agent-Relative Cones Preserve Full vNM Mixture Independence:**
fixing the evaluator `a` and context `c`, an agent-relative cone satisfies exact vNM mixture
independence over lotteries without collapsing into an agent-neutral scalar utility! -/
theorem agentRelative_context_cone_mix_iff (U : A → C → Set (X → R)) (a : A) (c : C)
    {t : R} (ht0 : 0 < t) (ht1 : t ≤ 1) (r p q : ProbDist X R) :
    agentRelConeLe U a c (ProbDist.mix t ht0.le ht1 r p) (ProbDist.mix t ht0.le ht1 r q) ↔
      agentRelConeLe U a c p q :=
  coneLe_mix_iff (U a c) ht0 ht1 r p q

omit [IsStrictOrderedRing R] in
/-- **Agent-Relative Preferences Strictly Break Agent-Neutral Utility & Cone Representation:**
Whenever two agents `a₁, a₂` (or two contexts `c₁, c₂`) hold strictly reversed preferences over
the same pair of outcomes/lotteries `(p, q)` (e.g., each agent strictly prefers keeping their own
promise over breaking it so the other keeps theirs), **NO** single agent-neutral cone `V : Set
(X → R)` (in particular no agent-neutral scalar utility `v : X → R`) can simultaneously agree with
both agents' strict preferences! -/
theorem agentRelative_breaks_agentNeutral_utility
    (U : A → C → Set (X → R)) {a₁ a₂ : A} {c₁ c₂ : C} {p q : ProbDist X R}
    (h1 : StrictPref (agentRelConeLe U a₁ c₁) p q)
    (h2 : StrictPref (agentRelConeLe U a₂ c₂) q p) :
    ¬ ∃ V : Set (X → R),
        (StrictPref (coneLe V) p q ↔ StrictPref (agentRelConeLe U a₁ c₁) p q) ∧
        (StrictPref (coneLe V) q p ↔ StrictPref (agentRelConeLe U a₂ c₂) q p) := by
  rintro ⟨V, hV1, hV2⟩
  have hpq : StrictPref (coneLe V) p q := hV1.mpr h1
  have hqp : StrictPref (coneLe V) q p := hV2.mpr h2
  exact hpq.2 hqp.1

end AgentRelativeContext

end ReciprocityAndContext

end Rati.Values
