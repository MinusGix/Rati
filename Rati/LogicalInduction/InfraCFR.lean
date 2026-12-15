/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.ExtensiveCFR
import Rati.LogicalInduction.InfraStochastic

/-!
# Computable `ℚ`-Exact Infra-Bayesian Counterfactual Regret Minimization (`InfraCFR.lean`)

This module extends our `ℝ`-free Extensive-Form CFR engine (`ExtensiveCFR.lean`) and
Infra-Bayesian Stochastic Games theory (`InfraStochastic.lean`) to **imperfect-information
extensive-form games with Knightian credal chance nodes (`InfraEFTree`)** over `ℚ`:

## Main Results

1. **§1 Imperfect-Information Infra-Bayesian Extensive-Form Trees (`InfraEFTree`)**:
   * `InfraEFTree I₁ I₂ C A₁ A₂ K`: finite inductive imperfect-information game tree extending
     `EFTree` with Knightian credal chance nodes `.kchance c n credal hcredal next` where
     `credal : K → Fin n → ℚ` encodes a finite nonempty crisp `InfraDist (Fin n)`
     (`kchanceInfraDist`) and Murphy / Nature chooses the worst-case credal branch against Player 1.
   * Three exact evaluators:
     - `infraEFEval`: node-wise rectangular worst-case Nature evaluation;
     - `infraEFEvalPolicy`: evaluation under a behavioral Nature policy `ν : C → K → ℚ`;
     - `infraEFEvalCoupled`: ex-ante coupled worst-case Nature committing to a single global
       parameter `θ : K` across the entire tree.
   * Faithful embedding `ofEFTree` of crisp `EFTree` (`ofEFTree_eval_eq`, `ofEFTree_evalPolicy_eq`,
     `ofEFTree_evalCoupled_eq`) and universal ordering (`infraEFEval_le_policy`,
     `infraEFEval_le_coupled`).
   * Rectangular attainment (`UniqueKChance`, `infraEFEval_eq_policy_of_uniqueKChance`) and the
     exact **Agent-Form / Rectangular Reduction**
     `toMinimizerEFTree : InfraEFTree → EFTree I₁ (I₂ ⊕ C) A₁ (A₂ × K)`
     (`efEval_toMinimizerEFTree`, `efEval_toMinimizerEFTree_lift`).
   * **Flagship Theorem (`infraEF_rectangular_saddle_via_cfr`)**: wires directly into
     `ExtensiveCFR.cfr_converges_to_eps_nash_rat` to produce a **100% computable `ℚ`-exact
     `ε`-Infra-Nash Equilibrium** (`IsEpsInfraEFNash`) with ZERO Sperner and ZERO `ℝ`!

2. **§2 Imperfect-Information Non-Rectangular Dynamic-Inconsistency Separation**:
   * `coupledInfoTree`: concrete imperfect-information `InfraEFTree` with coupled Knightian
     uncertainty across two Player-1 infosets (`Left` and `Right`).
   * **`infraEF_nonrectangular_separation`**: kernel-verified proof that:
     - under node-wise rectangular evaluation (`infraEFEval`), the unique optimal behavioral
       strategy is `(Safe, Safe)` with value `0` (while `(Risky, Risky)` gets `-1`);
     - under coupled ex-ante commitment (`infraEFEvalCoupled`), the unique optimal behavioral
       strategy is `(Risky, Risky)` with value `+1 / 2`, strictly outperforming `(Safe, Safe)` (`0`)
       and every other behavioral strategy!

3. **§3 Kernel-Verified Imperfect-Information Knightian Mini-Kuhn Benchmark**:
   * `infraMiniKuhnTree`: 2-card imperfect-information Kuhn poker where checking enters a
     Knightian showdown credal chance node (`{(1, 0), (1/2, 1/2)}` on High and Low).
   * Proves `infraMiniKuhn_perfectRecall₁`, `infraMiniKuhn_perfectRecall₂`,
     `infraMiniKuhn_uniqueKChance`, **`infraMiniKuhn_cfr_converges`** (direct instantiation of
     `infraEF_rectangular_saddle_via_cfr`!), and **`infraMiniKuhn_exact_infra_nash`**: exact
     rational `0`-Infra-Nash equilibrium where P1 bets `High` (`1`) and bluffs `Low` (`1/3`),
     Player 2 exploits P1's ambiguity aversion by raising his Call frequency from `2/3` to `5/6`,
     and the Knightian equilibrium value drops from `+1 / 3` to `+1 / 6`!
-/

namespace Rati.LogicalInduction.InfraCFR

open scoped BigOperators
open Rati.Math Rati.Cartesian.InfraBayesian Rati.LogicalInduction.Online
  Rati.LogicalInduction.ReflectiveOracle Rati.LogicalInduction.ExtensiveCFR
  Rati.LogicalInduction.InfraStochastic

/-! ## §1 Imperfect-Information Infra-Bayesian Extensive-Form Trees (`InfraEFTree`) -/

section InfraEFTreeDefs

/-- A finite two-player zero-sum **Infra-Bayesian Extensive-Form Game Tree** over `ℚ` with
imperfect information and Knightian credal chance nodes:
- `I₁, I₂`: information set types for Players 1 and 2;
- `C`: Nature / Murphy information set labels for Knightian chance nodes;
- `A₁, A₂`: action types for Players 1 and 2;
- `K`: finite nonempty credal branch index type chosen by adversarial Nature;
- `.kchance c n credal hcredal next`: Knightian credal chance node labeled `c : C`, where Nature
  picks `k : K` selecting the rational distribution `credal k : Fin n → ℚ`. -/
inductive InfraEFTree (I₁ I₂ C A₁ A₂ K : Type) : Type where
  | leaf (u : ℚ) : InfraEFTree I₁ I₂ C A₁ A₂ K
  | chance (n : ℕ) (p : Fin n → ℚ) (hp : IsMixed p)
      (next : Fin n → InfraEFTree I₁ I₂ C A₁ A₂ K) : InfraEFTree I₁ I₂ C A₁ A₂ K
  | kchance (c : C) (n : ℕ) (credal : K → Fin n → ℚ) (hcredal : ∀ k, IsMixed (credal k))
      (next : Fin n → InfraEFTree I₁ I₂ C A₁ A₂ K) : InfraEFTree I₁ I₂ C A₁ A₂ K
  | p1 (info : I₁) (next : A₁ → InfraEFTree I₁ I₂ C A₁ A₂ K) : InfraEFTree I₁ I₂ C A₁ A₂ K
  | p2 (info : I₂) (next : A₂ → InfraEFTree I₁ I₂ C A₁ A₂ K) : InfraEFTree I₁ I₂ C A₁ A₂ K

/-- Package a `.kchance` credal family `credal : K → Fin n → ℚ` as a crisp `InfraDist (Fin n)`. -/
def kchanceInfraDist {K : Type} [Fintype K] [Nonempty K]
    (n : ℕ) (credal : K → Fin n → ℚ) (hcredal : ∀ k, IsMixed (credal k)) : InfraDist (Fin n) where
  Idx := K
  idxFintype := inferInstance
  idxNonempty := inferInstance
  val k := AMeasure.ofWeights (credal k) (hcredal k).1

theorem kchanceInfraDist_eval {K : Type} [Fintype K] [Nonempty K]
    (n : ℕ) (credal : K → Fin n → ℚ) (hcredal : ∀ k, IsMixed (credal k)) (f : Fin n → ℚ) :
    (kchanceInfraDist n credal hcredal).eval f =
      finMin (fun k : K => ∑ ω : Fin n, credal k ω * f ω) := by
  unfold InfraDist.eval kchanceInfraDist AMeasure.eval AMeasure.ofWeights
  simp only [add_zero]

/-- **Node-wise Rectangular Worst-Case Evaluation (`infraEFEval`)**:
At every Knightian chance node `.kchance`, Murphy / Nature independently picks the worst-case
credal branch `k : K` minimizing Player 1's expected continuation value! -/
def infraEFEval {I₁ I₂ C A₁ A₂ K : Type} [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) : InfraEFTree I₁ I₂ C A₁ A₂ K → ℚ
  | .leaf u => u
  | .chance _ p _ next => ∑ ω, p ω * infraEFEval σ₁ σ₂ (next ω)
  | .kchance _ _ credal _ next =>
      finMin (fun k : K => ∑ ω, credal k ω * infraEFEval σ₁ σ₂ (next ω))
  | .p1 info next => ∑ a : A₁, σ₁ info a * infraEFEval σ₁ σ₂ (next a)
  | .p2 info next => ∑ b : A₂, σ₂ info b * infraEFEval σ₁ σ₂ (next b)

@[simp]
theorem infraEFEval_leaf {I₁ I₂ C A₁ A₂ K : Type} [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (u : ℚ) :
    infraEFEval σ₁ σ₂ (.leaf u : InfraEFTree I₁ I₂ C A₁ A₂ K) = u := rfl

@[simp]
theorem infraEFEval_chance {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (n : ℕ) (p : Fin n → ℚ) (hp : IsMixed p)
    (next : Fin n → InfraEFTree I₁ I₂ C A₁ A₂ K) :
    infraEFEval σ₁ σ₂ (.chance n p hp next) = ∑ ω, p ω * infraEFEval σ₁ σ₂ (next ω) := rfl

@[simp]
theorem infraEFEval_kchance {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (c : C) (n : ℕ) (credal : K → Fin n → ℚ)
    (hcredal : ∀ k, IsMixed (credal k)) (next : Fin n → InfraEFTree I₁ I₂ C A₁ A₂ K) :
    infraEFEval σ₁ σ₂ (.kchance c n credal hcredal next) =
      finMin (fun k : K => ∑ ω, credal k ω * infraEFEval σ₁ σ₂ (next ω)) := rfl

@[simp]
theorem infraEFEval_p1 {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (info : I₁)
    (next : A₁ → InfraEFTree I₁ I₂ C A₁ A₂ K) :
    infraEFEval σ₁ σ₂ (.p1 info next) = ∑ a : A₁, σ₁ info a * infraEFEval σ₁ σ₂ (next a) := rfl

@[simp]
theorem infraEFEval_p2 {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (info : I₂)
    (next : A₂ → InfraEFTree I₁ I₂ C A₁ A₂ K) :
    infraEFEval σ₁ σ₂ (.p2 info next) = ∑ b : A₂, σ₂ info b * infraEFEval σ₁ σ₂ (next b) := rfl

theorem infraEFEval_kchance_eq_infraDist {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (c : C) (n : ℕ) (credal : K → Fin n → ℚ)
    (hcredal : ∀ k, IsMixed (credal k)) (next : Fin n → InfraEFTree I₁ I₂ C A₁ A₂ K) :
    infraEFEval σ₁ σ₂ (.kchance c n credal hcredal next) =
      (kchanceInfraDist n credal hcredal).eval (fun ω => infraEFEval σ₁ σ₂ (next ω)) :=
  (kchanceInfraDist_eval n credal hcredal _).symm

/-- **Nature-Policy Evaluation (`infraEFEvalPolicy`)**:
Evaluates an `InfraEFTree` when Nature plays an explicit behavioral strategy `ν : C → K → ℚ`
mapping each Knightian infoset `c : C` to a distribution over credal indices `K`. -/
def infraEFEvalPolicy {I₁ I₂ C A₁ A₂ K : Type} [Fintype A₁] [Fintype A₂] [Fintype K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (ν : C → K → ℚ) :
    InfraEFTree I₁ I₂ C A₁ A₂ K → ℚ
  | .leaf u => u
  | .chance _ p _ next => ∑ ω, p ω * infraEFEvalPolicy σ₁ σ₂ ν (next ω)
  | .kchance c _ credal _ next =>
      ∑ k : K, ν c k * ∑ ω, credal k ω * infraEFEvalPolicy σ₁ σ₂ ν (next ω)
  | .p1 info next => ∑ a : A₁, σ₁ info a * infraEFEvalPolicy σ₁ σ₂ ν (next a)
  | .p2 info next => ∑ b : A₂, σ₂ info b * infraEFEvalPolicy σ₁ σ₂ ν (next b)

/-- **Fixed Global Nature-Model Evaluation (`infraEFEvalFixed`)**:
Evaluates an `InfraEFTree` when Nature is fixed to a single global parameter `θ : K` across ALL
Knightian chance nodes in the tree. -/
def infraEFEvalFixed {I₁ I₂ C A₁ A₂ K : Type} [Fintype A₁] [Fintype A₂]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (θ : K) :
    InfraEFTree I₁ I₂ C A₁ A₂ K → ℚ
  | .leaf u => u
  | .chance _ p _ next => ∑ ω, p ω * infraEFEvalFixed σ₁ σ₂ θ (next ω)
  | .kchance _ _ credal _ next =>
      ∑ ω, credal θ ω * infraEFEvalFixed σ₁ σ₂ θ (next ω)
  | .p1 info next => ∑ a : A₁, σ₁ info a * infraEFEvalFixed σ₁ σ₂ θ (next a)
  | .p2 info next => ∑ b : A₂, σ₂ info b * infraEFEvalFixed σ₁ σ₂ θ (next b)

/-- **Coupled (Non-Rectangular) Ex-Ante Evaluation (`infraEFEvalCoupled`)**:
Nature commits ex-ante to a single global credal model `θ : K` shared across ALL `.kchance` nodes
in the tree: `min_{θ : K} infraEFEvalFixed σ₁ σ₂ θ T`! -/
def infraEFEvalCoupled {I₁ I₂ C A₁ A₂ K : Type} [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (T : InfraEFTree I₁ I₂ C A₁ A₂ K) : ℚ :=
  finMin (fun θ : K => infraEFEvalFixed σ₁ σ₂ θ T)

/-- Faithfully embed any crisp `EFTree I₁ I₂ A₁ A₂` into `InfraEFTree I₁ I₂ C A₁ A₂ K`. -/
def ofEFTree {I₁ I₂ C A₁ A₂ K : Type} : EFTree I₁ I₂ A₁ A₂ → InfraEFTree I₁ I₂ C A₁ A₂ K
  | .leaf u => .leaf u
  | .chance n p hp next => .chance n p hp (fun ω => ofEFTree (next ω))
  | .p1 info next => .p1 info (fun a => ofEFTree (next a))
  | .p2 info next => .p2 info (fun b => ofEFTree (next b))

/-- **Faithful Crisp Embedding (`ofEFTree_eval_eq`)**:
Crisp `EFTree`s evaluate identically under `infraEFEval` and `efEval`! -/
theorem ofEFTree_eval_eq {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (T : EFTree I₁ I₂ A₁ A₂) :
    infraEFEval σ₁ σ₂ (ofEFTree (C := C) (K := K) T) = efEval σ₁ σ₂ T := by
  induction T with
  | leaf _ => rfl
  | chance _ _ _ _ ih =>
    simp only [ofEFTree, infraEFEval, efEval]
    exact Finset.sum_congr rfl fun ω _ => by rw [ih ω]
  | p1 _ _ ih =>
    simp only [ofEFTree, infraEFEval, efEval]
    exact Finset.sum_congr rfl fun a _ => by rw [ih a]
  | p2 _ _ ih =>
    simp only [ofEFTree, infraEFEval, efEval]
    exact Finset.sum_congr rfl fun b _ => by rw [ih b]

theorem ofEFTree_evalPolicy_eq {I₁ I₂ C A₁ A₂ K : Type} [Fintype A₁] [Fintype A₂] [Fintype K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (ν : C → K → ℚ) (T : EFTree I₁ I₂ A₁ A₂) :
    infraEFEvalPolicy σ₁ σ₂ ν (ofEFTree (C := C) (K := K) T) = efEval σ₁ σ₂ T := by
  induction T with
  | leaf _ => rfl
  | chance _ _ _ _ ih =>
    simp only [ofEFTree, infraEFEvalPolicy, efEval]
    exact Finset.sum_congr rfl fun ω _ => by rw [ih ω]
  | p1 _ _ ih =>
    simp only [ofEFTree, infraEFEvalPolicy, efEval]
    exact Finset.sum_congr rfl fun a _ => by rw [ih a]
  | p2 _ _ ih =>
    simp only [ofEFTree, infraEFEvalPolicy, efEval]
    exact Finset.sum_congr rfl fun b _ => by rw [ih b]

theorem ofEFTree_evalFixed_eq {I₁ I₂ C A₁ A₂ K : Type} [Fintype A₁] [Fintype A₂]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (θ : K) (T : EFTree I₁ I₂ A₁ A₂) :
    infraEFEvalFixed σ₁ σ₂ θ (ofEFTree (C := C) (K := K) T) = efEval σ₁ σ₂ T := by
  induction T with
  | leaf _ => rfl
  | chance _ _ _ _ ih =>
    simp only [ofEFTree, infraEFEvalFixed, efEval]
    exact Finset.sum_congr rfl fun ω _ => by rw [ih ω]
  | p1 _ _ ih =>
    simp only [ofEFTree, infraEFEvalFixed, efEval]
    exact Finset.sum_congr rfl fun a _ => by rw [ih a]
  | p2 _ _ ih =>
    simp only [ofEFTree, infraEFEvalFixed, efEval]
    exact Finset.sum_congr rfl fun b _ => by rw [ih b]

theorem ofEFTree_evalCoupled_eq {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (T : EFTree I₁ I₂ A₁ A₂) :
    infraEFEvalCoupled σ₁ σ₂ (ofEFTree (C := C) (K := K) T) = efEval σ₁ σ₂ T := by
  unfold infraEFEvalCoupled
  simp_rw [ofEFTree_evalFixed_eq]
  apply le_antisymm
  · obtain ⟨k₀⟩ := ‹Nonempty K›
    exact finMin_le (fun _ : K => efEval σ₁ σ₂ T) k₀
  · rw [le_finMin_iff]
    intro _; exact le_rfl

/-- Singleton credal chance nodes (`K = Unit`) evaluate identically to sharp `.chance` nodes! -/
theorem singletonKChance_eval_eq {I₁ I₂ C A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (c : C) (n : ℕ) (p : Fin n → ℚ) (hp : IsMixed p)
    (next : Fin n → InfraEFTree I₁ I₂ C A₁ A₂ Unit) :
    infraEFEval σ₁ σ₂ (.kchance c n (fun _ => p) (fun _ => hp) next) =
      infraEFEval σ₁ σ₂ (.chance n p hp next) := by
  simp only [infraEFEval]
  apply le_antisymm
  · exact finMin_le (fun _ : Unit => ∑ ω, p ω * infraEFEval σ₁ σ₂ (next ω)) ()
  · rw [le_finMin_iff]
    intro k; cases k; exact le_rfl

/-- **Universal Policy Domination (`infraEFEval_le_policy`)**:
Node-wise rectangular worst-case `infraEFEval` is bounded above by `infraEFEvalPolicy` under EVERY
valid behavioral Nature policy `ν`! -/
theorem infraEFEval_le_policy {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    {σ₁ : I₁ → A₁ → ℚ} {σ₂ : I₂ → A₂ → ℚ} {ν : C → K → ℚ}
    (hσ₁ : IsBehavStrat σ₁) (hσ₂ : IsBehavStrat σ₂) (hν : IsBehavStrat ν)
    (T : InfraEFTree I₁ I₂ C A₁ A₂ K) :
    infraEFEval σ₁ σ₂ T ≤ infraEFEvalPolicy σ₁ σ₂ ν T := by
  induction T with
  | leaf _ => exact le_rfl
  | chance _ p hp _ ih =>
    simp only [infraEFEval, infraEFEvalPolicy]
    exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih ω) (hp.1 ω)
  | p1 info _ ih =>
    simp only [infraEFEval, infraEFEvalPolicy]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih a) ((hσ₁ info).1 a)
  | p2 info _ ih =>
    simp only [infraEFEval, infraEFEvalPolicy]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih b) ((hσ₂ info).1 b)
  | kchance c _ credal hcredal next ih =>
    simp only [infraEFEval, infraEFEvalPolicy]
    set mVal := finMin (fun k : K => ∑ ω, credal k ω * infraEFEval σ₁ σ₂ (next ω))
    calc mVal = (∑ k : K, ν c k) * mVal := by rw [(hν c).2, one_mul]
      _ = ∑ k : K, ν c k * mVal := Finset.sum_mul _ _ _
      _ ≤ ∑ k : K, ν c k * ∑ ω, credal k ω * infraEFEvalPolicy σ₁ σ₂ ν (next ω) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ ((hν c).1 k)
          refine le_trans
            (finMin_le (fun j : K => ∑ ω, credal j ω * infraEFEval σ₁ σ₂ (next ω)) k) ?_
          exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih ω) ((hcredal k).1 ω)

/-- Constant deterministic Nature policy `ν _ k = 1[k = θ]` evaluates identically to
`infraEFEvalFixed σ₁ σ₂ θ T`! -/
theorem infraEFEvalPolicy_const_eq_fixed {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [DecidableEq K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (θ : K) (T : InfraEFTree I₁ I₂ C A₁ A₂ K) :
    infraEFEvalPolicy σ₁ σ₂ (fun _ k => if k = θ then 1 else 0) T =
      infraEFEvalFixed σ₁ σ₂ θ T := by
  induction T with
  | leaf _ => rfl
  | chance _ _ _ _ ih =>
    simp only [infraEFEvalPolicy, infraEFEvalFixed]
    exact Finset.sum_congr rfl fun ω _ => by rw [ih ω]
  | p1 _ _ ih =>
    simp only [infraEFEvalPolicy, infraEFEvalFixed]
    exact Finset.sum_congr rfl fun a _ => by rw [ih a]
  | p2 _ _ ih =>
    simp only [infraEFEvalPolicy, infraEFEvalFixed]
    exact Finset.sum_congr rfl fun b _ => by rw [ih b]
  | kchance c _ credal _ next ih =>
    simp only [infraEFEvalPolicy, infraEFEvalFixed]
    have hsum :
        ∑ k : K, (if k = θ then (1 : ℚ) else 0) *
            ∑ ω, credal k ω *
              infraEFEvalPolicy σ₁ σ₂ (fun _ k' => if k' = θ then 1 else 0) (next ω) =
        ∑ k : K, if k = θ then
            ∑ ω, credal k ω * infraEFEvalPolicy σ₁ σ₂ (fun _ k' => if k' = θ then 1 else 0) (next ω)
          else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq' Finset.univ θ]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun ω _ => by rw [ih ω]

/-- **Node-Wise Rectangular ≤ Coupled Ex-Ante (`infraEFEval_le_coupled`)**:
For EVERY `InfraEFTree` and EVERY `(σ₁, σ₂)`, node-wise worst-case Nature is weakly worse for
Player 1 than coupled ex-ante Nature! -/
theorem infraEFEval_le_coupled {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    {σ₁ : I₁ → A₁ → ℚ} {σ₂ : I₂ → A₂ → ℚ}
    (hσ₁ : IsBehavStrat σ₁) (hσ₂ : IsBehavStrat σ₂) (T : InfraEFTree I₁ I₂ C A₁ A₂ K) :
    infraEFEval σ₁ σ₂ T ≤ infraEFEvalCoupled σ₁ σ₂ T := by
  classical
  unfold infraEFEvalCoupled
  rw [le_finMin_iff]
  intro θ
  rw [← infraEFEvalPolicy_const_eq_fixed σ₁ σ₂ θ T]
  refine infraEFEval_le_policy hσ₁ hσ₂ ?_ T
  intro _
  refine ⟨fun k => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Rectangularity (`UniqueKChance`) & Worst-Case Nature Attainment -/

/-- Number of `.kchance` nodes in `T` tagged with Nature infoset `target : C`. -/
def kchanceCount {I₁ I₂ C A₁ A₂ K : Type} [Fintype A₁] [Fintype A₂] [DecidableEq C]
    (target : C) : InfraEFTree I₁ I₂ C A₁ A₂ K → ℕ
  | .leaf _ => 0
  | .chance _ _ _ next => ∑ ω, kchanceCount target (next ω)
  | .kchance c _ _ _ next => (if c = target then 1 else 0) + ∑ ω, kchanceCount target (next ω)
  | .p1 _ next => ∑ a : A₁, kchanceCount target (next a)
  | .p2 _ next => ∑ b : A₂, kchanceCount target (next b)

/-- **Node-Wise Rectangularity (`UniqueKChance`)**: every Knightian chance label `c : C` occurs at
most once in `T`, so Nature can choose independently at each `.kchance` node! -/
def UniqueKChance {I₁ I₂ C A₁ A₂ K : Type} [Fintype A₁] [Fintype A₂] [DecidableEq C]
    (T : InfraEFTree I₁ I₂ C A₁ A₂ K) : Prop :=
  ∀ c : C, kchanceCount c T ≤ 1

/-- If two Nature policies `ν₁, ν₂` agree on every label `c` that actually occurs in `T`
(`0 < kchanceCount c T`), they evaluate `T` identically! -/
theorem infraEFEvalPolicy_congr {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [DecidableEq C]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (ν₁ ν₂ : C → K → ℚ)
    (T : InfraEFTree I₁ I₂ C A₁ A₂ K)
    (hagree : ∀ c, 0 < kchanceCount c T → ν₁ c = ν₂ c) :
    infraEFEvalPolicy σ₁ σ₂ ν₁ T = infraEFEvalPolicy σ₁ σ₂ ν₂ T := by
  induction T with
  | leaf _ => rfl
  | chance _ _ _ next ih =>
    simp only [infraEFEvalPolicy]
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    refine ih ω fun c hc => hagree c ?_
    exact lt_of_lt_of_le hc (Finset.single_le_sum (f := fun ω' => kchanceCount c (next ω'))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ω))
  | p1 _ next ih =>
    simp only [infraEFEvalPolicy]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine ih a fun c hc => hagree c ?_
    exact lt_of_lt_of_le hc (Finset.single_le_sum (f := fun a' => kchanceCount c (next a'))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  | p2 _ next ih =>
    simp only [infraEFEvalPolicy]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine ih b fun c hc => hagree c ?_
    exact lt_of_lt_of_le hc (Finset.single_le_sum (f := fun b' => kchanceCount c (next b'))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
  | kchance c₀ _ credal _ next ih =>
    simp only [infraEFEvalPolicy]
    have hc₀ : ν₁ c₀ = ν₂ c₀ := hagree c₀ (by unfold kchanceCount; simp)
    rw [hc₀]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    refine ih ω fun c hc => hagree c ?_
    unfold kchanceCount
    have hle := Finset.single_le_sum (f := fun ω' => kchanceCount c (next ω'))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ω)
    omega

/-- Helper: patch together Nature policies across a finite family of disjoint-label subtrees. -/
private theorem patch_nature_policies {I₁ I₂ C A₁ A₂ K ι : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K] [DecidableEq C] [Fintype ι]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ)
    (sub : ι → InfraEFTree I₁ I₂ C A₁ A₂ K)
    (huniq : ∀ c : C, ∑ i : ι, kchanceCount c (sub i) ≤ 1)
    (hex : ∀ i : ι, ∃ ν : C → K → ℚ, IsBehavStrat ν ∧
      infraEFEval σ₁ σ₂ (sub i) = infraEFEvalPolicy σ₁ σ₂ ν (sub i)) :
    ∃ ν : C → K → ℚ, IsBehavStrat ν ∧
      ∀ i : ι, infraEFEval σ₁ σ₂ (sub i) = infraEFEvalPolicy σ₁ σ₂ ν (sub i) := by
  classical
  choose νOf hνOf_behav hνOf_eq using hex
  let ν : C → K → ℚ := fun c =>
    if h : ∃ i : ι, 0 < kchanceCount c (sub i) then
      νOf (Classical.choose h) c
    else
      fun _ => 1 / (Fintype.card K : ℚ)
  have hν_behav : IsBehavStrat ν := by
    intro c
    dsimp only [ν]
    split_ifs with h
    · exact hνOf_behav (Classical.choose h) c
    · have hcard : (0 : ℚ) < (Fintype.card K : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
      refine ⟨fun _ => div_nonneg zero_le_one hcard.le, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one_div_cancel (ne_of_gt hcard)]
  refine ⟨ν, hν_behav, fun i => ?_⟩
  rw [hνOf_eq i]
  refine infraEFEvalPolicy_congr σ₁ σ₂ (νOf i) ν (sub i) fun c hc => ?_
  have hex_c : ∃ j : ι, 0 < kchanceCount c (sub j) := ⟨i, hc⟩
  dsimp only [ν]
  simp only [hex_c, ↓reduceDIte]
  have hj_pos : 0 < kchanceCount c (sub (Classical.choose hex_c)) := Classical.choose_spec hex_c
  have heq : Classical.choose hex_c = i := by
    by_contra hne
    have htwo : kchanceCount c (sub (Classical.choose hex_c)) + kchanceCount c (sub i) ≤
        ∑ j : ι, kchanceCount c (sub j) := by
      have hsub : ({Classical.choose hex_c, i} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => kchanceCount c (sub j))
        hsub fun j _ _ => Nat.zero_le (kchanceCount c (sub j))
      simpa [Finset.sum_pair hne] using hsum
    have hle1 := huniq c
    omega
  rw [heq]

/-- **Rectangular Worst-Case Nature Attainment (`infraEFEval_eq_policy_of_uniqueKChance`)**:
Under `UniqueKChance T`, for EVERY `(σ₁, σ₂)` there exists a valid behavioral Nature policy `ν`
attaining `infraEFEval σ₁ σ₂ T = infraEFEvalPolicy σ₁ σ₂ ν T` identically! -/
theorem infraEFEval_eq_policy_of_uniqueKChance {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K] [DecidableEq C]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ)
    (T : InfraEFTree I₁ I₂ C A₁ A₂ K) (huniq : UniqueKChance T) :
    ∃ ν : C → K → ℚ, IsBehavStrat ν ∧
      infraEFEval σ₁ σ₂ T = infraEFEvalPolicy σ₁ σ₂ ν T := by
  classical
  induction T with
  | leaf _ =>
    have hcard : (0 : ℚ) < (Fintype.card K : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun _ _ => 1 / (Fintype.card K : ℚ), fun _ =>
      ⟨fun _ => div_nonneg zero_le_one hcard.le, by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one_div_cancel (ne_of_gt hcard)]⟩, rfl⟩
  | chance _ p _ next ih =>
    have hsub : ∀ ω, UniqueKChance (next ω) := fun ω c =>
      le_trans (Finset.single_le_sum (f := fun ω' => kchanceCount c (next ω'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ω)) (huniq c)
    obtain ⟨ν, hν, hEq⟩ := patch_nature_policies σ₁ σ₂ next huniq (fun ω => ih ω (hsub ω))
    refine ⟨ν, hν, ?_⟩
    simp only [infraEFEval, infraEFEvalPolicy]
    exact Finset.sum_congr rfl fun ω _ => by rw [hEq ω]
  | p1 _ next ih =>
    have hsub : ∀ a, UniqueKChance (next a) := fun a c =>
      le_trans (Finset.single_le_sum (f := fun a' => kchanceCount c (next a'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) (huniq c)
    obtain ⟨ν, hν, hEq⟩ := patch_nature_policies σ₁ σ₂ next huniq (fun a => ih a (hsub a))
    refine ⟨ν, hν, ?_⟩
    simp only [infraEFEval, infraEFEvalPolicy]
    exact Finset.sum_congr rfl fun a _ => by rw [hEq a]
  | p2 _ next ih =>
    have hsub : ∀ b, UniqueKChance (next b) := fun b c =>
      le_trans (Finset.single_le_sum (f := fun b' => kchanceCount c (next b'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)) (huniq c)
    obtain ⟨ν, hν, hEq⟩ := patch_nature_policies σ₁ σ₂ next huniq (fun b => ih b (hsub b))
    refine ⟨ν, hν, ?_⟩
    simp only [infraEFEval, infraEFEvalPolicy]
    exact Finset.sum_congr rfl fun b _ => by rw [hEq b]
  | kchance c₀ _ credal _ next ih =>
    have hsum_le : ∀ c : C, ∑ ω, kchanceCount c (next ω) ≤ 1 := fun c => by
      have h1 := huniq c
      unfold kchanceCount at h1
      omega
    have hc₀_zero : ∀ ω, kchanceCount c₀ (next ω) = 0 := fun ω => by
      have h1 := huniq c₀
      unfold kchanceCount at h1
      simp only [↓reduceIte] at h1
      have hle := Finset.single_le_sum (f := fun ω' => kchanceCount c₀ (next ω'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ω)
      omega
    have hsub : ∀ ω, UniqueKChance (next ω) := fun ω c =>
      le_trans (Finset.single_le_sum (f := fun ω' => kchanceCount c (next ω'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ω)) (hsum_le c)
    obtain ⟨ν₀, hν₀, hEq⟩ := patch_nature_policies σ₁ σ₂ next hsum_le (fun ω => ih ω (hsub ω))
    obtain ⟨kStar, hkStar⟩ :=
      finMin_exists (fun k : K => ∑ ω, credal k ω * infraEFEval σ₁ σ₂ (next ω))
    let ν : C → K → ℚ := fun c k =>
      if c = c₀ then (if k = kStar then 1 else 0) else ν₀ c k
    have hν : IsBehavStrat ν := by
      intro c
      dsimp only [ν]
      split_ifs with hc
      · refine ⟨fun k => by dsimp only; split_ifs <;> norm_num, ?_⟩
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · exact hν₀ c
    refine ⟨ν, hν, ?_⟩
    simp only [infraEFEval, infraEFEvalPolicy]
    rw [hkStar]
    have hchild : ∀ ω, infraEFEvalPolicy σ₁ σ₂ ν (next ω) = infraEFEval σ₁ σ₂ (next ω) := by
      intro ω
      rw [hEq ω]
      refine infraEFEvalPolicy_congr σ₁ σ₂ ν ν₀ (next ω) fun c hc => ?_
      have hne : c ≠ c₀ := by
        intro heq; subst heq; have := hc₀_zero ω; omega
      funext k; simp [ν, hne]
    simp_rw [hchild]
    have hsum :
        ∑ k : K, ν c₀ k * ∑ ω, credal k ω * infraEFEval σ₁ σ₂ (next ω) =
        ∑ k : K, if k = kStar then ∑ ω, credal k ω * infraEFEval σ₁ σ₂ (next ω) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ν, ↓reduceIte]
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq' Finset.univ kStar]
    simp

/-! ### Agent-Form / Rectangular Reduction to `ExtensiveCFR` -/

/-- **Agent-Form / Rectangular Reduction (`toMinimizerEFTree`)**:
Combines Player 2 (`I₂`, `A₂`) and adversarial Nature (`C`, `K`) into a single minimizing Player 2'
with infoset type `I₂ ⊕ C` and product action type `A₂ × K`, turning any `InfraEFTree` into a
standard zero-sum `EFTree I₁ (I₂ ⊕ C) A₁ (A₂ × K)` runnable directly by `ExtensiveCFR`! -/
def toMinimizerEFTree {I₁ I₂ C A₁ A₂ K : Type} :
    InfraEFTree I₁ I₂ C A₁ A₂ K → EFTree I₁ (I₂ ⊕ C) A₁ (A₂ × K)
  | .leaf u => .leaf u
  | .chance n p hp next => .chance n p hp (fun ω => toMinimizerEFTree (next ω))
  | .kchance c n credal hcredal next =>
      .p2 (Sum.inr c) fun bk =>
        .chance n (credal bk.2) (hcredal bk.2) (fun ω => toMinimizerEFTree (next ω))
  | .p1 info next => .p1 info (fun a => toMinimizerEFTree (next a))
  | .p2 info next => .p2 (Sum.inl info) (fun bk => toMinimizerEFTree (next bk.1))

/-- Extract Player 2's behavioral marginal `I₂ → A₂ → ℚ` from a combined minimizer strategy `τ`. -/
def margP2 {I₂ C A₂ K : Type} [Fintype K]
    (τ : (I₂ ⊕ C) → (A₂ × K) → ℚ) (info : I₂) (b : A₂) : ℚ :=
  ∑ k : K, τ (Sum.inl info) (b, k)

/-- Extract Nature's behavioral marginal `C → K → ℚ` from a combined minimizer strategy `τ`. -/
def margNat {I₂ C A₂ K : Type} [Fintype A₂]
    (τ : (I₂ ⊕ C) → (A₂ × K) → ℚ) (c : C) (k : K) : ℚ :=
  ∑ b : A₂, τ (Sum.inr c) (b, k)

/-- Lift a pair of behavioral strategies `(σ₂, ν)` for Player 2 and Nature into a combined
minimizer behavioral strategy `(I₂ ⊕ C) → (A₂ × K) → ℚ`. -/
def liftP2Nat {I₂ C A₂ K : Type} [Fintype A₂] [Fintype K]
    (σ₂ : I₂ → A₂ → ℚ) (ν : C → K → ℚ) : (I₂ ⊕ C) → (A₂ × K) → ℚ
  | Sum.inl info, (b, _) => σ₂ info b / (Fintype.card K : ℚ)
  | Sum.inr c, (_, k) => ν c k / (Fintype.card A₂ : ℚ)

theorem margP2_isBehavStrat {I₂ C A₂ K : Type} [Fintype A₂] [Fintype K]
    {τ : (I₂ ⊕ C) → (A₂ × K) → ℚ} (hτ : IsBehavStrat τ) :
    IsBehavStrat (margP2 τ) := by
  intro info
  refine ⟨fun b => Finset.sum_nonneg fun k _ => (hτ (Sum.inl info)).1 (b, k), ?_⟩
  unfold margP2
  rw [← Fintype.sum_prod_type]
  exact (hτ (Sum.inl info)).2

theorem margNat_isBehavStrat {I₂ C A₂ K : Type} [Fintype A₂] [Fintype K]
    {τ : (I₂ ⊕ C) → (A₂ × K) → ℚ} (hτ : IsBehavStrat τ) :
    IsBehavStrat (margNat τ) := by
  intro c
  refine ⟨fun k => Finset.sum_nonneg fun b _ => (hτ (Sum.inr c)).1 (b, k), ?_⟩
  unfold margNat
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact (hτ (Sum.inr c)).2

theorem liftP2Nat_isBehavStrat {I₂ C A₂ K : Type}
    [Fintype A₂] [Nonempty A₂] [Fintype K] [Nonempty K]
    {σ₂ : I₂ → A₂ → ℚ} {ν : C → K → ℚ} (hσ₂ : IsBehavStrat σ₂) (hν : IsBehavStrat ν) :
    IsBehavStrat (liftP2Nat σ₂ ν) := by
  have hcA : (0 : ℚ) < (Fintype.card A₂ : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcK : (0 : ℚ) < (Fintype.card K : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  intro jc
  cases jc with
  | inl info =>
    refine ⟨fun bk => div_nonneg ((hσ₂ info).1 bk.1) hcK.le, ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [liftP2Nat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsimp : ∀ b : A₂, (Fintype.card K : ℚ) * (σ₂ info b / (Fintype.card K : ℚ)) = σ₂ info b :=
      fun b => mul_div_cancel₀ _ (ne_of_gt hcK)
    simp_rw [hsimp]
    exact (hσ₂ info).2
  | inr c =>
    refine ⟨fun bk => div_nonneg ((hν c).1 bk.2) hcA.le, ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [liftP2Nat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsimp : ∀ k : K, (Fintype.card A₂ : ℚ) * (ν c k / (Fintype.card A₂ : ℚ)) = ν c k :=
      fun k => mul_div_cancel₀ _ (ne_of_gt hcA)
    simp_rw [hsimp]
    exact (hν c).2

theorem margP2_liftP2Nat {I₂ C A₂ K : Type} [Fintype A₂] [Fintype K] [Nonempty K]
    (σ₂ : I₂ → A₂ → ℚ) (ν : C → K → ℚ) :
    margP2 (liftP2Nat σ₂ ν) = σ₂ := by
  have hcK : (Fintype.card K : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  funext info b
  unfold margP2 liftP2Nat
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hcK

theorem margNat_liftP2Nat {I₂ C A₂ K : Type} [Fintype A₂] [Nonempty A₂] [Fintype K]
    (σ₂ : I₂ → A₂ → ℚ) (ν : C → K → ℚ) :
    margNat (liftP2Nat σ₂ ν) = ν := by
  have hcA : (Fintype.card A₂ : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  funext c k
  unfold margNat liftP2Nat
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hcA

/-- **Exact Evaluation Equivalence (`efEval_toMinimizerEFTree`)**:
Evaluating the reduced tree `toMinimizerEFTree T` under `(σ₁, τ)` coincides identically with
`infraEFEvalPolicy σ₁ (margP2 τ) (margNat τ) T`! -/
theorem efEval_toMinimizerEFTree {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Fintype K]
    (σ₁ : I₁ → A₁ → ℚ) (τ : (I₂ ⊕ C) → (A₂ × K) → ℚ) (T : InfraEFTree I₁ I₂ C A₁ A₂ K) :
    efEval σ₁ τ (toMinimizerEFTree T) =
      infraEFEvalPolicy σ₁ (margP2 τ) (margNat τ) T := by
  induction T with
  | leaf _ => rfl
  | chance _ _ _ _ ih =>
    simp only [toMinimizerEFTree, efEval, infraEFEvalPolicy]
    exact Finset.sum_congr rfl fun ω _ => by rw [ih ω]
  | p1 _ _ ih =>
    simp only [toMinimizerEFTree, efEval, infraEFEvalPolicy]
    exact Finset.sum_congr rfl fun a _ => by rw [ih a]
  | p2 info next ih =>
    simp only [toMinimizerEFTree, efEval, infraEFEvalPolicy, margP2]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [ih b]
  | kchance c _ credal _ next ih =>
    simp only [toMinimizerEFTree, efEval, infraEFEvalPolicy, margNat]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun ω _ => by rw [ih ω]

theorem efEval_toMinimizerEFTree_lift {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype A₁] [Fintype A₂] [Nonempty A₂] [Fintype K] [Nonempty K]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (ν : C → K → ℚ) (T : InfraEFTree I₁ I₂ C A₁ A₂ K) :
    efEval σ₁ (liftP2Nat σ₂ ν) (toMinimizerEFTree T) = infraEFEvalPolicy σ₁ σ₂ ν T := by
  rw [efEval_toMinimizerEFTree, margP2_liftP2Nat, margNat_liftP2Nat]

/-- **Rational `ε`-Infra-Nash Equilibrium (`IsEpsInfraEFNash`)** of an imperfect-information
extensive-form game with Knightian credal chance nodes (`InfraEFTree`):
Neither Player 1 nor Player 2 can improve their worst-case Knightian expected payoff `infraEFEval`
by more than `ε` using ANY deviating behavioral strategy! -/
def IsEpsInfraEFNash {I₁ I₂ C A₁ A₂ K : Type} [Fintype A₁] [Fintype A₂] [Fintype K] [Nonempty K]
    (T : InfraEFTree I₁ I₂ C A₁ A₂ K) (ε : ℚ) (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) : Prop :=
  IsBehavStrat σ₁ ∧ IsBehavStrat σ₂ ∧
  (∀ σ₁' : I₁ → A₁ → ℚ, IsBehavStrat σ₁' → infraEFEval σ₁' σ₂ T ≤ infraEFEval σ₁ σ₂ T + ε) ∧
  (∀ σ₂' : I₂ → A₂ → ℚ, IsBehavStrat σ₂' → infraEFEval σ₁ σ₂ T - ε ≤ infraEFEval σ₁ σ₂' T)

/-- Computable CFR step horizon guaranteeing an `ε`-Infra-Nash equilibrium for `T`. -/
def infraCFRHorizon {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype I₁] [Fintype I₂] [Fintype C] [Fintype A₁] [Nonempty A₁]
    [Fintype A₂] [Nonempty A₂] [Fintype K] [Nonempty K]
    (T : InfraEFTree I₁ I₂ C A₁ A₂ K) (ε : ℚ) : ℕ :=
  cfrHorizon (toMinimizerEFTree T) (ε / 2)

/-- Computable Player-1 behavioral strategy extracted after `steps` rounds of Infra-CFR. -/
def infraCFRStrat₁ {I₁ I₂ C A₁ A₂ K : Type}
    [DecidableEq I₁] [DecidableEq I₂] [DecidableEq C]
    [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Fintype K] [Nonempty K]
    (T : InfraEFTree I₁ I₂ C A₁ A₂ K) (steps : ℕ) : I₁ → A₁ → ℚ :=
  cfrAvgStrat₁ (toMinimizerEFTree T) steps

/-- Computable Player-2 behavioral strategy extracted after `steps` rounds of Infra-CFR. -/
def infraCFRStrat₂ {I₁ I₂ C A₁ A₂ K : Type}
    [DecidableEq I₁] [DecidableEq I₂] [DecidableEq C]
    [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Fintype K] [Nonempty K]
    (T : InfraEFTree I₁ I₂ C A₁ A₂ K) (steps : ℕ) : I₂ → A₂ → ℚ :=
  margP2 (cfrAvgStrat₂ (toMinimizerEFTree T) steps)

/-- Computable worst-case Nature policy extracted after `steps` rounds of Infra-CFR. -/
def infraCFRNature {I₁ I₂ C A₁ A₂ K : Type}
    [DecidableEq I₁] [DecidableEq I₂] [DecidableEq C]
    [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Fintype K] [Nonempty K]
    (T : InfraEFTree I₁ I₂ C A₁ A₂ K) (steps : ℕ) : C → K → ℚ :=
  margNat (cfrAvgStrat₂ (toMinimizerEFTree T) steps)

/-- **FLAGSHIP COMPUTABLE `ℚ`-EXACT INFRA-CFR THEOREM (`infraEF_rectangular_saddle_via_cfr`)**:
For **EVERY** finite imperfect-information `InfraEFTree` with rectangular Knightian chance nodes
(`UniqueKChance T`) and perfect recall on the agent-form reduction `toMinimizerEFTree T`, and
**EVERY** rational tolerance `ε > 0`, running `steps ≥ infraCFRHorizon T ε` rounds of computable
`ExtensiveCFR` self-play produces:
1. A **100% computable `ℚ`-exact `ε`-Infra-Nash Equilibrium**
   `IsEpsInfraEFNash T ε (infraCFRStrat₁ T steps) (infraCFRStrat₂ T steps)`, AND
2. A matching worst-case Nature policy `ν* = infraCFRNature T steps` forming an `(ε / 2)`-saddle
   point of `infraEFEvalPolicy` against ALL deviations `(σ₁', σ₂', ν')` —
**ZERO Sperner, ZERO `ℝ`!** -/
theorem infraEF_rectangular_saddle_via_cfr {I₁ I₂ C A₁ A₂ K : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype C] [DecidableEq C]
    [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂] [Fintype K] [Nonempty K]
    (T : InfraEFTree I₁ I₂ C A₁ A₂ K)
    (hpr₁ : PerfectRecall₁ (toMinimizerEFTree T))
    (hpr₂ : PerfectRecall₂ (toMinimizerEFTree T))
    (huniq : UniqueKChance T)
    {ε : ℚ} (hε : 0 < ε) {steps : ℕ} (hsteps : infraCFRHorizon T ε ≤ steps) :
    let σ₁ := infraCFRStrat₁ T steps
    let σ₂ := infraCFRStrat₂ T steps
    let ν := infraCFRNature T steps
    IsEpsInfraEFNash T ε σ₁ σ₂ ∧
    IsBehavStrat ν ∧
    (∀ σ₁' : I₁ → A₁ → ℚ, IsBehavStrat σ₁' →
      infraEFEvalPolicy σ₁' σ₂ ν T ≤ infraEFEvalPolicy σ₁ σ₂ ν T + ε / 2) ∧
    (∀ (σ₂' : I₂ → A₂ → ℚ) (ν' : C → K → ℚ), IsBehavStrat σ₂' → IsBehavStrat ν' →
      infraEFEvalPolicy σ₁ σ₂ ν T - ε / 2 ≤ infraEFEvalPolicy σ₁ σ₂' ν' T) := by
  intro σ₁ σ₂ ν
  have hε2 : 0 < ε / 2 := by linarith
  have hnash := cfr_converges_to_eps_nash_rat (toMinimizerEFTree T) hpr₁ hpr₂ hε2 hsteps
  rcases hnash with ⟨hσ₁, hτ, hdev₁, hdev₂⟩
  have hσ₂ : IsBehavStrat σ₂ := margP2_isBehavStrat hτ
  have hν : IsBehavStrat ν := margNat_isBehavStrat hτ
  have hpol_dev₁ : ∀ σ₁' : I₁ → A₁ → ℚ, IsBehavStrat σ₁' →
      infraEFEvalPolicy σ₁' σ₂ ν T ≤ infraEFEvalPolicy σ₁ σ₂ ν T + ε / 2 := by
    intro σ₁' hσ₁'
    have h := hdev₁ σ₁' hσ₁'
    rw [efEval_toMinimizerEFTree, efEval_toMinimizerEFTree] at h
    exact h
  have hpol_dev₂ : ∀ (σ₂' : I₂ → A₂ → ℚ) (ν' : C → K → ℚ),
      IsBehavStrat σ₂' → IsBehavStrat ν' →
      infraEFEvalPolicy σ₁ σ₂ ν T - ε / 2 ≤ infraEFEvalPolicy σ₁ σ₂' ν' T := by
    intro σ₂' ν' hσ₂' hν'
    have h := hdev₂ (liftP2Nat σ₂' ν') (liftP2Nat_isBehavStrat hσ₂' hν')
    rw [efEval_toMinimizerEFTree, efEval_toMinimizerEFTree_lift] at h
    exact h
  -- Bridge from `infraEFEvalPolicy` saddle point to worst-case rectangular `infraEFEval`!
  have hself_le : infraEFEval σ₁ σ₂ T ≤ infraEFEvalPolicy σ₁ σ₂ ν T :=
    infraEFEval_le_policy hσ₁ hσ₂ hν T
  have hself_ge : infraEFEvalPolicy σ₁ σ₂ ν T - ε / 2 ≤ infraEFEval σ₁ σ₂ T := by
    obtain ⟨νw, hνw, hweq⟩ := infraEFEval_eq_policy_of_uniqueKChance σ₁ σ₂ T huniq
    rw [hweq]
    exact hpol_dev₂ σ₂ νw hσ₂ hνw
  refine ⟨⟨hσ₁, hσ₂, fun σ₁' hσ₁' => ?_, fun σ₂' hσ₂' => ?_⟩, hν, hpol_dev₁, hpol_dev₂⟩
  · have h1 := infraEFEval_le_policy hσ₁' hσ₂ hν T
    have h2 := hpol_dev₁ σ₁' hσ₁'
    linarith
  · obtain ⟨νw, hνw, hweq⟩ := infraEFEval_eq_policy_of_uniqueKChance σ₁ σ₂' T huniq
    have h1 := hpol_dev₂ σ₂' νw hσ₂' hνw
    linarith

end InfraEFTreeDefs

/-! ## §2 Imperfect-Information Non-Rectangular Dynamic-Inconsistency Separation -/

section NonRectangularSeparation

private theorem finMin_bool_eq (f : Bool → ℚ) : finMin f = min (f true) (f false) := by
  apply le_antisymm
  · exact le_min (finMin_le f true) (finMin_le f false)
  · rw [le_finMin_iff]
    intro b
    cases b
    · exact min_le_right _ _
    · exact min_le_left _ _

/-- Deterministic Dirac distribution on `Fin 2`: `0` if `b = true`, `1` if `b = false`. -/
def diracFin2 (b : Bool) (ω : Fin 2) : ℚ :=
  if (if b then (0 : Fin 2) else 1) = ω then 1 else 0

theorem diracFin2_isMixed (b : Bool) : IsMixed (diracFin2 b) := by
  refine ⟨fun ω => by unfold diracFin2; split_ifs <;> norm_num, ?_⟩
  cases b <;> simp [diracFin2]

/-- **Imperfect-Information Coupled-Credal Game Tree (`coupledInfoTree`)**:
- Chance deals Player 1 into `Left` (`ω = 0`) or `Right` (`ω = 1`) with probability `1/2` each.
- At `Left` (`I₁ = true`), Player 1 chooses `Risky` (`true`) or `Safe` (`false`):
  * `Safe` yields `0`;
  * `Risky` enters `.kchance true` where Nature's hidden parameter `θ : Bool` yields `+2` if
    `θ = true` and `-1` if `θ = false`.
- At `Right` (`I₁ = false`), Player 1 chooses `Risky` (`true`) or `Safe` (`false`):
  * `Safe` yields `0`;
  * `Risky` enters `.kchance false` where Nature's hidden parameter `θ : Bool` yields `-1` if
    `θ = true` and `+2` if `θ = false`!
Player 1 has imperfect information (never observes `θ`), and the two Knightian nodes are
**coupled** by the same global parameter `θ` in ex-ante evaluation (`infraEFEvalCoupled`) versus
**decoupled** in node-wise rectangular evaluation (`infraEFEval`)! -/
def coupledInfoTree : InfraEFTree Bool Unit Bool Bool Unit Bool :=
  .chance 2 halfFin2 halfFin2_isMixed fun ω =>
    if ω = 0 then
      .p1 true fun a =>
        if a then
          .kchance true 2 (fun θ => diracFin2 θ) (fun θ => diracFin2_isMixed θ) fun r =>
            if r = 0 then .leaf 2 else .leaf (-1)
        else
          .leaf 0
    else
      .p1 false fun a =>
        if a then
          .kchance false 2 (fun θ => diracFin2 (!θ)) (fun θ => diracFin2_isMixed (!θ)) fun r =>
            if r = 0 then .leaf 2 else .leaf (-1)
        else
          .leaf 0

/-- Same tree with a SHARED imperfect-information Nature infoset `C = Unit` (forcing Nature to
commit to a single distribution `ν ()` across both branches, matching ex-ante coupling!). -/
def sharedInfoTree : InfraEFTree Bool Unit Unit Bool Unit Bool :=
  .chance 2 halfFin2 halfFin2_isMixed fun ω =>
    if ω = 0 then
      .p1 true fun a =>
        if a then
          .kchance () 2 (fun θ => diracFin2 θ) (fun θ => diracFin2_isMixed θ) fun r =>
            if r = 0 then .leaf 2 else .leaf (-1)
        else
          .leaf 0
    else
      .p1 false fun a =>
        if a then
          .kchance () 2 (fun θ => diracFin2 (!θ)) (fun θ => diracFin2_isMixed (!θ)) fun r =>
            if r = 0 then .leaf 2 else .leaf (-1)
        else
          .leaf 0

/-- Pure `(Risky, Risky)` behavioral strategy (`true` in both infosets). -/
def stratRisky : Bool → Bool → ℚ := fun _ a => if a then 1 else 0

/-- Pure `(Safe, Safe)` behavioral strategy (`false` in both infosets). -/
def stratSafe : Bool → Bool → ℚ := fun _ a => if a then 0 else 1

/-- Trivial Player-2 behavioral strategy on `Unit → Unit → ℚ`. -/
def stratUnit : Unit → Unit → ℚ := fun _ _ => 1

theorem stratRisky_isBehavStrat : IsBehavStrat stratRisky :=
  fun _ => ⟨fun a => by cases a <;> norm_num [stratRisky], by simp [stratRisky]⟩

theorem stratSafe_isBehavStrat : IsBehavStrat stratSafe :=
  fun _ => ⟨fun a => by cases a <;> norm_num [stratSafe], by simp [stratSafe]⟩

theorem stratUnit_isBehavStrat : IsBehavStrat stratUnit :=
  fun _ => ⟨fun _ => by norm_num [stratUnit], by simp [stratUnit]⟩

/-- **KERNEL-VERIFIED IMPERFECT-INFORMATION NON-RECTANGULAR SEPARATION
(`infraEF_nonrectangular_separation`)**:
On the imperfect-information coupled-credal tree `coupledInfoTree` (and its shared-infoset twin
`sharedInfoTree`):
1. **Closed-form rectangular evaluation (`infraEFEval`)**: for every `IsBehavStrat σ₁`,
   `infraEFEval σ₁ stratUnit coupledInfoTree = -(σ₁ true true + σ₁ false true) / 2`.
2. **Unique node-wise rectangular / backward-induction optimal policy is `(Safe, Safe)`**:
   value `0`, strictly beating `(Risky, Risky)` (`-1`) and EVERY behavioral strategy with
   `σ₁ true true > 0 ∨ σ₁ false true > 0`!
3. **Closed-form coupled ex-ante evaluation (`infraEFEvalCoupled`)**: for every `IsBehavStrat σ₁`,
   `infraEFEvalCoupled σ₁ stratUnit coupledInfoTree =`
   `min (σ₁ true true - σ₁ false true / 2) (σ₁ false true - σ₁ true true / 2)`.
4. **Unique ex-ante coupled (UDT) optimal policy is `(Risky, Risky)`**:
   value `+1 / 2`, STRICTLY outperforming `(Safe, Safe)` (`0`) and strictly outperforming EVERY
   other behavioral strategy `σ₁` with `σ₁ true true < 1 ∨ σ₁ false true < 1`!
5. **Exact Shared-Nature-Infoset Equivalence**: ex-ante coupled evaluation on `coupledInfoTree`
   coincides identically with worst-case pure Nature policy on `sharedInfoTree`! -/
theorem infraEF_nonrectangular_separation :
    -- (1) Closed-form node-wise rectangular value:
    (∀ σ₁ : Bool → Bool → ℚ, IsBehavStrat σ₁ →
      infraEFEval σ₁ stratUnit coupledInfoTree = -(σ₁ true true + σ₁ false true) / 2) ∧
    -- (2) Unique rectangular / backward-induction optimum is `(Safe, Safe)` (value `0` vs `-1`):
    infraEFEval stratSafe stratUnit coupledInfoTree = 0 ∧
    infraEFEval stratRisky stratUnit coupledInfoTree = -1 ∧
    (∀ σ₁ : Bool → Bool → ℚ, IsBehavStrat σ₁ →
      (σ₁ true true ≠ 0 ∨ σ₁ false true ≠ 0) →
      infraEFEval σ₁ stratUnit coupledInfoTree <
        infraEFEval stratSafe stratUnit coupledInfoTree) ∧
    -- (3) Closed-form ex-ante coupled value:
    (∀ σ₁ : Bool → Bool → ℚ, IsBehavStrat σ₁ →
      infraEFEvalCoupled σ₁ stratUnit coupledInfoTree =
        min (σ₁ true true - σ₁ false true / 2) (σ₁ false true - σ₁ true true / 2)) ∧
    -- (4) Unique ex-ante coupled optimum is `(Risky, Risky)` (value `1/2` > `0`):
    infraEFEvalCoupled stratSafe stratUnit coupledInfoTree = 0 ∧
    infraEFEvalCoupled stratRisky stratUnit coupledInfoTree = 1 / 2 ∧
    infraEFEvalCoupled stratSafe stratUnit coupledInfoTree <
      infraEFEvalCoupled stratRisky stratUnit coupledInfoTree ∧
    (∀ σ₁ : Bool → Bool → ℚ, IsBehavStrat σ₁ →
      (σ₁ true true ≠ 1 ∨ σ₁ false true ≠ 1) →
      infraEFEvalCoupled σ₁ stratUnit coupledInfoTree <
        infraEFEvalCoupled stratRisky stratUnit coupledInfoTree) ∧
    -- (5) Shared-infoset Nature policy matches coupled ex-ante evaluation identically:
    (∀ σ₁ : Bool → Bool → ℚ,
      infraEFEvalCoupled σ₁ stratUnit coupledInfoTree =
        finMin (fun θ : Bool =>
          infraEFEvalPolicy σ₁ stratUnit (fun _ k => if k = θ then 1 else 0) sharedInfoTree)) := by
  have hrect : ∀ σ₁ : Bool → Bool → ℚ, IsBehavStrat σ₁ →
      infraEFEval σ₁ stratUnit coupledInfoTree = -(σ₁ true true + σ₁ false true) / 2 := by
    intro σ₁ _
    simp [coupledInfoTree, halfFin2, Fin.sum_univ_two, finMin_bool_eq, diracFin2]
    norm_num; ring
  have hfixed : ∀ (σ₁ : Bool → Bool → ℚ) (θ : Bool),
      infraEFEvalFixed σ₁ stratUnit θ coupledInfoTree =
        if θ then σ₁ true true - σ₁ false true / 2 else σ₁ false true - σ₁ true true / 2 := by
    intro σ₁ θ
    cases θ <;>
      (simp [coupledInfoTree, infraEFEvalFixed, halfFin2, diracFin2, Fin.sum_univ_two]; ring)
  have hcoup : ∀ σ₁ : Bool → Bool → ℚ, IsBehavStrat σ₁ →
      infraEFEvalCoupled σ₁ stratUnit coupledInfoTree =
        min (σ₁ true true - σ₁ false true / 2) (σ₁ false true - σ₁ true true / 2) := by
    intro σ₁ _
    unfold infraEFEvalCoupled
    rw [finMin_bool_eq, hfixed σ₁ true, hfixed σ₁ false]
    simp
  refine ⟨hrect, ?_, ?_, ?_, hcoup, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrect stratSafe stratSafe_isBehavStrat]; simp [stratSafe]
  · rw [hrect stratRisky stratRisky_isBehavStrat]; simp [stratRisky]
  · intro σ₁ hσ₁ hne
    rw [hrect σ₁ hσ₁, hrect stratSafe stratSafe_isBehavStrat]
    simp only [stratSafe, ↓reduceIte, add_zero, neg_zero, zero_div]
    have h1 := (hσ₁ true).1 true
    have h2 := (hσ₁ false).1 true
    rcases hne with hne1 | hne2
    · have : 0 < σ₁ true true := lt_of_le_of_ne h1 (Ne.symm hne1)
      linarith
    · have : 0 < σ₁ false true := lt_of_le_of_ne h2 (Ne.symm hne2)
      linarith
  · rw [hcoup stratSafe stratSafe_isBehavStrat]; simp [stratSafe]
  · rw [hcoup stratRisky stratRisky_isBehavStrat]; simp [stratRisky]; norm_num
  · rw [hcoup stratSafe stratSafe_isBehavStrat, hcoup stratRisky stratRisky_isBehavStrat]
    simp [stratSafe, stratRisky]; norm_num
  · intro σ₁ hσ₁ hne
    rw [hcoup σ₁ hσ₁, hcoup stratRisky stratRisky_isBehavStrat]
    simp only [stratRisky, ↓reduceIte]
    norm_num
    have h1 := (hσ₁ true).le_one true
    have h2 := (hσ₁ false).le_one true
    have hsum : (σ₁ true true - σ₁ false true / 2) + (σ₁ false true - σ₁ true true / 2) < 1 := by
      rcases hne with hne1 | hne2
      · have : σ₁ true true < 1 := lt_of_le_of_ne h1 hne1; linarith
      · have : σ₁ false true < 1 := lt_of_le_of_ne h2 hne2; linarith
    rcases le_total (σ₁ true true - σ₁ false true / 2) (σ₁ false true - σ₁ true true / 2) with h | h
    · left; linarith
    · right; linarith
  · intro σ₁
    unfold infraEFEvalCoupled
    congr 1; funext θ
    rw [infraEFEvalPolicy_const_eq_fixed]
    cases θ <;>
      simp [coupledInfoTree, sharedInfoTree, infraEFEvalFixed, halfFin2, diracFin2,
        Fin.sum_univ_two]

end NonRectangularSeparation

/-! ## §3 Kernel-Verified Imperfect-Information Knightian Mini-Kuhn Benchmark -/

section InfraMiniKuhnBenchmark

/-- Knightian showdown credal family on `Fin 2` (`0 = Standard`, `1 = Degraded`):
- `true`: sharp standard outcome `(1, 0)`;
- `false`: 50/50 degraded outcome `(1/2, 1/2)`. -/
def showdownCredal : Bool → Fin 2 → ℚ
  | true, ω => if ω = 0 then 1 else 0
  | false, _ => 1 / 2

theorem showdownCredal_isMixed (k : Bool) : IsMixed (showdownCredal k) := by
  cases k
  · refine ⟨fun _ => by norm_num [showdownCredal], ?_⟩
    simp [showdownCredal]
  · refine ⟨fun ω => by fin_cases ω <;> norm_num [showdownCredal], ?_⟩
    simp [showdownCredal]

/-- **Imperfect-Information Knightian Mini-Kuhn Poker (`infraMiniKuhnTree`)**:
Same imperfect-information card deal (`High`/`Low`, P2 never sees P1's card!) and betting structure
as `ExtensiveCFR.miniKuhnTree`, except that when P1 **Checks**, showdown goes through a Knightian
credal chance node (`showdownCredal`):
- On `High` + `Check` (`.kchance true`): `{(+1), (1/2 on +1, 1/2 on 0)}` (worst-case `+1/2`);
- On `Low` + `Check` (`.kchance false`): `{(-1), (1/2 on -1, 1/2 on -2)}` (worst-case `-3/2`)! -/
def infraMiniKuhnTree : InfraEFTree Bool Unit Bool Bool Bool Bool :=
  .chance 2 halfFin2 halfFin2_isMixed fun ω =>
    if ω = 0 then
      .p1 true fun a =>
        if a then
          .p2 () fun b => if b then .leaf 2 else .leaf 1
        else
          .kchance true 2 showdownCredal showdownCredal_isMixed fun r =>
            if r = 0 then .leaf 1 else .leaf 0
    else
      .p1 false fun a =>
        if a then
          .p2 () fun b => if b then .leaf (-2) else .leaf 1
        else
          .kchance false 2 showdownCredal showdownCredal_isMixed fun r =>
            if r = 0 then .leaf (-1) else .leaf (-2)

/-- `infraMiniKuhnTree` satisfies node-wise rectangularity (`UniqueKChance`). -/
theorem infraMiniKuhn_uniqueKChance : UniqueKChance infraMiniKuhnTree := by
  intro c
  cases c <;> simp [infraMiniKuhnTree, kchanceCount, Fin.sum_univ_two]

/-- `toMinimizerEFTree infraMiniKuhnTree` satisfies Player-1 Perfect Recall. -/
theorem infraMiniKuhn_perfectRecall₁ : PerfectRecall₁ (toMinimizerEFTree infraMiniKuhnTree) := by
  refine ⟨fun _ => [], fun ω => ?_⟩
  fin_cases ω <;>
    (dsimp [infraMiniKuhnTree, toMinimizerEFTree, HasPerfectRecall₁];
     refine ⟨rfl, by simp, fun a => ?_⟩;
     cases a)
  · intro bk r; fin_cases r <;> trivial
  · intro bk; cases h : bk.1 <;> simp [toMinimizerEFTree, HasPerfectRecall₁, h]
  · intro bk r; fin_cases r <;> trivial
  · intro bk; cases h : bk.1 <;> simp [toMinimizerEFTree, HasPerfectRecall₁, h]

/-- `toMinimizerEFTree infraMiniKuhnTree` satisfies Combined-Minimizer (Player 2 + Nature)
Perfect Recall! -/
theorem infraMiniKuhn_perfectRecall₂ : PerfectRecall₂ (toMinimizerEFTree infraMiniKuhnTree) := by
  refine ⟨fun _ => [], fun ω => ?_⟩
  fin_cases ω <;>
    (dsimp [infraMiniKuhnTree, toMinimizerEFTree, EFTree.flip, HasPerfectRecall₁];
     intro a; cases a)
  · refine ⟨rfl, by simp, fun bk r => ?_⟩; fin_cases r <;> trivial
  · refine ⟨rfl, by simp, fun bk => ?_⟩
    cases h : bk.1 <;> simp [toMinimizerEFTree, EFTree.flip, HasPerfectRecall₁, h]
  · refine ⟨rfl, by simp, fun bk r => ?_⟩; fin_cases r <;> trivial
  · refine ⟨rfl, by simp, fun bk => ?_⟩
    cases h : bk.1 <;> simp [toMinimizerEFTree, EFTree.flip, HasPerfectRecall₁, h]

/-- **Direct Computable Infra-CFR Convergence on `infraMiniKuhnTree`**:
Instantiates `infraEF_rectangular_saddle_via_cfr` with zero boilerplate! -/
theorem infraMiniKuhn_cfr_converges {ε : ℚ} (hε : 0 < ε)
    {steps : ℕ} (hsteps : infraCFRHorizon infraMiniKuhnTree ε ≤ steps) :
    IsEpsInfraEFNash infraMiniKuhnTree ε
      (infraCFRStrat₁ infraMiniKuhnTree steps)
      (infraCFRStrat₂ infraMiniKuhnTree steps) :=
  (infraEF_rectangular_saddle_via_cfr infraMiniKuhnTree
    infraMiniKuhn_perfectRecall₁ infraMiniKuhn_perfectRecall₂
    infraMiniKuhn_uniqueKChance hε hsteps).1

/-- Exact `0`-Infra-Nash Player-1 strategy: Bet `High` (`1`), Bluff `Low` (`1/3`). -/
def infraMiniKuhnStrat₁ : Bool → Bool → ℚ
  | true, true => 1
  | true, false => 0
  | false, true => 1 / 3
  | false, false => 2 / 3

/-- Exact `0`-Infra-Nash Player-2 strategy: Call with `5/6` (up from `2/3` in sharp Mini-Kuhn!),
Fold with `1/6`. -/
def infraMiniKuhnStrat₂ : Unit → Bool → ℚ
  | (), true => 5 / 6
  | (), false => 1 / 6

/-- **Kernel-Verified Exact `0`-Infra-Nash Equilibrium** of `infraMiniKuhnTree`:
Equilibrium value is `1 / 6` (down from `1 / 3` in sharp `miniKuhnTree`)! -/
theorem infraMiniKuhn_exact_infra_nash :
    infraEFEval infraMiniKuhnStrat₁ infraMiniKuhnStrat₂ infraMiniKuhnTree = 1 / 6 ∧
    IsEpsInfraEFNash infraMiniKuhnTree 0 infraMiniKuhnStrat₁ infraMiniKuhnStrat₂ := by
  have heval : ∀ (σ₁ : Bool → Bool → ℚ) (σ₂ : Unit → Bool → ℚ),
      infraEFEval σ₁ σ₂ infraMiniKuhnTree =
        (1 / 2) * (σ₁ true true * (σ₂ () true * 2 + σ₂ () false * 1) + σ₁ true false * (1 / 2)) +
        (1 / 2) * (σ₁ false true * (σ₂ () true * (-2) + σ₂ () false * 1) +
          σ₁ false false * (-3 / 2)) := by
    intro σ₁ σ₂
    simp only [infraMiniKuhnTree, infraEFEval, halfFin2, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Fintype.sum_bool, Bool.false_eq_true,
      finMin_bool_eq, showdownCredal]
    norm_num
  have hval : infraEFEval infraMiniKuhnStrat₁ infraMiniKuhnStrat₂ infraMiniKuhnTree = 1 / 6 := by
    rw [heval]
    norm_num [infraMiniKuhnStrat₁, infraMiniKuhnStrat₂]
  have hσ₁ : IsBehavStrat infraMiniKuhnStrat₁ := fun info => by
    cases info <;>
      exact ⟨fun a => by cases a <;> norm_num [infraMiniKuhnStrat₁],
        by norm_num [Fintype.sum_bool, infraMiniKuhnStrat₁]⟩
  have hσ₂ : IsBehavStrat infraMiniKuhnStrat₂ := fun () =>
    ⟨fun b => by cases b <;> norm_num [infraMiniKuhnStrat₂],
      by norm_num [Fintype.sum_bool, infraMiniKuhnStrat₂]⟩
  refine ⟨hval, hσ₁, hσ₂, fun σ₁' hσ₁' => ?_, fun σ₂' hσ₂' => ?_⟩
  · rw [heval, hval]
    have hH : σ₁' true true + σ₁' true false = 1 := by
      simpa [Fintype.sum_bool] using (hσ₁' true).2
    have hL : σ₁' false true + σ₁' false false = 1 := by
      simpa [Fintype.sum_bool] using (hσ₁' false).2
    have hHnn := (hσ₁' true).1 false
    simp only [infraMiniKuhnStrat₂]
    linarith
  · rw [hval, heval]
    have hC : σ₂' () true + σ₂' () false = 1 := by
      simpa [Fintype.sum_bool] using (hσ₂' ()).2
    simp only [infraMiniKuhnStrat₁]
    linarith

end InfraMiniKuhnBenchmark

end Rati.LogicalInduction.InfraCFR
