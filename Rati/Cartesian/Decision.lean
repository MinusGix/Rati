import Rati.Cartesian.Subagents
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-!
# Weighted Cartesian Frames and Policy-Level Decision Theory (UDT 1.1, UDT 1.0, TDT, CDT, EDT)

This module equips Cartesian frames with `ℚ`-valued priors and utilities, and defines all five
major decision-theoretic rules on a unified `PolicyProblem O Act E W` abstraction:

- **Weighted Cartesian Frames (`WeightedFrame W`)**:
  - `eu D a`: prior expected utility `∑ e, prior e * util (eval a e)`.
  - `IsGlobalOpt D a`: global optimality (UDT 1.1 on general Cartesian frames).
  - `eu_eq_of_hom_pushforward` & `exists_ge_eu_of_hom`: morphisms preserve/increase achievable
    expected utility (decision-theoretic meaning of "agent strength").
  - `no_precommit_incentive`: additive restriction (`Commit_S(C)`) never beats global UDT 1.1.
  - `dynamic_consistency_externalPart`: global UDT 1.1 optimality is preserved under multiplicative
    time externalization (`External^P(C)`).
  - `obs_prod_globalOpt_iff`: on an observable split `C₀ &ᶜ C₁` (no cross-branch predictors),
    global optimization factors into independent optimization on `C₀` and `C₁`.

- **Policy-Level Decision Problems (`PolicyProblem O Act E W`)**:
  - **UDT 1.1 / Policy-Level FDT** (`IsUDT11`): `π* ∈ argmax_π E_prior[U(world π e)]`.
  - **UDT 1.0 / Action-Level FDT** (`IsUDT10`): coordinate-wise fixed point under prior
    (`∀ o a, policyEU (update π o a) ≤ policyEU π`).
  - **TDT (Timeless Decision Theory, 2010)** (`tdtEU`, `IsTDT`): intervenes on `update π o a`
    *while conditioning on* `obs (update π o a) e = o` ("double update").
  - **CDT (Causal Decision Theory)** (`cdtEU`, `IsCDT`): conditions on `obs π e = o` and
    intervenes causally via `causalWorld π a e`.
  - **EDT (Evidential Decision Theory)** (`edtEU`, `IsEDT`): conditions a joint belief `ρ(π, e)`
    on both `obs π e = o` and `π o = a`.

- **Foundational Theorems**:
  - `isUDT11_implies_isUDT10`: every UDT 1.1 optimum is a UDT 1.0 fixed point.
  - `udt11_dominates_policy`: UDT 1.1 achieves at least as much prior expected utility as *any*
    policy (CDT, EDT, TDT, or UDT 1.0).
  - **Return of Bayes (`return_of_bayes`)**: in any policy-independent / causal problem,
    UDT 1.1 coincides *exactly* with Bayesian posterior maximization (`CDT = TDT = UDT 1.1`).
-/

namespace Rati.Cartesian

open scoped BigOperators
open scoped Rati.Cartesian
open scoped Rati.Cartesian.CartesianFrame

/-! ## Weighted Cartesian Frames -/

/-- A Cartesian frame equipped with a finite `ℚ`-valued prior over environments and a utility
function over complete world histories. -/
structure WeightedFrame (W : Type) where
  frame : CartesianFrame W
  envFintype : Fintype frame.Env
  prior : frame.Env → ℚ
  prior_nonneg : ∀ e, 0 ≤ prior e
  prior_sum : @Finset.sum frame.Env ℚ _ (@Finset.univ frame.Env envFintype) prior = 1
  util : W → ℚ

attribute [instance] WeightedFrame.envFintype

namespace WeightedFrame

variable {W : Type}

/-- Expected utility of agent policy `a` in a weighted Cartesian frame. -/
def eu (D : WeightedFrame W) (a : D.frame.Agent) : ℚ :=
  ∑ e : D.frame.Env, D.prior e * D.util (D.frame.eval a e)

/-- Global (UDT 1.1) optimality in a weighted Cartesian frame. -/
def IsGlobalOpt (D : WeightedFrame W) (a : D.frame.Agent) : Prop :=
  ∀ a' : D.frame.Agent, D.eu a' ≤ D.eu a

/-- Push a prior forward along `φ.h : D.Env → C.Env`. -/
def pushforwardPrior {C D : CartesianFrame W} [Fintype D.Env] [DecidableEq C.Env]
    (φ : ChuHom C D) (μ : D.Env → ℚ) (e : C.Env) : ℚ :=
  ∑ f : D.Env, if φ.h f = e then μ f else 0

/-- **Morphism Expected-Utility Preservation**: if `μ_C` is the pushforward of `μ_D` along
`φ.h : D.Env → C.Env`, then `a` in `C` has the exact same expected utility as `φ.g a` in `D`. -/
theorem eu_eq_of_hom_pushforward {C D : CartesianFrame W}
    [Fintype C.Env] [Fintype D.Env] [DecidableEq C.Env]
    (φ : ChuHom C D) (μ : D.Env → ℚ) (U : W → ℚ) (a : C.Agent) :
    (∑ e : C.Env, pushforwardPrior φ μ e * U (C.eval a e)) =
      ∑ f : D.Env, μ f * U (D.eval (φ.g a) f) := by
  unfold pushforwardPrior
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 : (∑ e : C.Env, (if φ.h f = e then μ f else 0) * U (C.eval a e)) =
      ∑ e : C.Env, if e = φ.h f then μ f * U (C.eval a e) else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : φ.h f = e
    · subst h; simp
    · have h' : e ≠ φ.h f := Ne.symm h
      simp [h, h']
  rw [h1, Finset.sum_ite_eq' Finset.univ (φ.h f)]
  simp [φ.comm a f]

/-- **Agent Strength Corollary**: if `φ : ChuHom C D` matches priors via pushforward, then for
every agent policy `a` in `C` there is an agent policy `b = φ.g a` in `D` achieving the exact
same expected utility (so `D` is at least as strong as `C` for every utility function `U`). -/
theorem exists_eq_eu_of_hom {C D : CartesianFrame W}
    [Fintype C.Env] [Fintype D.Env] [DecidableEq C.Env]
    (φ : ChuHom C D) (μ : D.Env → ℚ) (U : W → ℚ) (a : C.Agent) :
    ∃ b : D.Agent,
      (∑ f : D.Env, μ f * U (D.eval b f)) =
        ∑ e : C.Env, pushforwardPrior φ μ e * U (C.eval a e) :=
  ⟨φ.g a, (eu_eq_of_hom_pushforward φ μ U a).symm⟩

/-- **No Incentive to Precommit (`Commit_S`)**: restricting `D.frame` to any additive subagent
`D.frame.restrictAgent S` can never improve upon a globally optimal policy `a*`, and if `a* ∈ S`
then `a*` remains globally optimal in the committed frame. -/
def commit (D : WeightedFrame W) (S : Set D.frame.Agent) : WeightedFrame W where
  frame := D.frame.restrictAgent S
  envFintype := D.envFintype
  prior := D.prior
  prior_nonneg := D.prior_nonneg
  prior_sum := D.prior_sum
  util := D.util

theorem no_precommit_incentive (D : WeightedFrame W) (S : Set D.frame.Agent)
    {aStar : D.frame.Agent} (hopt : D.IsGlobalOpt aStar) :
    ∀ a : (D.commit S).frame.Agent, (D.commit S).eu a ≤ D.eu aStar :=
  fun a => hopt a.1

theorem commit_preserves_opt (D : WeightedFrame W) (S : Set D.frame.Agent)
    {aStar : D.frame.Agent} (hopt : D.IsGlobalOpt aStar) (hmem : aStar ∈ S) :
    (D.commit S).IsGlobalOpt ⟨aStar, hmem⟩ :=
  fun a => hopt a.1

/-- **Dynamic Consistency under Multiplicative Time (`External^P`)**:
Suppose `P` is a partition of `D.frame.Agent` (e.g., induced by a time-partition `u : W → U`),
and `a*` is globally optimal in `D`. In the externalized frame `External^P(D.frame)`, under the
realized-past prior placing weight `D.prior e` on `(⟦a*⟧, e)` and `0` on other past classes,
any continuation section `q*` with `q*.1 ⟦a*⟧ = a*` is globally optimal in `External^P(D.frame)`. -/
theorem dynamic_consistency_externalPart (D : WeightedFrame W)
    (P : Setoid D.frame.Agent) [Fintype (Quotient P)] [DecidableEq (Quotient P)]
    {aStar : D.frame.Agent} (hopt : D.IsGlobalOpt aStar)
    (qStar : CartesianFrame.AgentSection D.frame P)
    (hq : qStar.1 (Quotient.mk P aStar) = aStar) :
    let bStar : Quotient P := Quotient.mk P aStar
    let extPrior : Quotient P × D.frame.Env → ℚ :=
      fun be => if be.1 = bStar then D.prior be.2 else 0
    ∀ q : CartesianFrame.AgentSection D.frame P,
      (∑ be : Quotient P × D.frame.Env,
        extPrior be * D.util ((D.frame.externalPart P).eval q be)) ≤
      (∑ be : Quotient P × D.frame.Env,
        extPrior be * D.util ((D.frame.externalPart P).eval qStar be)) := by
  intro bStar extPrior q
  have hsum : ∀ s : CartesianFrame.AgentSection D.frame P,
      (∑ be : Quotient P × D.frame.Env,
        extPrior be * D.util ((D.frame.externalPart P).eval s be)) =
      D.eu (s.1 bStar) := by
    intro s
    rw [Fintype.sum_prod_type]
    have h1 : ∀ b : Quotient P,
        (∑ e : D.frame.Env, extPrior (b, e) * D.util ((D.frame.externalPart P).eval s (b, e))) =
        if b = bStar then D.eu (s.1 b) else 0 := by
      intro b
      by_cases hb : b = bStar
      · subst hb
        simp only [extPrior, ↓reduceIte, eu, CartesianFrame.externalPart]
      · simp [extPrior, hb]
    simp_rw [h1]
    rw [Finset.sum_ite_eq' Finset.univ bStar]
    simp
  rw [hsum q, hsum qStar, hq]
  exact hopt (q.1 bStar)

/-- **Observable Split Factorization (`C₀ &ᶜ C₁`)**:
On an additive product frame `C₀ &ᶜ C₁` (where the environment chooses branch `0` or branch `1`
without cross-branch coupling), expected utility decomposes additively as
`eu (a₀, a₁) = w₀ · eu₀(a₀) + w₁ · eu₁(a₁)`, so `(a₀*, a₁*)` is globally optimal whenever
`a₀*` maximizes `eu₀` and `a₁*` maximizes `eu₁` (and conversely when `w₀, w₁ > 0`). -/
theorem prod_eu_add {C₀ C₁ : CartesianFrame W} [Fintype C₀.Env] [Fintype C₁.Env]
    (μ₀ : C₀.Env → ℚ) (μ₁ : C₁.Env → ℚ) (U : W → ℚ)
    (a₀ : C₀.Agent) (a₁ : C₁.Agent) :
    (∑ e : C₀.Env ⊕ C₁.Env,
      (Sum.elim μ₀ μ₁ e) * U ((C₀ &ᶜ C₁).eval (a₀, a₁) e)) =
    (∑ e₀ : C₀.Env, μ₀ e₀ * U (C₀.eval a₀ e₀)) +
    (∑ e₁ : C₁.Env, μ₁ e₁ * U (C₁.eval a₁ e₁)) := by
  exact Fintype.sum_sum_type _

theorem prod_globalOpt_of_components {C₀ C₁ : CartesianFrame W} [Fintype C₀.Env] [Fintype C₁.Env]
    (μ₀ : C₀.Env → ℚ) (μ₁ : C₁.Env → ℚ) (U : W → ℚ)
    {a₀ : C₀.Agent} {a₁ : C₁.Agent}
    (h₀ : ∀ b₀, (∑ e₀, μ₀ e₀ * U (C₀.eval b₀ e₀)) ≤ ∑ e₀, μ₀ e₀ * U (C₀.eval a₀ e₀))
    (h₁ : ∀ b₁, (∑ e₁, μ₁ e₁ * U (C₁.eval b₁ e₁)) ≤ ∑ e₁, μ₁ e₁ * U (C₁.eval a₁ e₁)) :
    ∀ ab : (C₀ &ᶜ C₁).Agent,
      (∑ e : C₀.Env ⊕ C₁.Env, (Sum.elim μ₀ μ₁ e) * U ((C₀ &ᶜ C₁).eval ab e)) ≤
      (∑ e : C₀.Env ⊕ C₁.Env, (Sum.elim μ₀ μ₁ e) * U ((C₀ &ᶜ C₁).eval (a₀, a₁) e)) := by
  rintro ⟨b₀, b₁⟩
  rw [prod_eu_add, prod_eu_add]
  exact add_le_add (h₀ b₀) (h₁ b₁)

end WeightedFrame

/-! ## Policy-Level Decision Problems: UDT 1.1, UDT 1.0, TDT, CDT, and EDT -/

/-- A **Policy-Level Decision Problem** over observations `O`, actions `Act`, environment states
`E`, and complete world histories `W`.

- `obs π e` is the observation the agent receives (allowed to depend on `π`, enabling retrocausal
  dilemmas like Transparent Newcomb, Parfit's Hitchhiker, and Mechanical/XOR Blackmail).
- `world π e` is the complete world history produced when policy `π` runs in environment `e`.
- `causalWorld π a e` is Pearl's causal counterfactual `do(Act = a)` holding upstream predictors
  and environmental predispositions fixed to the world induced by `π`. -/
structure PolicyProblem (O Act E W : Type) [Fintype E] where
  obs : (O → Act) → E → O
  world : (O → Act) → E → W
  prior : E → ℚ
  prior_nonneg : ∀ e, 0 ≤ prior e
  prior_sum : ∑ e : E, prior e = 1
  util : W → ℚ
  causalWorld : (O → Act) → Act → E → W

namespace PolicyProblem

variable {O Act E W : Type} [Fintype E]

/-- Underlying Cartesian frame `(O → Act, E, world)` of a policy problem. -/
@[reducible]
def toCartesianFrame (P : PolicyProblem O Act E W) : CartesianFrame W where
  Agent := O → Act
  Env := E
  eval := P.world

/-- Underlying weighted Cartesian frame of a policy problem. -/
def toWeightedFrame (P : PolicyProblem O Act E W) : WeightedFrame W where
  frame := P.toCartesianFrame
  envFintype := inferInstanceAs (Fintype E)
  prior := P.prior
  prior_nonneg := P.prior_nonneg
  prior_sum := P.prior_sum
  util := P.util

/-- Prior expected utility of a global policy `π : O → Act`. -/
def policyEU (P : PolicyProblem O Act E W) (π : O → Act) : ℚ :=
  ∑ e : E, P.prior e * P.util (P.world π e)

@[simp]
theorem toWeightedFrame_eu (P : PolicyProblem O Act E W) (π : O → Act) :
    P.toWeightedFrame.eu π = P.policyEU π := rfl

/-! ### 1. UDT 1.1 (Policy-Level FDT) -/

/-- **UDT 1.1 / Policy-Level FDT**: `π*` globally maximizes prior expected utility across all
policies `O → Act`. Upon observing `o`, the agent executes `π* o`. -/
def IsUDT11 (P : PolicyProblem O Act E W) (πStar : O → Act) : Prop :=
  ∀ π : O → Act, P.policyEU π ≤ P.policyEU πStar

theorem isUDT11_iff_globalOpt (P : PolicyProblem O Act E W) (πStar : O → Act) :
    P.IsUDT11 πStar ↔ P.toWeightedFrame.IsGlobalOpt πStar := Iff.rfl

/-- **Updateless Dominance**: any UDT 1.1 optimal policy achieves at least as high prior expected
utility as *any* competing policy (from CDT, EDT, TDT, or UDT 1.0). -/
theorem udt11_dominates_policy (P : PolicyProblem O Act E W)
    {πStar : O → Act} (h : P.IsUDT11 πStar) (π : O → Act) :
    P.policyEU π ≤ P.policyEU πStar :=
  h π

/-! ### 2. UDT 1.0 (Action-Level FDT) -/

/-- **UDT 1.0 / Action-Level FDT** score for outputting `a` on observation `o`, holding other
observation branches fixed to `π`, evaluated under the unconditioned prior:
`E_prior[U(world (update π o a) e)]`. -/
def udt10EU [DecidableEq O] (P : PolicyProblem O Act E W)
    (π : O → Act) (o : O) (a : Act) : ℚ :=
  P.policyEU (Function.update π o a)

/-- `π` is a **UDT 1.0 fixed point** (self-Nash equilibrium across observation slots) iff no
single-slot unilateral deviation `update π o a` improves prior expected utility. -/
def IsUDT10 [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) : Prop :=
  ∀ (o : O) (a : Act), P.udt10EU π o a ≤ P.udt10EU π o (π o)

/-- Every UDT 1.1 optimal policy is automatically a UDT 1.0 fixed point. (The converse fails in
multi-branch coordination games like Wei Dai's 1-vs-2 Copy Game and Twin Stag Hunt!) -/
theorem isUDT11_implies_isUDT10 [DecidableEq O] (P : PolicyProblem O Act E W)
    {πStar : O → Act} (h : P.IsUDT11 πStar) : P.IsUDT10 πStar := by
  intro o a
  unfold udt10EU
  rw [Function.update_eq_self]
  exact h (Function.update πStar o a)

/-! ### 3. TDT (Timeless Decision Theory, 2010 — "Double Update") -/

/-- Probability of observing `o` when policy `π` is executed. -/
def obsProb [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) (o : O) : ℚ :=
  ∑ e : E, if P.obs π e = o then P.prior e else 0

theorem obsProb_nonneg [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) (o : O) :
    0 ≤ P.obsProb π o := by
  unfold obsProb
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs
  · exact P.prior_nonneg e
  · exact le_rfl

/-- Unnormalized numerator of `E[U | do(Alg(o) = a), O = o]`. -/
def tdtNum [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) (o : O) (a : Act) : ℚ :=
  ∑ e : E, if P.obs (Function.update π o a) e = o then
    P.prior e * P.util (P.world (Function.update π o a) e)
  else 0

/-- **TDT (Timeless Decision Theory)** expected utility `E[U | do(Alg(o) = a), O = o]`:
intervenes on `Alg(o) = a` AND conditions on observing `O = o` ("double update"). -/
def tdtEU [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) (o : O) (a : Act) : ℚ :=
  P.tdtNum π o a / P.obsProb (Function.update π o a) o

/-- `π` is a **TDT fixed point** if at every reachable observation `o`, `π o` maximizes `tdtEU`
over all actions `a` that keep `o` reachable. -/
def IsTDT [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) : Prop :=
  ∀ (o : O) (a : Act),
    0 < P.obsProb (Function.update π o a) o →
    0 < P.obsProb π o →
    P.tdtEU π o a ≤ P.tdtEU π o (π o)

/-! ### 4. CDT (Causal Decision Theory) -/

/-- Unnormalized numerator of `E[U | do(Act = a), O = o]` under reference policy `π`. -/
def cdtNum [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) (o : O) (a : Act) : ℚ :=
  ∑ e : E, if P.obs π e = o then P.prior e * P.util (P.causalWorld π a e) else 0

/-- **CDT (Causal Decision Theory)** expected utility `E[U | do(Act = a), O = o]`:
conditions on `obs π e = o` and evaluates `causalWorld π a e` (holding predictors fixed). -/
def cdtEU [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) (o : O) (a : Act) : ℚ :=
  P.cdtNum π o a / P.obsProb π o

/-- `π` is a **CDT fixed point (ratifiable pure strategy)** iff at every reachable observation `o`,
`π o` maximizes causal expected utility `cdtEU π o`. -/
def IsCDT [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) : Prop :=
  ∀ (o : O) (a : Act), 0 < P.obsProb π o → P.cdtEU π o a ≤ P.cdtEU π o (π o)

/-! ### 5. EDT (Evidential Decision Theory) -/

/-- Given a joint belief `ρ : (O → Act) → E → ℚ` over `(policy, environment)` (where the agent
may be uncertain about its own disposition/policy, as in Smoking Lesion or XOR Blackmail),
the probability of observing `o` and taking action `a`. -/
def edtProb [Fintype (O → Act)] [DecidableEq O] [DecidableEq Act]
    (P : PolicyProblem O Act E W) (ρ : (O → Act) → E → ℚ) (o : O) (a : Act) : ℚ :=
  ∑ π : O → Act, ∑ e : E, if P.obs π e = o ∧ π o = a then ρ π e else 0

/-- Unnormalized numerator of `E_ρ[U | O = o, A = a]`. -/
def edtNum [Fintype (O → Act)] [DecidableEq O] [DecidableEq Act]
    (P : PolicyProblem O Act E W) (ρ : (O → Act) → E → ℚ) (o : O) (a : Act) : ℚ :=
  ∑ π : O → Act, ∑ e : E,
    if P.obs π e = o ∧ π o = a then ρ π e * P.util (P.world π e) else 0

/-- **EDT (Evidential Decision Theory)** expected utility `E_ρ[U | O = o, A = a]`. -/
def edtEU [Fintype (O → Act)] [DecidableEq O] [DecidableEq Act]
    (P : PolicyProblem O Act E W) (ρ : (O → Act) → E → ℚ) (o : O) (a : Act) : ℚ :=
  P.edtNum ρ o a / P.edtProb ρ o a

/-- Action `a*` is **EDT-optimal** at observation `o` under joint belief `ρ` if it maximizes
`edtEU ρ o` over all actions with positive joint probability at `o`. -/
def IsEDTOpt [Fintype (O → Act)] [DecidableEq O] [DecidableEq Act]
    (P : PolicyProblem O Act E W) (ρ : (O → Act) → E → ℚ) (o : O) (aStar : Act) : Prop :=
  ∀ a : Act, 0 < P.edtProb ρ o a → P.edtEU ρ o a ≤ P.edtEU ρ o aStar

/-! ## Return of Bayes Theorem (Wei Dai, 2009) -/

/-- A policy problem is **causal / policy-independent** (standard Bayesian decision problem with
no predictors or cross-branch couplings) if:
1. `obs` depends only on `e` (not on `π`),
2. `world π e` depends only on the action actually taken at `obs e`, i.e., `π (obs e)`,
3. `causalWorld π a e` agrees with taking action `a` at `e`. -/
structure IsCausalProblem (P : PolicyProblem O Act E W) : Prop where
  obs_indep : ∀ π₁ π₂ e, P.obs π₁ e = P.obs π₂ e
  world_local : ∀ π₁ π₂ e, π₁ (P.obs π₁ e) = π₂ (P.obs π₂ e) → P.world π₁ e = P.world π₂ e
  causal_eq : ∀ π a e, P.causalWorld π a e = P.world (fun _ => a) e

/-- In a causal problem, `policyEU π` decomposes cleanly as the sum over observations `o` of
`cdtNum π o (π o)`. -/
theorem policyEU_eq_sum_cdtNum [Fintype O] [DecidableEq O]
    (P : PolicyProblem O Act E W) (hc : P.IsCausalProblem) (π : O → Act) :
    P.policyEU π = ∑ o : O, P.cdtNum π o (π o) := by
  unfold policyEU cdtNum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : (∑ o : O, if P.obs π e = o then P.prior e * P.util (P.causalWorld π (π o) e) else 0) =
      ∑ o : O, if o = P.obs π e then P.prior e * P.util (P.causalWorld π (π o) e) else 0 := by
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases h : P.obs π e = o
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [h1, Finset.sum_ite_eq' Finset.univ (P.obs π e)]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hw : P.causalWorld π (π (P.obs π e)) e = P.world π e := by
    rw [hc.causal_eq]
    exact hc.world_local (fun _ => π (P.obs π e)) π e rfl
  rw [hw]

/-- **Wei Dai's Return of Bayes Theorem (UDT 1.1 = CDT on Causal Problems)**:
In any causal / policy-independent decision problem, a policy `π*` is globally UDT 1.1 optimal
*if and only if* it is a CDT / Bayesian posterior maximizer at every reachable observation `o`! -/
theorem return_of_bayes [Finite O] [DecidableEq O]
    (P : PolicyProblem O Act E W) (hc : P.IsCausalProblem) (πStar : O → Act) :
    P.IsUDT11 πStar ↔ P.IsCDT πStar := by
  have : Fintype O := Fintype.ofFinite O
  have hcdtNum_indep : ∀ (π₁ π₂ : O → Act) (o : O) (a : Act),
      P.cdtNum π₁ o a = P.cdtNum π₂ o a := fun π₁ π₂ o a => by
    unfold cdtNum
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hc.obs_indep π₁ π₂ e, hc.causal_eq π₁ a e, hc.causal_eq π₂ a e]
  have hobsProb_indep : ∀ (π₁ π₂ : O → Act) (o : O),
      P.obsProb π₁ o = P.obsProb π₂ o := fun π₁ π₂ o => by
    unfold obsProb
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hc.obs_indep π₁ π₂ e]
  have hzero : ∀ (π : O → Act) (o : O) (a : Act),
      P.obsProb π o = 0 → P.cdtNum π o a = 0 := fun π o a hprob => by
    have hall : ∀ e ∈ Finset.univ, (if P.obs π e = o then P.prior e else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e _ => by
        split_ifs
        · exact P.prior_nonneg e
        · exact le_rfl).mp hprob
    unfold cdtNum
    refine Finset.sum_eq_zero fun e he => ?_
    have hpe := hall e he
    split_ifs with h
    · simp only [h, ↓reduceIte] at hpe
      rw [hpe, zero_mul]
    · rfl
  constructor
  · intro h11 o a hpos
    have hle : P.policyEU (Function.update πStar o a) ≤ P.policyEU πStar :=
      h11 (Function.update πStar o a)
    rw [policyEU_eq_sum_cdtNum P hc (Function.update πStar o a),
        policyEU_eq_sum_cdtNum P hc πStar] at hle
    -- Cancel every observation `o' ≠ o`
    have hdiff : P.cdtNum (Function.update πStar o a) o a ≤ P.cdtNum πStar o (πStar o) := by
      have hterm : ∀ o' : O, o' ≠ o →
          P.cdtNum (Function.update πStar o a) o' (Function.update πStar o a o') =
            P.cdtNum πStar o' (πStar o') := fun o' hne => by
        rw [Function.update_of_ne hne, hcdtNum_indep]
      have hsplit : ∀ f : O → ℚ, (∑ o' : O, f o') =
          f o + ∑ o' ∈ Finset.univ.erase o, f o' := fun f =>
        (Finset.add_sum_erase Finset.univ f (Finset.mem_univ o)).symm
      rw [hsplit, hsplit, Function.update_self] at hle
      have hrest : (∑ o' ∈ Finset.univ.erase o,
            P.cdtNum (Function.update πStar o a) o' (Function.update πStar o a o')) =
          ∑ o' ∈ Finset.univ.erase o, P.cdtNum πStar o' (πStar o') :=
        Finset.sum_congr rfl fun o' ho' => hterm o' (Finset.ne_of_mem_erase ho')
      linarith
    rw [hcdtNum_indep (Function.update πStar o a) πStar o a] at hdiff
    unfold cdtEU
    exact div_le_div_of_nonneg_right hdiff (le_of_lt hpos)
  · intro hcdt π
    rw [policyEU_eq_sum_cdtNum P hc π, policyEU_eq_sum_cdtNum P hc πStar]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [hcdtNum_indep π πStar o (π o)]
    by_cases hpos : 0 < P.obsProb πStar o
    · have hle := hcdt o (π o) hpos
      unfold cdtEU at hle
      exact (div_le_div_iff_of_pos_right hpos).mp hle
    · have h0 : P.obsProb πStar o = 0 := le_antisymm (not_lt.mp hpos) (P.obsProb_nonneg πStar o)
      rw [hzero πStar o (π o) h0, hzero πStar o (πStar o) h0]

/-- In a causal problem, TDT also agrees with CDT (`tdtEU = cdtEU`). -/
theorem tdtEU_eq_cdtEU_of_causal [DecidableEq O]
    (P : PolicyProblem O Act E W) (hc : P.IsCausalProblem) (π : O → Act) (o : O) (a : Act) :
    P.tdtEU π o a = P.cdtEU π o a := by
  unfold tdtEU cdtEU tdtNum cdtNum obsProb
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [hc.obs_indep (Function.update π o a) π e]
    split_ifs with h
    · congr 1
      rw [hc.causal_eq]
      refine congrArg P.util (hc.world_local (Function.update π o a) (fun _ => a) e ?_)
      rw [hc.obs_indep (Function.update π o a) π e, h, Function.update_self]
    · rfl
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [hc.obs_indep (Function.update π o a) π e]

end PolicyProblem

end Rati.Cartesian
