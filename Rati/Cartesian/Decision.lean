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

This module equips Cartesian frames with `ℚ`-valued priors and utilities, and builds a complete
policy-level decision theory stack on top of `Rati.Cartesian`:

1. **Weighted Cartesian Frames (`WeightedFrame W`)**:
   - `eu`, `IsGlobalOpt`, `exists_eq_eu_of_hom` (morphisms = agent strength),
     `no_precommit_incentive`, `dynamic_consistency_externalPart` (multiplicative time), and
     `prod_globalOpt_of_components` (observable split `C₀ &ᶜ C₁`).
2. **Policy-Level Decision Problems (`PolicyProblem O Act E W`)**:
   - Unified exact definitions of **UDT 1.1** (`IsUDT11`), **UDT 1.0 / Action-FDT** (`IsUDT10`),
     **TDT** (`IsTDT`, double-update conditioning on `obs (update π o a) e = o`), **CDT** (`IsCDT`),
     and **EDT** (`IsEDTOpt`).
   - `isUDT11_implies_isUDT10`, `udt11_dominates_policy`, and **Wei Dai's Return of Bayes Theorem**
     (`return_of_bayes`: on any causal problem, `IsUDT11 π* ↔ IsCDT π*` and `tdtEU = cdtEU`).
3. **Predictor-Factored Structural Causal Models (`StructuralModel O Act P E W`)**:
   - Separates exogenous state `E`, predictor output `pred : (O → Act) → E → P`, observation
     `obsOf : P → E → O`, and outcome `outcome : E → P → Act → W`.
   - Automatically derives BOTH actual execution `world` AND Pearl's `do(Act = a)` surgery
     `causalWorld` from the single underlying mechanism (`toPolicyProblem`), with
     `isCausalProblem_of_pred_indep`.
4. **Cartesian `Obs(C)` Bridge (`causal_obs_mem_Obs`)**:
   - Proves that in any causal problem whose worlds record observations (`worldObs`), every
     observation event `S_T = {w | worldObs w ∈ T}` belongs to `Obs P.toCartesianFrame`
     (so `C ≃ᶜ C₀ &ᶜ C₁` and Bayesian updating is lossless!). Conversely, cross-branch predictors
     (like Counterfactual Mugging in `Dilemmas.lean`) break `S ∈ Obs C`.
5. **Mixed Policies (`MixedPolicy O Act`) & Joyce-Ratified Mixed CDT (`IsRatifiedMixedCDT`)**:
   - General `ℚ`-valued behavioral policies, **Extreme-Point Theorem**
     (`pure_achieves_mixed_opt_of_causal`: pure UDT 1.1 achieves the mixed optimum on any causal
     problem, contrasting with nonlinear imperfect-recall games like Absent-Minded Driver), and
     general Joyce ratification for mixed CDT.
6. **2-Stage Precommitment & Dynamic Inconsistency (`precommit_willingness_to_pay`)**:
   - Any agent whose `t = 1` rule plays a suboptimal policy `π_sub` (`policyEU π_sub < policyEU π*`)
     strictly prefers to pay a positive cost `c > 0` at `t = 0` to bind itself to `π*`, whereas
     UDT 1.1 has **zero willingness to pay for precommitment**.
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
`D.frame.restrictAgent S` can never improve upon a globally optimal policy `a*`. -/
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
If `a*` is globally optimal in `D`, then in the externalized frame `External^P(D.frame)` under
the realized-past prior on `(⟦a*⟧, e)`, any continuation section `q*` with `q*.1 ⟦a*⟧ = a*`
remains globally optimal. -/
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
On an additive product frame `C₀ &ᶜ C₁`, expected utility decomposes additively. -/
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
`E`, and complete world histories `W`. -/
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
policies `O → Act`. -/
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
observation branches fixed to `π`, evaluated under the unconditioned prior. -/
def udt10EU [DecidableEq O] (P : PolicyProblem O Act E W)
    (π : O → Act) (o : O) (a : Act) : ℚ :=
  P.policyEU (Function.update π o a)

/-- `π` is a **UDT 1.0 fixed point** (self-Nash equilibrium across observation slots) iff no
single-slot unilateral deviation `update π o a` improves prior expected utility. -/
def IsUDT10 [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) : Prop :=
  ∀ (o : O) (a : Act), P.udt10EU π o a ≤ P.udt10EU π o (π o)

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

/-- **TDT (Timeless Decision Theory)** expected utility `E[U | do(Alg(o) = a), O = o]`. -/
def tdtEU [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) (o : O) (a : Act) : ℚ :=
  P.tdtNum π o a / P.obsProb (Function.update π o a) o

/-- `π` is a **TDT fixed point** if at every reachable observation `o`, `π o` maximizes `tdtEU`. -/
def IsTDT [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) : Prop :=
  ∀ (o : O) (a : Act),
    0 < P.obsProb (Function.update π o a) o →
    0 < P.obsProb π o →
    P.tdtEU π o a ≤ P.tdtEU π o (π o)

/-! ### 4. CDT (Causal Decision Theory) -/

/-- Unnormalized numerator of `E[U | do(Act = a), O = o]` under reference policy `π`. -/
def cdtNum [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) (o : O) (a : Act) : ℚ :=
  ∑ e : E, if P.obs π e = o then P.prior e * P.util (P.causalWorld π a e) else 0

/-- **CDT (Causal Decision Theory)** expected utility `E[U | do(Act = a), O = o]`. -/
def cdtEU [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) (o : O) (a : Act) : ℚ :=
  P.cdtNum π o a / P.obsProb π o

/-- `π` is a **CDT fixed point (ratifiable pure strategy)** iff at every reachable observation `o`,
`π o` maximizes causal expected utility `cdtEU π o`. -/
def IsCDT [DecidableEq O] (P : PolicyProblem O Act E W) (π : O → Act) : Prop :=
  ∀ (o : O) (a : Act), 0 < P.obsProb π o → P.cdtEU π o a ≤ P.cdtEU π o (π o)

/-! ### 5. EDT (Evidential Decision Theory) -/

/-- Joint probability of observing `o` and taking action `a` under `ρ : (O → Act) → E → ℚ`. -/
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

/-- Action `a*` is **EDT-optimal** at observation `o` under joint belief `ρ`. -/
def IsEDTOpt [Fintype (O → Act)] [DecidableEq O] [DecidableEq Act]
    (P : PolicyProblem O Act E W) (ρ : (O → Act) → E → ℚ) (o : O) (aStar : Act) : Prop :=
  ∀ a : Act, 0 < P.edtProb ρ o a → P.edtEU ρ o a ≤ P.edtEU ρ o aStar

/-! ## Return of Bayes Theorem (Wei Dai, 2009) -/

/-- A policy problem is **causal / policy-independent** (standard Bayesian decision problem with
no predictors or cross-branch couplings). -/
structure IsCausalProblem (P : PolicyProblem O Act E W) : Prop where
  obs_indep : ∀ π₁ π₂ e, P.obs π₁ e = P.obs π₂ e
  world_local : ∀ π₁ π₂ e, π₁ (P.obs π₁ e) = π₂ (P.obs π₂ e) → P.world π₁ e = P.world π₂ e
  causal_eq : ∀ π a e, P.causalWorld π a e = P.world (fun _ => a) e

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
*if and only if* it is a CDT / Bayesian posterior maximizer at every reachable observation `o`. -/
theorem return_of_bayes [Finite O] [DecidableEq O]
    (P : PolicyProblem O Act E W) (hc : P.IsCausalProblem) (πStar : O → Act) :
    P.IsUDT11 πStar ↔ P.IsCDT πStar := by
  have : Fintype O := Fintype.ofFinite O
  have hcdtNum_indep : ∀ (π₁ π₂ : O → Act) (o : O) (a : Act),
      P.cdtNum π₁ o a = P.cdtNum π₂ o a := fun π₁ π₂ o a => by
    unfold cdtNum
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hc.obs_indep π₁ π₂ e, hc.causal_eq π₁ a e, hc.causal_eq π₂ a e]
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

/-! ## Bridge Between Branch A (`Obs(C)`) and Branch B (`IsCausalProblem`) -/

/-- **Cartesian Observability Bridge Theorem**:
In any causal (policy-independent) problem whose world histories record the received observation
(`worldObs (P.world π e) = P.obs π e`), *every* set of observations `T : Set O` induces a
Cartesian observable event `S_T = {w | worldObs w ∈ T} ∈ Obs P.toCartesianFrame`!

Combined with `obs_eq_obsMatrix`, this gives `P.toCartesianFrame ≃ᶜ C₀ &ᶜ C₁` — showing why
additive updating (`Assume`) is lossless and dynamically consistent on causal problems, while
cross-branch predictors break `S ∈ Obs C` (proved for Counterfactual Mugging in `Dilemmas.lean`). -/
theorem causal_obs_mem_Obs (P : PolicyProblem O Act E W) (hc : P.IsCausalProblem)
    (worldObs : W → O) (hrec : ∀ π e, worldObs (P.world π e) = P.obs π e) (T : Set O) :
    {w : W | worldObs w ∈ T} ∈ P.toCartesianFrame.Obs := by
  classical
  rw [CartesianFrame.obs_eq_obsMatrix]
  intro π₀ π₁
  let π : O → Act := fun o => if o ∈ T then π₀ o else π₁ o
  refine ⟨π, fun e => ?_⟩
  change (worldObs (P.world π e) ∈ T → P.world π e = P.world π₀ e) ∧
         (worldObs (P.world π e) ∉ T → P.world π e = P.world π₁ e)
  rw [hrec π e]
  constructor
  · intro hin
    refine hc.world_local π π₀ e ?_
    rw [hc.obs_indep π π₀ e]
    have hπ : π (P.obs π₀ e) = π₀ (P.obs π₀ e) := by
      simp only [π, ← hc.obs_indep π π₀ e, hin, ↓reduceIte]
    exact hπ
  · intro hout
    refine hc.world_local π π₁ e ?_
    rw [hc.obs_indep π π₁ e]
    have hπ : π (P.obs π₁ e) = π₁ (P.obs π₁ e) := by
      simp only [π, ← hc.obs_indep π π₁ e, hout, ↓reduceIte]
    exact hπ

end PolicyProblem

/-! ## Predictor-Factored Structural Causal Models (Deriving `causalWorld` Automatically) -/

/-- A **Predictor-Factored Structural Causal Model (SCM)** over observations `O`, actions `Act`,
predictor outputs `P`, exogenous states `E`, and world histories `W`.

Unlike a raw `PolicyProblem`, there is NO hand-entered `causalWorld` field:
- `pred π e` models any upstream predictor/simulator/twin inspecting the agent's policy `π`,
- `obsOf p e` determines the observation received by the agent,
- `outcome e p a` determines the world history from `(exogenous state, predictor output, action)`.

Both actual execution (`world`) and Pearl's `do(Act = a)` surgical intervention (`causalWorld`)
are **derived automatically** from this single structural mechanism! -/
structure StructuralModel (O Act P E W : Type) [Fintype E] where
  pred : (O → Act) → E → P
  obsOf : P → E → O
  outcome : E → P → Act → W
  prior : E → ℚ
  prior_nonneg : ∀ e, 0 ≤ prior e
  prior_sum : ∑ e : E, prior e = 1
  util : W → ℚ

namespace StructuralModel

variable {O Act P E W : Type} [Fintype E]

/-- Derive a `PolicyProblem` from a `StructuralModel`:
- `obs π e := obsOf (pred π e) e`
- `world π e := outcome e (pred π e) (π (obs π e))`
- `causalWorld π a e := outcome e (pred π e) a` (Pearl's `do(Act = a)` cutting arrows to `Act`). -/
def toPolicyProblem (M : StructuralModel O Act P E W) : PolicyProblem O Act E W where
  obs π e := M.obsOf (M.pred π e) e
  world π e := M.outcome e (M.pred π e) (π (M.obsOf (M.pred π e) e))
  prior := M.prior
  prior_nonneg := M.prior_nonneg
  prior_sum := M.prior_sum
  util := M.util
  causalWorld π a e := M.outcome e (M.pred π e) a

/-- If the predictor does not depend on the agent's policy `π`, the derived `PolicyProblem` is
automatically causal (`IsCausalProblem`), so UDT 1.1 = CDT = TDT by `return_of_bayes`. -/
theorem isCausalProblem_of_pred_indep (M : StructuralModel O Act P E W)
    (hind : ∀ π₁ π₂ e, M.pred π₁ e = M.pred π₂ e) :
    M.toPolicyProblem.IsCausalProblem where
  obs_indep π₁ π₂ e := by
    change M.obsOf (M.pred π₁ e) e = M.obsOf (M.pred π₂ e) e
    rw [hind π₁ π₂ e]
  world_local π₁ π₂ e h := by
    change M.outcome e (M.pred π₁ e) (π₁ (M.obsOf (M.pred π₁ e) e)) =
      M.outcome e (M.pred π₂ e) (π₂ (M.obsOf (M.pred π₂ e) e))
    change π₁ (M.obsOf (M.pred π₁ e) e) = π₂ (M.obsOf (M.pred π₂ e) e) at h
    rw [h, hind π₁ π₂ e]
  causal_eq π a e := by
    change M.outcome e (M.pred π e) a = M.outcome e (M.pred (fun _ => a) e) a
    rw [hind π (fun _ => a) e]

end StructuralModel

/-! ## Mixed Policies, Extreme-Point Theorem, and Joyce-Ratified Mixed CDT -/

/-- A **behavioral mixed policy** `σ : O → Δ(Act)` assigning a `ℚ`-valued probability distribution
over actions at each observation `o`. -/
structure MixedPolicy (O Act : Type) [Fintype Act] where
  prob : O → Act → ℚ
  nonneg : ∀ o a, 0 ≤ prob o a
  sum_one : ∀ o, ∑ a : Act, prob o a = 1

namespace MixedPolicy

variable {O Act : Type} [Fintype Act]

/-- Embed a deterministic (pure) policy `π : O → Act` as a degenerate `MixedPolicy`. -/
def pure [DecidableEq Act] (π : O → Act) : MixedPolicy O Act where
  prob o a := if a = π o then 1 else 0
  nonneg o a := by split_ifs <;> norm_num
  sum_one o := by
    rw [Finset.sum_ite_eq' Finset.univ (π o)]
    simp

/-- Mixed expected utility in a causal / action-linear `PolicyProblem`:
at each environment `e`, the agent draws action `a ~ σ.prob (obs e)` and obtains `causalWorld`. -/
def causalMixedEU {E W : Type} [Fintype E]
    (P : PolicyProblem O Act E W) (πRef : O → Act) (σ : MixedPolicy O Act) : ℚ :=
  ∑ e : E, P.prior e * ∑ a : Act, σ.prob (P.obs πRef e) a * P.util (P.causalWorld πRef a e)

/-- On a causal problem, `causalMixedEU` of a pure policy equals `policyEU`. -/
theorem causalMixedEU_pure {E W : Type} [Fintype E] [DecidableEq Act]
    (P : PolicyProblem O Act E W) (hc : P.IsCausalProblem) (π : O → Act) :
    causalMixedEU P π (pure π) = P.policyEU π := by
  unfold causalMixedEU PolicyProblem.policyEU
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  have h1 : (∑ a : Act, (pure π).prob (P.obs π e) a * P.util (P.causalWorld π a e)) =
      ∑ a : Act, if a = π (P.obs π e) then P.util (P.causalWorld π a e) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [pure]
    split_ifs <;> simp
  rw [h1, Finset.sum_ite_eq' Finset.univ (π (P.obs π e))]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [hc.causal_eq]
  exact congrArg P.util (hc.world_local (fun _ => π (P.obs π e)) π e rfl)

/-- **Pure-vs-Mixed Extreme-Point Theorem (Causal Linearity)**:
In any causal problem, a pure UDT 1.1 optimal policy `π*` achieves expected utility at least as
high as *every* mixed policy `σ : MixedPolicy O Act`!
(This contrasts sharply with nonlinear imperfect-recall games like the Absent-Minded Driver,
where mixed UDT 1.1 `p = 2/3` strictly outperforms every pure policy: `4/3 > 1`.) -/
theorem pure_achieves_mixed_opt_of_causal {E W : Type} [Fintype E] [Finite O]
    (P : PolicyProblem O Act E W) (hc : P.IsCausalProblem)
    {πStar : O → Act} (hopt : P.IsUDT11 πStar) (σ : MixedPolicy O Act) :
    causalMixedEU P πStar σ ≤ P.policyEU πStar := by
  classical
  have : Fintype O := Fintype.ofFinite O
  have hcdt : P.IsCDT πStar := (P.return_of_bayes hc πStar).mp hopt
  have hmix_eq : causalMixedEU P πStar σ =
      ∑ o : O, ∑ a : Act, σ.prob o a * P.cdtNum πStar o a := by
    unfold causalMixedEU PolicyProblem.cdtNum
    have hrhs : ∀ o : O,
        (∑ a : Act, σ.prob o a *
          ∑ e : E, if P.obs πStar e = o then P.prior e * P.util (P.causalWorld πStar a e) else 0) =
        ∑ e : E, if P.obs πStar e = o then
          P.prior e * ∑ a : Act, σ.prob o a * P.util (P.causalWorld πStar a e) else 0 := by
      intro o
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases ho : P.obs πStar e = o
      · simp only [ho, ↓reduceIte]
        refine Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
      · simp [ho]
    simp_rw [hrhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hswap : (∑ o : O, if P.obs πStar e = o then
        P.prior e * ∑ a : Act, σ.prob o a * P.util (P.causalWorld πStar a e) else 0) =
        ∑ o : O, if o = P.obs πStar e then
          P.prior e * ∑ a : Act, σ.prob o a * P.util (P.causalWorld πStar a e) else 0 := by
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases h : P.obs πStar e = o
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hswap, Finset.sum_ite_eq' Finset.univ (P.obs πStar e)]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [hmix_eq, P.policyEU_eq_sum_cdtNum hc πStar]
  refine Finset.sum_le_sum fun o _ => ?_
  have hbound : ∀ a : Act, P.cdtNum πStar o a ≤ P.cdtNum πStar o (πStar o) := fun a => by
    by_cases hpos : 0 < P.obsProb πStar o
    · have hle := hcdt o a hpos
      unfold PolicyProblem.cdtEU at hle
      exact (div_le_div_iff_of_pos_right hpos).mp hle
    · have h0 : P.obsProb πStar o = 0 :=
        le_antisymm (not_lt.mp hpos) (P.obsProb_nonneg πStar o)
      have hzero : ∀ b : Act, P.cdtNum πStar o b = 0 := fun b => by
        have hall : ∀ e ∈ Finset.univ, (if P.obs πStar e = o then P.prior e else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun e _ => by
            split_ifs
            · exact P.prior_nonneg e
            · exact le_rfl).mp h0
        unfold PolicyProblem.cdtNum
        refine Finset.sum_eq_zero fun e he => ?_
        have hpe := hall e he
        split_ifs with h
        · simp only [h, ↓reduceIte] at hpe; rw [hpe, zero_mul]
        · rfl
      rw [hzero a, hzero (πStar o)]
  calc (∑ a : Act, σ.prob o a * P.cdtNum πStar o a)
      ≤ ∑ a : Act, σ.prob o a * P.cdtNum πStar o (πStar o) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbound a) (σ.nonneg o a)
    _ = (∑ a : Act, σ.prob o a) * P.cdtNum πStar o (πStar o) := (Finset.sum_mul _ _ _).symm
    _ = P.cdtNum πStar o (πStar o) := by rw [σ.sum_one o, one_mul]

/-- **Joyce-Ratified Mixed CDT** (for single-observation problems `O = Unit`):
Given a mixed strategy `σ : MixedPolicy Unit Act`, the causal expected utility of action `a`
when the agent believes its own action (and hence the predictor's belief) is drawn from `σ` is
`∑ a_ref, σ.prob () a_ref * cdtEU (fun _ => a_ref) () a`. -/
def ratifiedCDTEU {E W : Type} [Fintype E]
    (P : PolicyProblem Unit Act E W) (σ : MixedPolicy Unit Act) (a : Act) : ℚ :=
  ∑ aRef : Act, σ.prob () aRef * P.cdtEU (fun _ => aRef) () a

/-- A mixed strategy `σ` is **Joyce-ratifiable** in `P` iff every action in the support of `σ`
(`0 < σ.prob () a`) maximizes `ratifiedCDTEU P σ` over all actions `Act`. -/
def IsRatifiedMixedCDT {E W : Type} [Fintype E]
    (P : PolicyProblem Unit Act E W) (σ : MixedPolicy Unit Act) : Prop :=
  ∀ a : Act, 0 < σ.prob () a → ∀ a' : Act, ratifiedCDTEU P σ a' ≤ ratifiedCDTEU P σ a

end MixedPolicy

/-! ## 2-Stage Precommitment Wrapper & General Dynamic Inconsistency -/

/-- **2-Stage Precommitment Stage** (`t = 0` commit vs. stay free, before `t = 1` execution of `P`):
At `t = 0`, the agent may either:
- `true` (**Precommit**): pay a commitment cost `cost > 0` to lock its `t = 1` self into `πTarget`,
- `false` (**Stay Free**): pay `0` and let its `t = 1` self execute `πDefault`. -/
def precommitStageEU {O Act E W : Type} [Fintype E]
    (P : PolicyProblem O Act E W) (πTarget πDefault : O → Act) (cost : ℚ)
    (commit : Bool) : ℚ :=
  if commit then P.policyEU πTarget - cost else P.policyEU πDefault

/-- **Dynamic Inconsistency Theorem (Positive Willingness to Pay for Precommitment)**:
Whenever an agent's `t = 1` decision rule outputs a strictly suboptimal policy `πDefault`
(`P.policyEU πDefault < P.policyEU πTarget`), for every commitment fee
`0 < cost < P.policyEU πTarget - P.policyEU πDefault`, the agent at `t = 0` strictly prefers to
**pay to bind itself** to `πTarget` rather than trust its `t = 1` self! -/
theorem precommit_strict_willingness_to_pay {O Act E W : Type} [Fintype E]
    (P : PolicyProblem O Act E W) {πTarget πDefault : O → Act} {cost : ℚ}
    (hcost : cost < P.policyEU πTarget - P.policyEU πDefault) :
    precommitStageEU P πTarget πDefault cost false <
      precommitStageEU P πTarget πDefault cost true := by
  unfold precommitStageEU
  simp only [Bool.false_eq_true, ↓reduceIte]
  linarith

/-- **Dynamic Consistency of UDT 1.1 (Zero Willingness to Pay for Precommitment)**:
If the agent uses UDT 1.1 at `t = 1` (`P.IsUDT11 πStar`), then for *every* target policy
`πTarget` and *every* positive commitment fee `0 < cost`, precommitting is strictly worse than
staying free — UDT 1.1 never pays for precommitment! -/
theorem udt11_zero_willingness_to_pay {O Act E W : Type} [Fintype E]
    (P : PolicyProblem O Act E W) {πStar : O → Act} (h11 : P.IsUDT11 πStar)
    (πTarget : O → Act) {cost : ℚ} (hcost : 0 < cost) :
    precommitStageEU P πTarget πStar cost true <
      precommitStageEU P πTarget πStar cost false := by
  unfold precommitStageEU
  simp only [↓reduceIte, Bool.false_eq_true]
  have hle := h11 πTarget
  linarith

end Rati.Cartesian
