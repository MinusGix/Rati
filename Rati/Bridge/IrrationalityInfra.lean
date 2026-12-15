/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Bellman
import Rati.Irrationality.Quantilization
import Rati.Irrationality.Identifiability
import Rati.Cartesian.InfraBayesian
import Rati.LogicalInduction.InfraStochastic

/-!
# Bridge: Factored Bellman Algebra, Quantilization, and `ℚ`-Exact Infra-Bayesianism

Connects the factored Bellman algebra and quantilization theory (`Rati.Irrationality`) directly to
the `ℝ`-free finite `sa`-measure and infra-distribution theory (`Rati.Cartesian.InfraBayesian`,
`Rati.LogicalInduction.InfraStochastic`), completely over `ℚ`:

## Main definitions & results

1. **§1 Exact Embedding `ProbDist S ℚ ↪ AMeasure S ↪ InfraDist S`**:
   * `probDistToAMeasure`, `probDistToAMeasure_eval`, `probDistToAMeasure_mass`,
     `probDistToAMeasure_isProb`, `probDistToAMeasure_injective`.
   * `probDistToInfraDist` (singleton `Fin 1` family), `probDistToInfraDist_eval`,
     `probDistToInfraDist_mass`, `probDistToInfraDist_injective`.
2. **§2 Infra-Bayesian Bellman Slot (`withInfraChanceEval`) & Composable Quantilization**:
   * `infraChanceEval`, `withInfraChanceEval`, `withInfraChanceEval_id` (recovers standard
     `ProbDist.expect`, `qVal`, and `bellmanOp` under `probDistToInfraDist`).
   * `withInfraChanceEval_isMonotone`: preserves `BellmanSpec.IsMonotone` for *every*
     infra-Bayesian warp `ProbDist S ℚ → InfraDist S`.
   * `withInfraChanceEval_isLipschitz`: preserves `BellmanSpec.IsLipschitz L` for every
     sub-unit `sa`-measure warp (`mass ≤ 1`, even with arbitrary affine offsets `b : ℚ`).
   * `infraChanceEval_shiftEquiv`, `infra_qVal_pbrs`, `infra_bellmanOp_pbrs`,
     `infra_valueIter_pbrs`, `infra_horizonPolicy_pbrs`: exact PBRS value-shift and policy
     invariance for unit-mass Knightian/credal Bellman operators.
   * `withInfraQuantilizer`, `withInfraQuantilizer_isMonotone`,
     `withInfraQuantilizer_isLipschitz`: composable Knightian uncertainty + Taylor quantilization
     preserving both monotonicity and `γ`-Lipschitz contractivity over `ℚ`.
3. **§3 Concrete `ε`-Contamination Knightian Risk (`epsContamInfra`, `withEpsContamRisk`)**:
   * `epsContamInfra`: finite crisp credal set `{(1 - ε) * d + ε * dirac s | s : S}` with exact
     unit mass (`epsContamInfra_mass`) and closed-form Hurwicz/worst-case mixture
     `epsContamInfra_eval_eq`: `(1 - ε) * d.expect u + ε * finMin u`.
   * `epsContamInfra_le_expect`, `epsContamInfra_eval_zero`, `epsContamInfra_eval_one`,
     `epsContamInfra_anti_eps`.
   * `withEpsContamRisk`, `withEpsContamRisk_isMonotone`, `withEpsContamRisk_isLipschitz`,
     and `withEpsContamRisk_pbrs`.
4. **§4 Dynamic Consistency Bridge (`credal_bayes_vs_infraUpdate_for_learning`)**:
   * `credalOfProbDists`, `conditionProbDist`, `credalBayesUpdate_ofProbDists_eval`: exact
     identification of `credalBayesUpdate` on a credal set of `ProbDist` models with per-model
     Bayesian conditioning.
   * `infraUpdate_preserves_preference_le` and `credal_bayes_vs_infraUpdate_for_learning`:
     packages the separation between naive per-model credal Bayes updating (which reverses strict
     ex-ante preference) and Kosoy's affine `infraUpdate` (which preserves exact ex-ante
     preference order universally).
-/

namespace Rati.Bridge.IrrationalityInfra

open scoped BigOperators
open Rati.Learning Rati.Math Rati.Irrationality
  Rati.Cartesian.InfraBayesian Rati.LogicalInduction.InfraStochastic

/-! ## §1 Exact Embedding `ProbDist S ℚ ↪ AMeasure S ↪ InfraDist S` -/

section Embedding

variable {S : Type} [Fintype S]

/-- Embed a rational probability distribution `d : ProbDist S ℚ` as a crisp unit-mass
`sa`-measure (`b = 0`). -/
def probDistToAMeasure (d : ProbDist S ℚ) : AMeasure S where
  m := d.prob
  b := 0
  m_nonneg := d.nonneg

/-- `probDistToAMeasure` evaluates any utility function identically to `ProbDist.expect`. -/
@[simp]
theorem probDistToAMeasure_eval (d : ProbDist S ℚ) (u : S → ℚ) :
    (probDistToAMeasure d).eval u = d.expect u := by
  unfold AMeasure.eval probDistToAMeasure ProbDist.expect
  exact add_zero _

/-- Every embedded `ProbDist S ℚ` has exact `AMeasure.mass = 1`. -/
@[simp]
theorem probDistToAMeasure_mass (d : ProbDist S ℚ) :
    (probDistToAMeasure d).mass = 1 :=
  d.sum_eq_one

/-- Every embedded `ProbDist S ℚ` satisfies `AMeasure.IsProb` (`mass = 1 ∧ b = 0`). -/
theorem probDistToAMeasure_isProb (d : ProbDist S ℚ) :
    (probDistToAMeasure d).IsProb :=
  ⟨probDistToAMeasure_mass d, rfl⟩

/-- The embedding `ProbDist S ℚ ↪ AMeasure S` is injective. -/
theorem probDistToAMeasure_injective :
    Function.Injective (probDistToAMeasure (S := S)) := by
  intro d₁ d₂ h
  ext s
  exact congrFun (congrArg AMeasure.m h) s

/-- Embed a rational probability distribution `d : ProbDist S ℚ` as a sharp singleton
infra-distribution indexed by `Fin 1`. -/
def probDistToInfraDist (d : ProbDist S ℚ) : InfraDist S where
  Idx := Fin 1
  idxFintype := inferInstance
  idxNonempty := ⟨0⟩
  val _ := probDistToAMeasure d

/-- `probDistToInfraDist` evaluates any utility function identically to `ProbDist.expect`. -/
@[simp]
theorem probDistToInfraDist_eval (d : ProbDist S ℚ) (u : S → ℚ) :
    (probDistToInfraDist d).eval u = d.expect u := by
  change finMin (fun _ : Fin 1 => (probDistToAMeasure d).eval u) = d.expect u
  rw [finMin_const, probDistToAMeasure_eval]

/-- Every `sa`-measure in `probDistToInfraDist d` has unit mass `1`. -/
@[simp]
theorem probDistToInfraDist_mass (d : ProbDist S ℚ) (i : (probDistToInfraDist d).Idx) :
    ((probDistToInfraDist d).val i).mass = 1 :=
  probDistToAMeasure_mass d

/-- Every `sa`-measure in `probDistToInfraDist d` satisfies `AMeasure.IsProb`. -/
theorem probDistToInfraDist_isProb (d : ProbDist S ℚ) (i : (probDistToInfraDist d).Idx) :
    ((probDistToInfraDist d).val i).IsProb :=
  probDistToAMeasure_isProb d

/-- The embedding `ProbDist S ℚ ↪ InfraDist S` is injective. -/
theorem probDistToInfraDist_injective :
    Function.Injective (probDistToInfraDist (S := S)) := by
  intro d₁ d₂ h
  have hval : (fun _ : Fin 1 => probDistToAMeasure d₁) =
      (fun _ : Fin 1 => probDistToAMeasure d₂) := by
    injection h
  exact probDistToAMeasure_injective (congrFun hval 0)

end Embedding

/-! ## §2 Infra-Bayesian Bellman Slot (`withInfraChanceEval`) & Composable Quantilization -/

section InfraBellmanSlot

variable {S : Type} {A : Type*} [Fintype S] [Fintype A]

/-- Chance evaluation functional induced by an infra-Bayesian transition warp
`warp : ProbDist S ℚ → InfraDist S`. -/
def infraChanceEval (warp : ProbDist S ℚ → InfraDist S) (d : ProbDist S ℚ) (u : S → ℚ) : ℚ :=
  (warp d).eval u

/-- Bellman modifier replacing the `chanceEval` slot with an infra-Bayesian worst-case
evaluation `infraChanceEval warp`. -/
def withInfraChanceEval (warp : ProbDist S ℚ → InfraDist S) : BellmanMod S A ℚ :=
  BellmanSpec.withChanceEval (infraChanceEval warp)

/-- Under the sharp embedding `probDistToInfraDist`, `infraChanceEval` coincides identically
with standard expectation `ProbDist.expect`. -/
theorem infraChanceEval_id :
    infraChanceEval (S := S) probDistToInfraDist = fun d u => d.expect u := by
  funext d u
  exact probDistToInfraDist_eval d u

/-- Applying `withInfraChanceEval probDistToInfraDist` to any `BellmanSpec` whose `chanceEval`
is standard expectation leaves the specification (hence `qVal` and `bellmanOp`) unchanged. -/
theorem withInfraChanceEval_id (spec : BellmanSpec S A ℚ)
    (h : spec.chanceEval = fun d u => d.expect u) :
    withInfraChanceEval probDistToInfraDist spec = spec := by
  cases spec
  dsimp only [withInfraChanceEval, BellmanSpec.withChanceEval] at h ⊢
  congr 1
  exact infraChanceEval_id.trans h.symm

/-- `withInfraChanceEval probDistToInfraDist` fixes `BellmanSpec.rational γ` identically. -/
theorem withInfraChanceEval_id_rational [DecidableEq A] [Nonempty A] (γ : ℚ) :
    withInfraChanceEval (S := S) (A := A) probDistToInfraDist (BellmanSpec.rational γ) =
      BellmanSpec.rational γ :=
  withInfraChanceEval_id (BellmanSpec.rational γ) rfl

/-- `withInfraChanceEval probDistToInfraDist` preserves `qVal` whenever `spec` uses `expect`. -/
theorem withInfraChanceEval_id_qVal (spec : BellmanSpec S A ℚ)
    (h : spec.chanceEval = fun d u => d.expect u) (M : MDP S A ℚ) (V : S → ℚ)
    (s : S) (a : A) :
    (withInfraChanceEval probDistToInfraDist spec).qVal M V s a = spec.qVal M V s a := by
  rw [withInfraChanceEval_id spec h]

/-- `withInfraChanceEval probDistToInfraDist` preserves `bellmanOp` whenever `spec` uses
`expect`. -/
theorem withInfraChanceEval_id_bellmanOp (spec : BellmanSpec S A ℚ)
    (h : spec.chanceEval = fun d u => d.expect u) (M : MDP S A ℚ) (V : S → ℚ) (s : S) :
    (withInfraChanceEval probDistToInfraDist spec).bellmanOp M V s = spec.bellmanOp M V s := by
  rw [withInfraChanceEval_id spec h]

/-- Every infra-Bayesian chance evaluator is monotone in the continuation payoff `u`. -/
theorem infraChanceEval_mono (warp : ProbDist S ℚ → InfraDist S) :
    BellmanSpec.ChanceMono (infraChanceEval warp) :=
  fun d _ _ hu => (warp d).eval_mono hu

/-- **Monotonicity Preservation**: for *every* `warp : ProbDist S ℚ → InfraDist S`,
`withInfraChanceEval warp` preserves `BellmanSpec.IsMonotone`. -/
theorem withInfraChanceEval_isMonotone (warp : ProbDist S ℚ → InfraDist S)
    {spec : BellmanSpec S A ℚ} (hm : spec.IsMonotone) :
    (withInfraChanceEval warp spec).IsMonotone where
  combine_mono := hm.combine_mono
  chance_mono := infraChanceEval_mono warp
  agg_mono := hm.agg_mono

/-- Any infra-Bayesian warp whose `sa`-measures all have sub-unit mass (`mass ≤ 1`, with
arbitrary affine offsets `b : ℚ`) induces a 1-Lipschitz (non-expansive) chance evaluator. -/
theorem infraChanceEval_nonExpansive [Nonempty S] (warp : ProbDist S ℚ → InfraDist S)
    (hm : ∀ d i, ((warp d).val i).mass ≤ 1) :
    BellmanSpec.ChanceNonExpansive (infraChanceEval warp) := by
  intro d u₁ u₂
  have hD0 : 0 ≤ finMax (fun s => |u₁ s - u₂ s|) :=
    le_trans (abs_nonneg _) (le_finMax (fun s => |u₁ s - u₂ s|) (Classical.arbitrary S))
  exact infraDist_abs_eval_sub_le (warp d) (hm d) u₁ u₂ hD0
    (fun s => le_finMax (fun x => |u₁ x - u₂ x|) s)

/-- **Lipschitz Preservation**: if every `sa`-measure in `warp d` has sub-unit mass (`mass ≤ 1`),
then `withInfraChanceEval warp` preserves `BellmanSpec.IsLipschitz L` over `ℚ`. -/
theorem withInfraChanceEval_isLipschitz [Nonempty S] [Nonempty A]
    (warp : ProbDist S ℚ → InfraDist S) (hm : ∀ d i, ((warp d).val i).mass ≤ 1)
    {L : ℚ} {spec : BellmanSpec S A ℚ} (hl : spec.IsLipschitz L) :
    (withInfraChanceEval warp spec).IsLipschitz L where
  L_nonneg := hl.L_nonneg
  combine_lip := hl.combine_lip
  chance_ne := infraChanceEval_nonExpansive warp hm
  agg_ne := hl.agg_ne

/-- **Shift Equivariance for Unit-Mass Knightian Warps**: when every `sa`-measure in `warp d`
has exact unit mass `1`, `infraChanceEval warp` satisfies `ChanceShiftEquiv`. -/
theorem infraChanceEval_shiftEquiv (warp : ProbDist S ℚ → InfraDist S)
    (hm : ∀ d i, ((warp d).val i).mass = 1) :
    ChanceShiftEquiv (infraChanceEval warp) :=
  fun d u c => (warp d).eval_add_const (hm d) u c

/-- **PBRS Q-Value Shift for Unit-Mass Infra-Bayesian Bellman Operators**. -/
theorem infra_qVal_pbrs (warp : ProbDist S ℚ → InfraDist S)
    (hm : ∀ d i, ((warp d).val i).mass = 1)
    (spec : BellmanSpec S A ℚ) (M : MDP S A ℚ) (Φ V : S → ℚ)
    (hrew : spec.rewardMap = id)
    (hcomb : spec.combine = fun r v => r + M.gamma * v) (s : S) (a : A) :
    (withInfraChanceEval warp spec).qVal (M.pbrs Φ) (fun s' => V s' - Φ s') s a =
      (withInfraChanceEval warp spec).qVal M V s a - Φ s :=
  qVal_pbrs (withInfraChanceEval warp spec) M Φ V hrew hcomb
    (infraChanceEval_shiftEquiv warp hm) s a

/-- **PBRS Bellman Operator Shift for Unit-Mass Infra-Bayesian Bellman Operators**. -/
theorem infra_bellmanOp_pbrs (warp : ProbDist S ℚ → InfraDist S)
    (hm : ∀ d i, ((warp d).val i).mass = 1)
    (spec : BellmanSpec S A ℚ) (M : MDP S A ℚ) (Φ V : S → ℚ)
    (hrew : spec.rewardMap = id)
    (hcomb : spec.combine = fun r v => r + M.gamma * v)
    (hagg : AggShiftEquiv spec.backupAgg) (s : S) :
    (withInfraChanceEval warp spec).bellmanOp (M.pbrs Φ) (fun s' => V s' - Φ s') s =
      (withInfraChanceEval warp spec).bellmanOp M V s - Φ s :=
  bellmanOp_pbrs (withInfraChanceEval warp spec) M Φ V hrew hcomb
    (infraChanceEval_shiftEquiv warp hm) hagg s

/-- **PBRS Value-Iteration Shift for Unit-Mass Infra-Bayesian Bellman Operators**. -/
theorem infra_valueIter_pbrs (warp : ProbDist S ℚ → InfraDist S)
    (hm : ∀ d i, ((warp d).val i).mass = 1)
    (spec : BellmanSpec S A ℚ) (M : MDP S A ℚ) (Φ V₀ : S → ℚ)
    (hrew : spec.rewardMap = id)
    (hcomb : spec.combine = fun r v => r + M.gamma * v)
    (hagg : AggShiftEquiv spec.backupAgg) (h : ℕ) :
    (withInfraChanceEval warp spec).valueIter (M.pbrs Φ) (fun s => V₀ s - Φ s) h =
      fun s => (withInfraChanceEval warp spec).valueIter M V₀ h s - Φ s :=
  valueIter_pbrs (withInfraChanceEval warp spec) M Φ V₀ hrew hcomb
    (infraChanceEval_shiftEquiv warp hm) hagg h

/-- **PBRS Finite-Horizon Policy Invariance for Unit-Mass Infra-Bayesian Planners**. -/
theorem infra_horizonPolicy_pbrs (warp : ProbDist S ℚ → InfraDist S)
    (hm : ∀ d i, ((warp d).val i).mass = 1)
    (spec : BellmanSpec S A ℚ) (M : MDP S A ℚ) (Φ V₀ : S → ℚ) (h : ℕ)
    (hrew : spec.rewardMap = id)
    (hcomb : spec.combine = fun r v => r + M.gamma * v)
    (hagg : AggShiftEquiv spec.backupAgg)
    (hpol : PolicyShiftInv spec.policyHead) :
    (withInfraChanceEval warp spec).horizonPolicy (M.pbrs Φ) (fun s => V₀ s - Φ s) h =
      (withInfraChanceEval warp spec).horizonPolicy M V₀ h :=
  horizonPolicy_pbrs (withInfraChanceEval warp spec) M Φ V₀ h hrew hcomb
    (infraChanceEval_shiftEquiv warp hm) hagg hpol

/-- **Composable Knightian + Mild Optimization (`withInfraQuantilizer`)**:
composes Taylor's sophisticated top-`q` quantilizer with an infra-Bayesian transition warp
(`withQuantilizer base q hq0 hq1 ∘ withInfraChanceEval warp`). -/
def withInfraQuantilizer [Nonempty A] (warp : ProbDist S ℚ → InfraDist S)
    (base : ProbDist A ℚ) (q : ℚ) (hq0 : 0 < q) (hq1 : q ≤ 1) : BellmanMod S A ℚ :=
  withQuantilizer base q hq0 hq1 ∘ withInfraChanceEval warp

/-- `withQuantilizer` and `withInfraChanceEval` act on orthogonal Bellman slots and commute
definitionally. -/
theorem withInfraQuantilizer_comm [Nonempty A] (warp : ProbDist S ℚ → InfraDist S)
    (base : ProbDist A ℚ) (q : ℚ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (spec : BellmanSpec S A ℚ) :
    withInfraQuantilizer warp base q hq0 hq1 spec =
      withInfraChanceEval warp (withQuantilizer base q hq0 hq1 spec) :=
  rfl

/-- `withInfraQuantilizer` preserves `BellmanSpec.IsMonotone` for every `warp` and `q ∈ (0, 1]`. -/
theorem withInfraQuantilizer_isMonotone [Nonempty A] (warp : ProbDist S ℚ → InfraDist S)
    (base : ProbDist A ℚ) (q : ℚ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {spec : BellmanSpec S A ℚ} (hm : spec.IsMonotone) :
    (withInfraQuantilizer warp base q hq0 hq1 spec).IsMonotone :=
  withQuantilizer_isMonotone base q hq0 hq1 (withInfraChanceEval_isMonotone warp hm)

/-- `withInfraQuantilizer` preserves `BellmanSpec.IsLipschitz L` for every sub-unit `warp` and
`q ∈ (0, 1]`. -/
theorem withInfraQuantilizer_isLipschitz [Nonempty S] [Nonempty A]
    (warp : ProbDist S ℚ → InfraDist S) (hm : ∀ d i, ((warp d).val i).mass ≤ 1)
    (base : ProbDist A ℚ) (q : ℚ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {L : ℚ} {spec : BellmanSpec S A ℚ} (hl : spec.IsLipschitz L) :
    (withInfraQuantilizer warp base q hq0 hq1 spec).IsLipschitz L :=
  withQuantilizer_isLipschitz base q hq0 hq1 (withInfraChanceEval_isLipschitz warp hm hl)

/-- Composing `withInfraQuantilizer` on `BellmanSpec.rational γ` (`0 ≤ γ`) is monotone over `ℚ`. -/
theorem withInfraQuantilizer_rational_isMonotone [DecidableEq A] [Nonempty A]
    (warp : ProbDist S ℚ → InfraDist S) (base : ProbDist A ℚ)
    (q : ℚ) (hq0 : 0 < q) (hq1 : q ≤ 1) {γ : ℚ} (hγ : 0 ≤ γ) :
    (withInfraQuantilizer warp base q hq0 hq1 (BellmanSpec.rational γ)).IsMonotone :=
  withInfraQuantilizer_isMonotone warp base q hq0 hq1 (BellmanSpec.rational_isMonotone hγ)

/-- Composing `withInfraQuantilizer` on `BellmanSpec.rational γ` (`0 ≤ γ`) is `γ`-Lipschitz
contractive over `ℚ`. -/
theorem withInfraQuantilizer_rational_isLipschitz [DecidableEq A] [Nonempty S] [Nonempty A]
    (warp : ProbDist S ℚ → InfraDist S) (hm : ∀ d i, ((warp d).val i).mass ≤ 1)
    (base : ProbDist A ℚ) (q : ℚ) (hq0 : 0 < q) (hq1 : q ≤ 1) {γ : ℚ} (hγ : 0 ≤ γ) :
    (withInfraQuantilizer warp base q hq0 hq1 (BellmanSpec.rational γ)).IsLipschitz γ :=
  withInfraQuantilizer_isLipschitz warp hm base q hq0 hq1 (BellmanSpec.rational_isLipschitz hγ)

/-- Exact `ℚ`-valued `γ`-Lipschitz contraction inequality for the Knightian quantilized Bellman
operator on `BellmanSpec.rational M.gamma`. -/
theorem withInfraQuantilizer_rational_abs_bellmanOp_sub_le [DecidableEq A] [Nonempty S] [Nonempty A]
    (warp : ProbDist S ℚ → InfraDist S) (hm : ∀ d i, ((warp d).val i).mass ≤ 1)
    (base : ProbDist A ℚ) (q : ℚ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (M : MDP S A ℚ) (V₁ V₂ : S → ℚ) (s : S) :
    |(withInfraQuantilizer warp base q hq0 hq1 (BellmanSpec.rational M.gamma)).bellmanOp M V₁ s -
      (withInfraQuantilizer warp base q hq0 hq1 (BellmanSpec.rational M.gamma)).bellmanOp M V₂ s| ≤
      M.gamma * finMax (fun s' => |V₁ s' - V₂ s'|) :=
  BellmanSpec.abs_bellmanOp_sub_le
    (withInfraQuantilizer_rational_isLipschitz warp hm base q hq0 hq1 M.gamma_nonneg) M V₁ V₂ s

/-- Unit-mass Knightian quantilization on `BellmanSpec.rational M.gamma` satisfies exact PBRS
value-iteration shift and finite-horizon policy invariance over `ℚ`. -/
theorem withInfraQuantilizer_rational_pbrs [DecidableEq A] [Nonempty A]
    (warp : ProbDist S ℚ → InfraDist S) (hm : ∀ d i, ((warp d).val i).mass = 1)
    (base : ProbDist A ℚ) (q : ℚ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (M : MDP S A ℚ) (Φ V₀ : S → ℚ) (h : ℕ) :
    let spec := withInfraQuantilizer warp base q hq0 hq1 (BellmanSpec.rational M.gamma)
    spec.valueIter (M.pbrs Φ) (fun s => V₀ s - Φ s) h =
      (fun s => spec.valueIter M V₀ h s - Φ s) ∧
    spec.horizonPolicy (M.pbrs Φ) (fun s => V₀ s - Φ s) h = spec.horizonPolicy M V₀ h := by
  refine ⟨?_, ?_⟩
  · exact infra_valueIter_pbrs warp hm
      (withQuantilizer base q hq0 hq1 (BellmanSpec.rational M.gamma))
      M Φ V₀ rfl rfl (quantilizeValue_shiftEquiv base q hq0 hq1) h
  · exact infra_horizonPolicy_pbrs warp hm
      (withQuantilizer base q hq0 hq1 (BellmanSpec.rational M.gamma))
      M Φ V₀ h rfl rfl (quantilizeValue_shiftEquiv base q hq0 hq1)
      (quantilizePolicy_shiftInv base q hq0 hq1)

end InfraBellmanSlot

/-! ## §3 Concrete `ε`-Contamination Knightian Risk (`epsContamInfra`, `withEpsContamRisk`) -/

section EpsContamination

variable {S : Type} {A : Type*} [Fintype S] [Fintype A]

/-- Concrete finite crisp `ε`-contamination credal set around `d : ProbDist S ℚ`:
`{(1 - ε) * d + ε * dirac s | s : S}`, representing Knightian ambiguity level `ε ∈ [0, 1]`. -/
def epsContamInfra [Nonempty S] [DecidableEq S] (d : ProbDist S ℚ)
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : InfraDist S where
  Idx := S
  idxFintype := inferInstance
  idxNonempty := inferInstance
  val s := probDistToAMeasure (ProbDist.mix ε hε0 hε1 d (ProbDist.dirac s))

/-- Every member of `epsContamInfra d ε hε0 hε1` has exact `AMeasure.mass = 1`. -/
@[simp]
theorem epsContamInfra_mass [Nonempty S] [DecidableEq S] (d : ProbDist S ℚ)
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (s : (epsContamInfra d ε hε0 hε1).Idx) :
    ((epsContamInfra d ε hε0 hε1).val s).mass = 1 :=
  probDistToAMeasure_mass _

/-- Every member of `epsContamInfra d ε hε0 hε1` is a crisp probability measure (`IsProb`). -/
theorem epsContamInfra_isProb [Nonempty S] [DecidableEq S] (d : ProbDist S ℚ)
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (s : (epsContamInfra d ε hε0 hε1).Idx) :
    ((epsContamInfra d ε hε0 hε1).val s).IsProb :=
  probDistToAMeasure_isProb _

/-- **Closed-Form Hurwicz / Worst-Case Mixture Formula (`epsContamInfra_eval_eq`)**:
`(epsContamInfra d ε hε0 hε1).eval u = (1 - ε) * d.expect u + ε * finMin u` over `ℚ`. -/
theorem epsContamInfra_eval_eq [Nonempty S] [DecidableEq S] (d : ProbDist S ℚ)
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (u : S → ℚ) :
    (epsContamInfra d ε hε0 hε1).eval u = (1 - ε) * d.expect u + ε * finMin u := by
  change finMin (fun s : S =>
      (probDistToAMeasure (ProbDist.mix ε hε0 hε1 d (ProbDist.dirac s))).eval u) = _
  have hterm :
      (fun s : S =>
        (probDistToAMeasure (ProbDist.mix ε hε0 hε1 d (ProbDist.dirac s))).eval u) =
      fun s : S => (1 - ε) * d.expect u + ε * u s := by
    funext s
    rw [probDistToAMeasure_eval, ProbDist.expect_mix, ProbDist.expect_dirac]
  rw [hterm, finMin_const_add, finMin_mul_nonneg hε0]

/-- **Conservative Knightian Lower Bound**: `ε`-contamination evaluation is always bounded above
by standard expectation `d.expect u`. -/
theorem epsContamInfra_le_expect [Nonempty S] [DecidableEq S] (d : ProbDist S ℚ)
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (u : S → ℚ) :
    (epsContamInfra d ε hε0 hε1).eval u ≤ d.expect u := by
  rw [epsContamInfra_eval_eq]
  have hmin : finMin u ≤ d.expect u := d.finMin_le_expect u
  have hmul : ε * finMin u ≤ ε * d.expect u := mul_le_mul_of_nonneg_left hmin hε0
  linarith

/-- At zero ambiguity (`ε = 0`), `epsContamInfra` recovers exact expectation `d.expect u`. -/
@[simp]
theorem epsContamInfra_eval_zero [Nonempty S] [DecidableEq S] (d : ProbDist S ℚ) (u : S → ℚ) :
    (epsContamInfra d 0 le_rfl zero_le_one).eval u = d.expect u := by
  rw [epsContamInfra_eval_eq]
  ring

/-- At full ambiguity (`ε = 1`), `epsContamInfra` recovers worst-case `finMin u`. -/
@[simp]
theorem epsContamInfra_eval_one [Nonempty S] [DecidableEq S] (d : ProbDist S ℚ) (u : S → ℚ) :
    (epsContamInfra d 1 zero_le_one le_rfl).eval u = finMin u := by
  rw [epsContamInfra_eval_eq]
  ring

/-- Higher Knightian ambiguity `ε₁ ≤ ε₂` produces a weakly lower conservative evaluation. -/
theorem epsContamInfra_anti_eps [Nonempty S] [DecidableEq S] (d : ProbDist S ℚ)
    {ε₁ ε₂ : ℚ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hle : ε₁ ≤ ε₂) (u : S → ℚ) :
    (epsContamInfra d ε₂ hε₂0 hε₂1).eval u ≤ (epsContamInfra d ε₁ hε₁0 hε₁1).eval u := by
  rw [epsContamInfra_eval_eq, epsContamInfra_eval_eq]
  have hmin : finMin u ≤ d.expect u := d.finMin_le_expect u
  nlinarith

/-- Concrete `ε`-contamination Knightian risk Bellman modifier over `ℚ`. -/
def withEpsContamRisk [Nonempty S] [DecidableEq S]
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : BellmanMod S A ℚ :=
  withInfraChanceEval (fun d => epsContamInfra d ε hε0 hε1)

/-- `withEpsContamRisk` preserves `BellmanSpec.IsMonotone`. -/
theorem withEpsContamRisk_isMonotone [Nonempty S] [DecidableEq S]
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {spec : BellmanSpec S A ℚ} (hm : spec.IsMonotone) :
    (withEpsContamRisk ε hε0 hε1 spec).IsMonotone :=
  withInfraChanceEval_isMonotone _ hm

/-- `withEpsContamRisk` preserves `BellmanSpec.IsLipschitz L` (in particular, `γ`-Lipschitz
contractivity on `BellmanSpec.rational γ`). -/
theorem withEpsContamRisk_isLipschitz [Nonempty S] [Nonempty A] [DecidableEq S]
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {L : ℚ} {spec : BellmanSpec S A ℚ} (hl : spec.IsLipschitz L) :
    (withEpsContamRisk ε hε0 hε1 spec).IsLipschitz L :=
  withInfraChanceEval_isLipschitz _ (fun d s => le_of_eq (epsContamInfra_mass d ε hε0 hε1 s)) hl

/-- The `ε`-contamination chance evaluator is shift-equivariant over `ℚ`. -/
theorem epsContamChanceEval_shiftEquiv [Nonempty S] [DecidableEq S]
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ChanceShiftEquiv (infraChanceEval (fun d : ProbDist S ℚ => epsContamInfra d ε hε0 hε1)) :=
  infraChanceEval_shiftEquiv _ (fun d s => epsContamInfra_mass d ε hε0 hε1 s)

/-- **PBRS Shift-Equivariance & Policy Invariance for `withEpsContamRisk`**:
for any `BellmanSpec` with identity reward perception, standard `r + γ v` discounting,
shift-equivariant backup aggregator, and shift-invariant policy head, `withEpsContamRisk`
preserves exact PBRS Bellman-operator shift, `h`-step value-iteration shift, and finite-horizon
policy invariance over `ℚ`. -/
theorem withEpsContamRisk_pbrs [Nonempty S] [DecidableEq S]
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (spec : BellmanSpec S A ℚ) (M : MDP S A ℚ) (Φ V₀ : S → ℚ) (h : ℕ)
    (hrew : spec.rewardMap = id)
    (hcomb : spec.combine = fun r v => r + M.gamma * v)
    (hagg : AggShiftEquiv spec.backupAgg)
    (hpol : PolicyShiftInv spec.policyHead) :
    let spec' := withEpsContamRisk ε hε0 hε1 spec
    (∀ V s, spec'.bellmanOp (M.pbrs Φ) (fun s' => V s' - Φ s') s =
        spec'.bellmanOp M V s - Φ s) ∧
    spec'.valueIter (M.pbrs Φ) (fun s => V₀ s - Φ s) h =
      (fun s => spec'.valueIter M V₀ h s - Φ s) ∧
    spec'.horizonPolicy (M.pbrs Φ) (fun s => V₀ s - Φ s) h = spec'.horizonPolicy M V₀ h := by
  refine ⟨fun V s => ?_, ?_, ?_⟩
  · exact infra_bellmanOp_pbrs _ (fun d s' => epsContamInfra_mass d ε hε0 hε1 s')
      spec M Φ V hrew hcomb hagg s
  · exact infra_valueIter_pbrs _ (fun d s' => epsContamInfra_mass d ε hε0 hε1 s')
      spec M Φ V₀ hrew hcomb hagg h
  · exact infra_horizonPolicy_pbrs _ (fun d s' => epsContamInfra_mass d ε hε0 hε1 s')
      spec M Φ V₀ h hrew hcomb hagg hpol

/-- Concrete instantiation of `withEpsContamRisk` on `BellmanSpec.rational M.gamma`: monotone,
`M.gamma`-Lipschitz contractive, and exact PBRS-invariant over `ℚ`. -/
theorem withEpsContamRisk_rational_summary [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (M : MDP S A ℚ) (Φ V₀ : S → ℚ) (h : ℕ) :
    let spec' := withEpsContamRisk (A := A) ε hε0 hε1 (BellmanSpec.rational M.gamma)
    spec'.IsMonotone ∧
    spec'.IsLipschitz M.gamma ∧
    spec'.valueIter (M.pbrs Φ) (fun s => V₀ s - Φ s) h =
      (fun s => spec'.valueIter M V₀ h s - Φ s) ∧
    spec'.horizonPolicy (M.pbrs Φ) (fun s => V₀ s - Φ s) h = spec'.horizonPolicy M V₀ h := by
  have hpbrs := withEpsContamRisk_pbrs ε hε0 hε1 (BellmanSpec.rational M.gamma) M Φ V₀ h
    rfl rfl finMax_shiftEquiv argmaxPolicy_shiftInv
  exact ⟨withEpsContamRisk_isMonotone ε hε0 hε1 (BellmanSpec.rational_isMonotone M.gamma_nonneg),
    withEpsContamRisk_isLipschitz ε hε0 hε1 (BellmanSpec.rational_isLipschitz M.gamma_nonneg),
    hpbrs.2.1, hpbrs.2.2⟩

end EpsContamination

/-! ## §4 Dynamic Consistency Bridge (`credal_bayes_vs_infraUpdate_for_learning`) -/

section DynamicConsistencyBridge

variable {S : Type} [Fintype S]

/-- Build a finite crisp credal `InfraDist S` from a finite nonempty family of rational
probability models `models : I → ProbDist S ℚ`. -/
def credalOfProbDists {I : Type} [Fintype I] [Nonempty I]
    (models : I → ProbDist S ℚ) : InfraDist S where
  Idx := I
  idxFintype := inferInstance
  idxNonempty := inferInstance
  val i := probDistToAMeasure (models i)

/-- Lower expectation of `credalOfProbDists models` is the worst-case `ProbDist.expect` across
all models `i : I`. -/
theorem credalOfProbDists_eval {I : Type} [Fintype I] [Nonempty I]
    (models : I → ProbDist S ℚ) (u : S → ℚ) :
    (credalOfProbDists models).eval u = finMin (fun i : I => (models i).expect u) := by
  unfold InfraDist.eval credalOfProbDists
  congr 1
  funext i
  exact probDistToAMeasure_eval (models i) u

/-- Standard Bayesian conditioning of a single `ProbDist S ℚ` on an event `E : S → Prop`
assigned strictly positive probability. -/
def conditionProbDist (d : ProbDist S ℚ) (E : S → Prop) [DecidablePred E]
    (hpos : 0 < ∑ s : S, if E s then d s else 0) : ProbDist S ℚ :=
  ProbDist.ofNonnegWeights (fun s => if E s then d s else 0)
    (fun s => by
      split_ifs
      · exact d.nonneg s
      · exact le_rfl)
    hpos

/-- Plain `credalBayesUpdate` on a finite credal set of `ProbDist` models coincides identically
with per-model Bayesian conditioning `models i ↦ conditionProbDist (models i) E (hpos i)`. -/
theorem credalBayesUpdate_ofProbDists_eval {I : Type} [Fintype I] [Nonempty I]
    (models : I → ProbDist S ℚ) (E : S → Prop) [DecidablePred E]
    (hpos : ∀ i, 0 < ∑ s : S, if E s then models i s else 0) (u : S → ℚ) :
    ((credalOfProbDists models).credalBayesUpdate E hpos).eval u =
      (credalOfProbDists (fun i => conditionProbDist (models i) E (hpos i))).eval u := by
  unfold InfraDist.eval InfraDist.credalBayesUpdate credalOfProbDists AMeasure.eval
    probDistToAMeasure conditionProbDist
  congr 1
  funext i
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hE : E s <;> simp [hE]

/-- **Universal Ex-Ante Preference Preservation under Kosoy's `infraUpdate`**:
for *every* finite credal family of `ProbDist S ℚ` models, *every* observed event `E`,
*every* global normalizer `Z > 0`, and *every* pair of continuation payoffs `u₁, u₂` agreeing
with `u_off` outside `E`, Kosoy's affine `infraUpdate` preserves both weak (`≤`) and strict
(`<`) ex-ante worst-case preferences identically! -/
theorem infraUpdate_preserves_preference_le {I : Type} [Fintype I] [Nonempty I]
    (models : I → ProbDist S ℚ) (E : S → Prop) [DecidablePred E]
    (u_off u₁ u₂ : S → ℚ)
    (hu₁ : ∀ s, ¬ E s → u₁ s = u_off s) (hu₂ : ∀ s, ¬ E s → u₂ s = u_off s)
    (Z : ℚ) (hZ : 0 < Z) :
    (finMin (fun i => (models i).expect u₁) ≤ finMin (fun i => (models i).expect u₂) ↔
      ((credalOfProbDists models).infraUpdate E u_off Z hZ).eval u₁ ≤
        ((credalOfProbDists models).infraUpdate E u_off Z hZ).eval u₂) ∧
    (finMin (fun i => (models i).expect u₁) < finMin (fun i => (models i).expect u₂) ↔
      ((credalOfProbDists models).infraUpdate E u_off Z hZ).eval u₁ <
        ((credalOfProbDists models).infraUpdate E u_off Z hZ).eval u₂) := by
  rw [← credalOfProbDists_eval models u₁, ← credalOfProbDists_eval models u₂]
  exact (credalOfProbDists models).infraUpdate_dynamic_consistency E u_off u₁ u₂ hu₁ hu₂ Z hZ

private theorem sum_coinWorld_bridge (f : CoinWorld → ℚ) :
    (∑ w : CoinWorld, f w) = f .H₁ + f .H₂ + f .T := by
  change Finset.sum {.H₁, .H₂, .T} f = _
  simp [add_assoc]

/-- The two `ProbDist CoinWorld ℚ` models forming the `coinCredal` credal set:
`true ↦ (1/2, 0, 1/2)` and `false ↦ (0, 1/4, 3/4)`. -/
def coinModels : Bool → ProbDist CoinWorld ℚ
  | true =>
      { prob := fun | .H₁ => 1 / 2 | .H₂ => 0 | .T => 1 / 2
        nonneg := fun w => by cases w <;> norm_num
        sum_eq_one := by rw [sum_coinWorld_bridge]; norm_num }
  | false =>
      { prob := fun | .H₁ => 0 | .H₂ => 1 / 4 | .T => 3 / 4
        nonneg := fun w => by cases w <;> norm_num
        sum_eq_one := by rw [sum_coinWorld_bridge]; norm_num }

/-- Embedding `coinModels` recovers `Rati.Cartesian.InfraBayesian.coinCredal` identically. -/
theorem credalOfProbDists_coinModels_eq :
    credalOfProbDists coinModels = coinCredal := by
  unfold credalOfProbDists coinCredal
  congr 1
  funext i
  cases i <;> rfl

/-- Both `ProbDist` models in `coinModels` assign strictly positive probability to `isHeads`. -/
theorem coinModels_heads_pos (i : Bool) :
    0 < ∑ w : CoinWorld, if isHeads w then coinModels i w else 0 := by
  cases i <;> simp [coinModels, sum_coinWorld_bridge, isHeads]

/-- **Dynamic Consistency Bridge (`credal_bayes_vs_infraUpdate_for_learning`)**:
Connects `Rati.Learning.ProbDist` model conditioning directly to
`Rati.Cartesian.InfraBayesian.credal_bayes_reverses_preference` and
`Rati.Cartesian.InfraBayesian.infraUpdate_dynamic_consistency`:

1. **Per-model credal Bayes reversal**: On the 2-model `ProbDist CoinWorld ℚ` credal set
   `coinModels`, ex-ante worst-case expectation strictly prefers `betB 0` over `betA 0`
   (`1/6 < 1/4`), yet conditioning each `ProbDist` model individually via `conditionProbDist`
   on `isHeads` **reverses** strict preference to `betA 0` over `betB 0` (`1/2 < 2/3`).
2. **Sub-probability reversal with nonzero off-event utility**: Even with a shared global
   normalizer `Z = 1/2`, dropping the affine offset (`subProbUpdate`) reverses `betB 1 < betA 1`
   (`3/4 < 5/6`) to `betA 1 < betB 1` (`1/3 < 1/2`).
3. **Kosoy's affine `infraUpdate` restores exact dynamic consistency**: preserves BOTH
   `betA 0 < betB 0` (`1/3 < 1/2`) and `betB 1 < betA 1` (`3/2 < 5/3`) on `coinModels`, AND
   universally preserves ex-ante weak/strict preferences across every finite credal set of
   `ProbDist` models `models : I → ProbDist S ℚ`! -/
theorem credal_bayes_vs_infraUpdate_for_learning :
    -- (1) Ex-ante strict preference on `coinModels` at `u(T) = 0`: `betA 0 < betB 0` (`1/6 < 1/4`),
    --     reversed by per-model `ProbDist` Bayesian conditioning on `isHeads` (`1/2 < 2/3`):
    (finMin (fun i => (coinModels i).expect (betA 0)) <
        finMin (fun i => (coinModels i).expect (betB 0)) ∧
      finMin (fun i =>
          (conditionProbDist (coinModels i) isHeads (coinModels_heads_pos i)).expect (betB 0)) <
        finMin (fun i =>
          (conditionProbDist (coinModels i) isHeads (coinModels_heads_pos i)).expect (betA 0))) ∧
    -- (2) At `u(T) = 1`, `betB 1 < betA 1` ex-ante (`3/4 < 5/6`), reversed by `subProbUpdate`
    --     (`1/3 < 1/2`), whereas `infraUpdate` preserves both `u(T) = 0` and `u(T) = 1`:
    (finMin (fun i => (coinModels i).expect (betB 1)) <
        finMin (fun i => (coinModels i).expect (betA 1)) ∧
      ((credalOfProbDists coinModels).subProbUpdate isHeads (1 / 2) (by norm_num)).eval (betA 1) <
        ((credalOfProbDists coinModels).subProbUpdate isHeads (1 / 2) (by norm_num)).eval (betB 1) ∧
      ((credalOfProbDists coinModels).infraUpdate isHeads (fun _ => 0) (1 / 2)
          (by norm_num)).eval (betA 0) <
        ((credalOfProbDists coinModels).infraUpdate isHeads (fun _ => 0) (1 / 2)
          (by norm_num)).eval (betB 0) ∧
      ((credalOfProbDists coinModels).infraUpdate isHeads (fun _ => 1) (1 / 2)
          (by norm_num)).eval (betB 1) <
        ((credalOfProbDists coinModels).infraUpdate isHeads (fun _ => 1) (1 / 2)
          (by norm_num)).eval (betA 1)) ∧
    -- (3) Universal dynamic consistency of `infraUpdate` for all finite `ProbDist` credal families:
    (∀ {E_ty I : Type} [Fintype E_ty] [Fintype I] [Nonempty I]
        (models : I → ProbDist E_ty ℚ) (ev : E_ty → Prop) [DecidablePred ev]
        (u_off u₁ u₂ : E_ty → ℚ),
        (∀ s, ¬ ev s → u₁ s = u_off s) → (∀ s, ¬ ev s → u₂ s = u_off s) →
        ∀ (Z : ℚ) (hZ : 0 < Z),
          (finMin (fun i => (models i).expect u₁) ≤ finMin (fun i => (models i).expect u₂) ↔
            ((credalOfProbDists models).infraUpdate ev u_off Z hZ).eval u₁ ≤
              ((credalOfProbDists models).infraUpdate ev u_off Z hZ).eval u₂) ∧
          (finMin (fun i => (models i).expect u₁) < finMin (fun i => (models i).expect u₂) ↔
            ((credalOfProbDists models).infraUpdate ev u_off Z hZ).eval u₁ <
              ((credalOfProbDists models).infraUpdate ev u_off Z hZ).eval u₂)) := by
  have hcb := credal_bayes_reverses_preference
  have hsp := subprob_reverses_preference_nonzero_off
  have hA0 : finMin (fun i => (coinModels i).expect (betA 0)) = 1 / 6 := by
    rw [← credalOfProbDists_eval, credalOfProbDists_coinModels_eq]
    exact hcb.1
  have hB0 : finMin (fun i => (coinModels i).expect (betB 0)) = 1 / 4 := by
    rw [← credalOfProbDists_eval, credalOfProbDists_coinModels_eq]
    exact hcb.2.1
  have hcondA0 : finMin (fun i =>
      (conditionProbDist (coinModels i) isHeads (coinModels_heads_pos i)).expect (betA 0)) =
      2 / 3 := by
    rw [← credalOfProbDists_eval, ← credalBayesUpdate_ofProbDists_eval coinModels isHeads
      coinModels_heads_pos (betA 0)]
    have hEq : ((credalOfProbDists coinModels).credalBayesUpdate isHeads coinModels_heads_pos).eval
        (betA 0) = (coinCredal.credalBayesUpdate isHeads coinCredal_heads_pos).eval (betA 0) := by
      simp [credalOfProbDists_coinModels_eq]
    rw [hEq]
    exact hcb.2.2.1
  have hcondB0 : finMin (fun i =>
      (conditionProbDist (coinModels i) isHeads (coinModels_heads_pos i)).expect (betB 0)) =
      1 / 2 := by
    rw [← credalOfProbDists_eval, ← credalBayesUpdate_ofProbDists_eval coinModels isHeads
      coinModels_heads_pos (betB 0)]
    have hEq : ((credalOfProbDists coinModels).credalBayesUpdate isHeads coinModels_heads_pos).eval
        (betB 0) = (coinCredal.credalBayesUpdate isHeads coinCredal_heads_pos).eval (betB 0) := by
      simp [credalOfProbDists_coinModels_eq]
    rw [hEq]
    exact hcb.2.2.2.1
  have hA1 : finMin (fun i => (coinModels i).expect (betA 1)) = 5 / 6 := by
    rw [← credalOfProbDists_eval, credalOfProbDists_coinModels_eq]
    exact hsp.1
  have hB1 : finMin (fun i => (coinModels i).expect (betB 1)) = 3 / 4 := by
    rw [← credalOfProbDists_eval, credalOfProbDists_coinModels_eq]
    exact hsp.2.1
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ?_, ?_, ?_⟩, ?_⟩
  · rw [credalOfProbDists_coinModels_eq, hsp.2.2.1, hsp.2.2.2.1]
    norm_num
  · rw [credalOfProbDists_coinModels_eq, hcb.2.2.2.2.1, hcb.2.2.2.2.2]
    norm_num
  · rw [credalOfProbDists_coinModels_eq, hsp.2.2.2.2.1, hsp.2.2.2.2.2]
    norm_num
  · intro E_ty I _ _ _ models ev _ u_off u₁ u₂ hu₁ hu₂ Z hZ
    exact infraUpdate_preserves_preference_le models ev u_off u₁ u₂ hu₁ hu₂ Z hZ

end DynamicConsistencyBridge

end Rati.Bridge.IrrationalityInfra
