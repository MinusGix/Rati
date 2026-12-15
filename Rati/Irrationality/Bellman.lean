/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.MDP
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

/-!
# Factored Bellman Algebra, Composable Irrationality Modifiers, and Modular Contraction

Factors a Bellman planner into 6 orthogonal slots so cognitive biases and extensions compose
cleanly as endomorphisms (`BellmanMod S A R := BellmanSpec S A R → BellmanSpec S A R`):

```
r(s,a,s') ─[rewardMap]─▶ r̃
V(s')     ─[combine]───▶ u(s')
P_{s,a}   ─[chanceEval]▶ Q(s,a)
Q(s,·)    ─[backupAgg]─▶ V'(s)   ──[solver / horizon]──▶ V* ──[policyHead]──▶ π(s)
```

## Main definitions & results

* `BellmanSpec S A R`, `qVal`, `bellmanOp`, `valueIter`, `extractPolicy`, `horizonPolicy`,
  `horizonPlanner`.
* Canonical baseline `BellmanSpec.rational` using uniform tie-breaking over `argmaxSet`
  (`expect_argmaxPolicy`, `argmaxPolicy_unique`).
* Composable modifiers: `withReward`, `withCombine`, `withDiscountScale`, `withMyopicDiscount`,
  `withExtremal`, `withHyperbolic`, `withBeliefWarp`, `withStaticBeliefWarp`, `withChanceEval`,
  `withChoiceRule` (sophisticated), `withExecutionPolicy` (naive/trembling-hand), `withBackupAgg`,
  and `withEpsilonGreedy`.
* Modular `ℝ`-free monotonicity & Lipschitz contractivity theory: `IsMonotone`, `bellmanOp_mono`,
  `valueIter_mono`, `IsLipschitz`, `abs_bellmanOp_sub_le`, plus preservation lemmas for modifiers.
* `R := ℝ` Banach fixed-point bridge via `ContractingWith`: `bellmanOp_contractingWith`,
  `fixedPointVal`, `fixedPointVal_unique`, `valueIter_tendsto_fixedPointVal`, and
  `fixedPointPlanner`.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

section BellmanSpec

/-- A factored Bellman backup and policy-extraction specification over a linearly ordered field `R`.
Every slot is independently replaceable or composable via `BellmanMod`. -/
structure BellmanSpec (S A R : Type*) [Fintype S] [Fintype A] [Field R] [LinearOrder R] where
  /-- Reward perception / shaping function `r ↦ f(r)`. -/
  rewardMap : R → R
  /-- Continuation combiner `(r̃, V(s')) ↦ u(s')` (e.g. `r̃ + γ v`, extremal, hyperbolic). -/
  combine : R → R → R
  /-- Transition / chance evaluation `(P_{s,a}, u) ↦ Q(s, a)` (expectation, risk, belief warp). -/
  chanceEval : ProbDist S R → (S → R) → R
  /-- Action-value aggregator inside the Bellman backup `Q(s, ·) ↦ V_{i+1}(s)`. -/
  backupAgg : (A → R) → R
  /-- Policy extraction mapping `Q(s, ·) ↦ π(s) ∈ Δ(A)`. -/
  policyHead : (A → R) → ProbDist A R

/-- A composable irrationality or planner modification. -/
abbrev BellmanMod (S A R : Type*) [Fintype S] [Fintype A] [Field R] [LinearOrder R] :=
  BellmanSpec S A R → BellmanSpec S A R

namespace BellmanSpec

variable {S A Θ R : Type*} [Fintype S] [Fintype A] [Fintype Θ]
variable [Field R] [LinearOrder R]

/-- Action-value function `Q_V(s, a)` under a `BellmanSpec`. -/
def qVal (spec : BellmanSpec S A R) (M : MDP S A R) (V : S → R) (s : S) (a : A) : R :=
  spec.chanceEval (M.trans s a) (fun s' => spec.combine (spec.rewardMap (M.reward s a s')) (V s'))

/-- One-step Bellman backup operator `(T V)(s)`. -/
def bellmanOp (spec : BellmanSpec S A R) (M : MDP S A R) (V : S → R) (s : S) : R :=
  spec.backupAgg (spec.qVal M V s)

/-- `h`-step value iteration `T^[h] V₀` (captures Myopic Value Iteration for any spec). -/
def valueIter (spec : BellmanSpec S A R) (M : MDP S A R) (V₀ : S → R) (h : ℕ) : S → R :=
  (spec.bellmanOp M)^[h] V₀

/-- Extract a stationary policy from a value function `V` via `policyHead`. -/
def extractPolicy (spec : BellmanSpec S A R) (M : MDP S A R) (V : S → R) : Policy S A R :=
  fun s => spec.policyHead (spec.qVal M V s)

/-- `h`-step finite-horizon (myopic / receding-horizon) policy extracted after `h` sweeps. -/
def horizonPolicy (spec : BellmanSpec S A R) (M : MDP S A R) (V₀ : S → R) (h : ℕ) :
    Policy S A R :=
  spec.extractPolicy M (spec.valueIter M V₀ h)

/-- `h`-step URMDP planner induced by a `BellmanSpec`. -/
def horizonPlanner (spec : BellmanSpec S A R) (U : URMDP S A Θ R) (V₀ : S → R) (h : ℕ) :
    Planner S A Θ R :=
  fun θ => spec.horizonPolicy (U.toMDP θ) V₀ h

/-! ### Canonical Argmax & Rational Baseline -/

section Argmax

variable [IsStrictOrderedRing R]

/-- The nonempty set of actions attaining `finMax q`. -/
def argmaxSet [DecidableEq A] [Nonempty A] (q : A → R) : Finset A :=
  Finset.univ.filter fun a => q a = finMax q

omit [Field R] [IsStrictOrderedRing R] in
lemma argmaxSet_nonempty [DecidableEq A] [Nonempty A] (q : A → R) :
    (argmaxSet q).Nonempty := by
  rcases finMax_exists q with ⟨a, ha⟩
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.symm⟩⟩

/-- Canonical symmetric optimal choice rule: uniform over all maximizers `argmaxSet q`. -/
def argmaxPolicy [DecidableEq A] [Nonempty A] (q : A → R) : ProbDist A R :=
  ProbDist.uniformOn (argmaxSet q) (argmaxSet_nonempty q)

/-- Expected value under `argmaxPolicy q` equals `finMax q`. -/
lemma expect_argmaxPolicy [DecidableEq A] [Nonempty A] (q : A → R) :
    (argmaxPolicy q).expect q = finMax q := by
  unfold ProbDist.expect argmaxPolicy
  have hterm : ∀ a : A,
      ProbDist.uniformOn (argmaxSet q) (argmaxSet_nonempty q) a * q a =
        ProbDist.uniformOn (argmaxSet q) (argmaxSet_nonempty q) a * finMax q := by
    intro a
    by_cases ha : a ∈ argmaxSet q
    · have hq : q a = finMax q := (Finset.mem_filter.mp ha).2
      rw [hq]
    · simp [ProbDist.uniformOn_apply, ha]
  rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.sum_mul,
    (ProbDist.uniformOn (argmaxSet q) (argmaxSet_nonempty q)).sum_eq_one, one_mul]

/-- When `a*` is the strict unique maximizer of `q`, `argmaxPolicy q` is `ProbDist.dirac a*`. -/
lemma argmaxPolicy_unique [DecidableEq A] [Nonempty A] (q : A → R) (a₀ : A)
    (huniq : ∀ a, a ≠ a₀ → q a < q a₀) :
    argmaxPolicy q = ProbDist.dirac a₀ := by
  have hmax : finMax q = q a₀ := by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun a => ?_
      by_cases ha : a = a₀
      · rw [ha]
      · exact le_of_lt (huniq a ha)
    · exact le_finMax q a₀
  have hset : argmaxSet q = {a₀} := by
    ext a
    simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmax]
    constructor
    · intro heq
      by_contra hne
      exact ne_of_lt (huniq a hne) heq
    · rintro rfl
      rfl
  ext a
  simp only [argmaxPolicy, ProbDist.uniformOn_apply, ProbDist.dirac_apply, hset,
    Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, inv_one]

/-- The rational Bellman specification for discount factor `γ`. -/
def rational [DecidableEq A] [Nonempty A] (γ : R) : BellmanSpec S A R where
  rewardMap := id
  combine r v := r + γ * v
  chanceEval P u := P.expect u
  backupAgg q := finMax q
  policyHead := argmaxPolicy

end Argmax

/-! ### Composable Irrationality Modifiers -/

/-- Compose a reward transformation `f` on top of `spec.rewardMap` (e.g. Prospect bias). -/
def withReward (f : R → R) : BellmanMod S A R := fun spec =>
  { spec with rewardMap := f ∘ spec.rewardMap }

lemma withReward_comp (f g : R → R) (spec : BellmanSpec S A R) :
    withReward f (withReward g spec) = withReward (f ∘ g) spec := rfl

/-- Replace the continuation combiner `(r, v) ↦ Φ r v`. -/
def withCombine (Φ : R → R → R) : BellmanMod S A R := fun spec =>
  { spec with combine := Φ }

/-- Composably scale future values inside any existing continuation combiner: `v ↦ ρ * v`. -/
def withDiscountScale (ρ : R) : BellmanMod S A R := fun spec =>
  { spec with combine := fun r v => spec.combine r (ρ * v) }

/-- Myopic discounting: `combine r v = r + γ' * v`. -/
def withMyopicDiscount (γ' : R) : BellmanMod S A R :=
  withCombine (fun r v => r + γ' * v)

/-- Extremal bias (duration neglect): `combine r v = max r ((1 - α) * r + α * v)`. -/
def withExtremal (α : R) : BellmanMod S A R :=
  withCombine (fun r v => max r ((1 - α) * r + α * v))

/-- Hyperbolic discounting (Alexander & Brown): `combine r v = (r + v) / (1 + k * v)`. -/
def withHyperbolic (k : R) : BellmanMod S A R :=
  withCombine (fun r v => (r + v) / (1 + k * v))

/-- Wrap `chanceEval` with a (possibly value-dependent) transition warp `W P u`.
Composing two warps `withBeliefWarp W₁ ∘ withBeliefWarp W₂` makes warp ordering explicit. -/
def withBeliefWarp (W : ProbDist S R → (S → R) → ProbDist S R) : BellmanMod S A R := fun spec =>
  { spec with chanceEval := fun P u => spec.chanceEval (W P u) u }

/-- Wrap `chanceEval` with a value-independent transition distortion `W : Δ(S) → Δ(S)`
(e.g. Illusion of Control). -/
def withStaticBeliefWarp (W : ProbDist S R → ProbDist S R) : BellmanMod S A R :=
  withBeliefWarp (fun P _ => W P)

lemma withStaticBeliefWarp_comp (W₁ W₂ : ProbDist S R → ProbDist S R) (spec : BellmanSpec S A R) :
    withStaticBeliefWarp W₁ (withStaticBeliefWarp W₂ spec) =
      withStaticBeliefWarp (W₂ ∘ W₁) spec := rfl

/-- Replace the chance evaluation functional directly (e.g. entropic risk, infra-expectation). -/
def withChanceEval (E : ProbDist S R → (S → R) → R) : BellmanMod S A R := fun spec =>
  { spec with chanceEval := E }

/-- **Sophisticated** choice-rule modifier: sets both `policyHead := σ` and
`backupAgg q := (σ q).expect q` (unifies Chan et al.'s `Boltz_β`, quantilization, `ε`-greedy). -/
def withChoiceRule (σ : (A → R) → ProbDist A R) : BellmanMod S A R := fun spec =>
  { spec with
    backupAgg := fun q => (σ q).expect q
    policyHead := σ }

/-- **Naive / trembling-hand** execution modifier: keeps `backupAgg` unchanged and replaces
only `policyHead := σ`. -/
def withExecutionPolicy (σ : (A → R) → ProbDist A R) : BellmanMod S A R := fun spec =>
  { spec with policyHead := σ }

/-- Replace only the Bellman backup aggregator `backupAgg` (e.g. Soft-Q / LogSumExp). -/
def withBackupAgg (g : (A → R) → R) : BellmanMod S A R := fun spec =>
  { spec with backupAgg := g }

/-- Sophisticated `ε`-greedy choice rule mixing `argmaxPolicy` with `base` (`ε ∈ [0, 1]`). -/
def withEpsilonGreedy [DecidableEq A] [Nonempty A] [IsStrictOrderedRing R]
    (ε : R) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (base : ProbDist A R) : BellmanMod S A R :=
  withChoiceRule (fun q => ProbDist.mix ε hε0 hε1 (argmaxPolicy q) base)

/-! ### Modular Monotonicity & `ℝ`-Free Lipschitz Contractivity -/

/-- Monotonicity of a continuation combiner in its future-value argument `v`. -/
def CombineMono (Φ : R → R → R) : Prop :=
  ∀ r v₁ v₂, v₁ ≤ v₂ → Φ r v₁ ≤ Φ r v₂

/-- Monotonicity of a chance evaluator in the continuation payoff `u`. -/
def ChanceMono (E : ProbDist S R → (S → R) → R) : Prop :=
  ∀ P u₁ u₂, (∀ s, u₁ s ≤ u₂ s) → E P u₁ ≤ E P u₂

/-- Monotonicity of an action aggregator in `q`. -/
def AggMono (g : (A → R) → R) : Prop :=
  ∀ q₁ q₂, (∀ a, q₁ a ≤ q₂ a) → g q₁ ≤ g q₂

/-- A `BellmanSpec` is structurally monotone when its `combine`, `chanceEval`, and `backupAgg`
slots are monotone. -/
structure IsMonotone (spec : BellmanSpec S A R) : Prop where
  combine_mono : CombineMono spec.combine
  chance_mono : ChanceMono spec.chanceEval
  agg_mono : AggMono spec.backupAgg

lemma bellmanOp_mono {spec : BellmanSpec S A R} (hm : spec.IsMonotone) (M : MDP S A R)
    {V₁ V₂ : S → R} (hV : ∀ s, V₁ s ≤ V₂ s) (s : S) :
    spec.bellmanOp M V₁ s ≤ spec.bellmanOp M V₂ s :=
  hm.agg_mono _ _ fun _ =>
    hm.chance_mono _ _ _ fun s' =>
      hm.combine_mono _ _ _ (hV s')

lemma valueIter_mono {spec : BellmanSpec S A R} (hm : spec.IsMonotone) (M : MDP S A R)
    {V₁ V₂ : S → R} (hV : ∀ s, V₁ s ≤ V₂ s) :
    ∀ h s, spec.valueIter M V₁ h s ≤ spec.valueIter M V₂ h s
  | 0, s => hV s
  | h + 1, s => by
      simp only [valueIter, Function.iterate_succ_apply']
      exact bellmanOp_mono hm M (valueIter_mono hm M hV h) s

/-! ### Preservation Lemmas for Composable Modifiers -/

section MonoPreservation

lemma withReward_isMonotone (f : R → R) {spec : BellmanSpec S A R} (hm : spec.IsMonotone) :
    (withReward f spec).IsMonotone :=
  ⟨hm.combine_mono, hm.chance_mono, hm.agg_mono⟩

lemma withStaticBeliefWarp_isMonotone (W : ProbDist S R → ProbDist S R)
    {spec : BellmanSpec S A R} (hm : spec.IsMonotone) :
    (withStaticBeliefWarp W spec).IsMonotone where
  combine_mono := hm.combine_mono
  chance_mono P u₁ u₂ hu := hm.chance_mono (W P) u₁ u₂ hu
  agg_mono := hm.agg_mono

lemma withExecutionPolicy_isMonotone (σ : (A → R) → ProbDist A R)
    {spec : BellmanSpec S A R} (hm : spec.IsMonotone) :
    (withExecutionPolicy σ spec).IsMonotone :=
  ⟨hm.combine_mono, hm.chance_mono, hm.agg_mono⟩

lemma withChoiceRule_isMonotone {σ : (A → R) → ProbDist A R}
    (hσ : AggMono (fun q => (σ q).expect q))
    {spec : BellmanSpec S A R} (hm : spec.IsMonotone) :
    (withChoiceRule σ spec).IsMonotone where
  combine_mono := hm.combine_mono
  chance_mono := hm.chance_mono
  agg_mono := hσ

section OrderedMono

variable [IsStrictOrderedRing R]

lemma rational_isMonotone [DecidableEq A] [Nonempty A] {γ : R} (hγ : 0 ≤ γ) :
    (rational (S := S) (A := A) γ).IsMonotone where
  combine_mono r _ _ hv := add_le_add_right (mul_le_mul_of_nonneg_left hv hγ) r
  chance_mono P _ _ hu := P.expect_mono hu
  agg_mono _ _ hq := finMax_mono hq

lemma withMyopicDiscount_isMonotone {γ' : R} (hγ' : 0 ≤ γ')
    {spec : BellmanSpec S A R} (hm : spec.IsMonotone) :
    (withMyopicDiscount γ' spec).IsMonotone where
  combine_mono r _ _ hv := add_le_add_right (mul_le_mul_of_nonneg_left hv hγ') r
  chance_mono := hm.chance_mono
  agg_mono := hm.agg_mono

lemma withExtremal_isMonotone {α : R} (hα : 0 ≤ α)
    {spec : BellmanSpec S A R} (hm : spec.IsMonotone) :
    (withExtremal α spec).IsMonotone where
  combine_mono r _ _ hv :=
    max_le_max_left r (add_le_add_right (mul_le_mul_of_nonneg_left hv hα) _)
  chance_mono := hm.chance_mono
  agg_mono := hm.agg_mono

lemma withEpsilonGreedy_isMonotone [DecidableEq A] [Nonempty A]
    (ε : R) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (base : ProbDist A R)
    {spec : BellmanSpec S A R} (hm : spec.IsMonotone) :
    (withEpsilonGreedy ε hε0 hε1 base spec).IsMonotone := by
  refine withChoiceRule_isMonotone (fun q₁ q₂ hq => ?_) hm
  dsimp only
  rw [ProbDist.expect_mix, ProbDist.expect_mix, expect_argmaxPolicy, expect_argmaxPolicy]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (finMax_mono hq) (sub_nonneg.mpr hε1))
    (mul_le_mul_of_nonneg_left (base.expect_mono hq) hε0)

end OrderedMono

end MonoPreservation

section Lipschitz

variable [Nonempty S] [Nonempty A]

/-- `L`-Lipschitz continuity of a continuation combiner in its future-value argument `v`. -/
def CombineLipschitz (L : R) (Φ : R → R → R) : Prop :=
  ∀ r v₁ v₂, |Φ r v₁ - Φ r v₂| ≤ L * |v₁ - v₂|

/-- 1-Lipschitz (non-expansive) chance evaluation in the supremum norm. -/
def ChanceNonExpansive (E : ProbDist S R → (S → R) → R) : Prop :=
  ∀ P u₁ u₂, |E P u₁ - E P u₂| ≤ finMax (fun s => |u₁ s - u₂ s|)

/-- 1-Lipschitz (non-expansive) action aggregation in the supremum norm. -/
def AggNonExpansive (g : (A → R) → R) : Prop :=
  ∀ q₁ q₂, |g q₁ - g q₂| ≤ finMax (fun a => |q₁ a - q₂ a|)

/-- A `BellmanSpec` is structurally `L`-Lipschitz when `combine` is `L`-Lipschitz (`0 ≤ L`)
and both `chanceEval` and `backupAgg` are non-expansive. -/
structure IsLipschitz (L : R) (spec : BellmanSpec S A R) : Prop where
  L_nonneg : 0 ≤ L
  combine_lip : CombineLipschitz L spec.combine
  chance_ne : ChanceNonExpansive spec.chanceEval
  agg_ne : AggNonExpansive spec.backupAgg

/-- **Modular `ℝ`-free Bellman Lipschitz Bound**:
For any `L`-Lipschitz `BellmanSpec`, `|T V₁ s - T V₂ s| ≤ L * sup_{s'} |V₁ s' - V₂ s'|`. -/
theorem abs_bellmanOp_sub_le [IsStrictOrderedRing R] {L : R} {spec : BellmanSpec S A R}
    (hl : spec.IsLipschitz L) (M : MDP S A R) (V₁ V₂ : S → R) (s : S) :
    |spec.bellmanOp M V₁ s - spec.bellmanOp M V₂ s| ≤ L * finMax (fun s' => |V₁ s' - V₂ s'|) := by
  calc |spec.bellmanOp M V₁ s - spec.bellmanOp M V₂ s|
      ≤ finMax (fun a => |spec.qVal M V₁ s a - spec.qVal M V₂ s a|) :=
        hl.agg_ne _ _
    _ ≤ L * finMax (fun s' => |V₁ s' - V₂ s'|) := by
        refine finMax_le_iff.mpr fun a => ?_
        calc |spec.qVal M V₁ s a - spec.qVal M V₂ s a|
            ≤ finMax (fun s' =>
                |spec.combine (spec.rewardMap (M.reward s a s')) (V₁ s') -
                 spec.combine (spec.rewardMap (M.reward s a s')) (V₂ s')|) :=
              hl.chance_ne _ _ _
          _ ≤ L * finMax (fun s' => |V₁ s' - V₂ s'|) := by
              refine finMax_le_iff.mpr fun s' => ?_
              exact le_trans (hl.combine_lip _ _ _)
                (mul_le_mul_of_nonneg_left (le_finMax (fun x => |V₁ x - V₂ x|) s') hl.L_nonneg)

lemma withReward_isLipschitz (f : R → R) {L : R} {spec : BellmanSpec S A R}
    (hl : spec.IsLipschitz L) : (withReward f spec).IsLipschitz L :=
  ⟨hl.L_nonneg, hl.combine_lip, hl.chance_ne, hl.agg_ne⟩

lemma withStaticBeliefWarp_isLipschitz (W : ProbDist S R → ProbDist S R)
    {L : R} {spec : BellmanSpec S A R} (hl : spec.IsLipschitz L) :
    (withStaticBeliefWarp W spec).IsLipschitz L where
  L_nonneg := hl.L_nonneg
  combine_lip := hl.combine_lip
  chance_ne P u₁ u₂ := hl.chance_ne (W P) u₁ u₂
  agg_ne := hl.agg_ne

lemma withExecutionPolicy_isLipschitz (σ : (A → R) → ProbDist A R)
    {L : R} {spec : BellmanSpec S A R} (hl : spec.IsLipschitz L) :
    (withExecutionPolicy σ spec).IsLipschitz L :=
  ⟨hl.L_nonneg, hl.combine_lip, hl.chance_ne, hl.agg_ne⟩

lemma withChoiceRule_isLipschitz {σ : (A → R) → ProbDist A R}
    (hσ : AggNonExpansive (fun q => (σ q).expect q))
    {L : R} {spec : BellmanSpec S A R} (hl : spec.IsLipschitz L) :
    (withChoiceRule σ spec).IsLipschitz L where
  L_nonneg := hl.L_nonneg
  combine_lip := hl.combine_lip
  chance_ne := hl.chance_ne
  agg_ne := hσ

section OrderedLipschitz

variable [IsStrictOrderedRing R]

lemma rational_isLipschitz [DecidableEq A] {γ : R} (hγ : 0 ≤ γ) :
    (rational (S := S) (A := A) γ).IsLipschitz γ where
  L_nonneg := hγ
  combine_lip r v₁ v₂ := by
    dsimp only [rational]
    have hsub : (r + γ * v₁) - (r + γ * v₂) = γ * (v₁ - v₂) := by ring
    rw [hsub, abs_mul, abs_of_nonneg hγ]
  chance_ne P u₁ u₂ := P.abs_expect_sub_le u₁ u₂
  agg_ne q₁ q₂ := abs_finMax_sub_le (fun a => le_finMax (fun x => |q₁ x - q₂ x|) a)

lemma withMyopicDiscount_isLipschitz {γ' : R} (hγ' : 0 ≤ γ')
    {L : R} {spec : BellmanSpec S A R} (hl : spec.IsLipschitz L) :
    (withMyopicDiscount γ' spec).IsLipschitz γ' where
  L_nonneg := hγ'
  combine_lip r v₁ v₂ := by
    dsimp only [withMyopicDiscount, withCombine]
    have hsub : (r + γ' * v₁) - (r + γ' * v₂) = γ' * (v₁ - v₂) := by ring
    rw [hsub, abs_mul, abs_of_nonneg hγ']
  chance_ne := hl.chance_ne
  agg_ne := hl.agg_ne

private lemma abs_max_left_sub_le (r x y : R) : |max r x - max r y| ≤ |x - y| := by
  rw [abs_le]
  constructor
  · have h1 : y - x ≤ |x - y| := by
      rw [← abs_neg, neg_sub]
      exact le_abs_self _
    have h2 : max r y ≤ max r x + |x - y| := max_le
      (le_add_of_le_of_nonneg (le_max_left r x) (abs_nonneg _))
      (le_trans (by linarith) (add_le_add_left (le_max_right r x) |x - y|))
    linarith
  · have h1 : x - y ≤ |x - y| := le_abs_self _
    have h2 : max r x ≤ max r y + |x - y| := max_le
      (le_add_of_le_of_nonneg (le_max_left r y) (abs_nonneg _))
      (le_trans (by linarith) (add_le_add_left (le_max_right r y) |x - y|))
    linarith

lemma withExtremal_isLipschitz {α : R} (hα : 0 ≤ α)
    {L : R} {spec : BellmanSpec S A R} (hl : spec.IsLipschitz L) :
    (withExtremal α spec).IsLipschitz α where
  L_nonneg := hα
  combine_lip r v₁ v₂ := by
    dsimp only [withExtremal, withCombine]
    have h1 := abs_max_left_sub_le r ((1 - α) * r + α * v₁) ((1 - α) * r + α * v₂)
    have hsub : ((1 - α) * r + α * v₁) - ((1 - α) * r + α * v₂) = α * (v₁ - v₂) := by ring
    rw [hsub, abs_mul, abs_of_nonneg hα] at h1
    exact h1
  chance_ne := hl.chance_ne
  agg_ne := hl.agg_ne

lemma withEpsilonGreedy_isLipschitz [DecidableEq A]
    (ε : R) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (base : ProbDist A R)
    {L : R} {spec : BellmanSpec S A R} (hl : spec.IsLipschitz L) :
    (withEpsilonGreedy ε hε0 hε1 base spec).IsLipschitz L := by
  refine withChoiceRule_isLipschitz (fun q₁ q₂ => ?_) hl
  dsimp only
  rw [ProbDist.expect_mix, ProbDist.expect_mix, expect_argmaxPolicy, expect_argmaxPolicy]
  have hsub : ((1 - ε) * finMax q₁ + ε * base.expect q₁) -
      ((1 - ε) * finMax q₂ + ε * base.expect q₂) =
      (1 - ε) * (finMax q₁ - finMax q₂) + ε * (base.expect q₁ - base.expect q₂) := by ring
  rw [hsub]
  calc |(1 - ε) * (finMax q₁ - finMax q₂) + ε * (base.expect q₁ - base.expect q₂)|
      ≤ |(1 - ε) * (finMax q₁ - finMax q₂)| + |ε * (base.expect q₁ - base.expect q₂)| :=
        abs_add_le _ _
    _ = (1 - ε) * |finMax q₁ - finMax q₂| + ε * |base.expect q₁ - base.expect q₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε1), abs_of_nonneg hε0]
    _ ≤ (1 - ε) * finMax (fun a => |q₁ a - q₂ a|) + ε * finMax (fun a => |q₁ a - q₂ a|) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (abs_finMax_sub_le (fun a => le_finMax (fun x => |q₁ x - q₂ x|) a))
            (sub_nonneg.mpr hε1))
          (mul_le_mul_of_nonneg_left (base.abs_expect_sub_le q₁ q₂) hε0)
    _ = finMax (fun a => |q₁ a - q₂ a|) := by ring

end OrderedLipschitz

end Lipschitz

/-! ### Real Banach Fixed-Point Bridge (`R := ℝ`) -/

section RealFixedPoint

variable [Nonempty S] [Nonempty A]

lemma pi_dist_eq_finMax (V₁ V₂ : S → ℝ) :
    dist V₁ V₂ = finMax (fun s => |V₁ s - V₂ s|) := by
  apply le_antisymm
  · rw [dist_pi_le_iff (le_trans (abs_nonneg _) (le_finMax (fun s => |V₁ s - V₂ s|)
      (Classical.arbitrary S)))]
    intro s
    rw [Real.dist_eq]
    exact le_finMax (fun s => |V₁ s - V₂ s|) s
  · refine finMax_le_iff.mpr fun s => ?_
    rw [← Real.dist_eq]
    exact dist_le_pi_dist V₁ V₂ s

/-- Every structurally `L`-Lipschitz `BellmanSpec` over `ℝ` with `L < 1` induces a
`ContractingWith` Bellman operator on `S → ℝ`. -/
theorem bellmanOp_contractingWith {L : ℝ} {spec : BellmanSpec S A ℝ}
    (hl : spec.IsLipschitz L) (hL_lt : L < 1) (M : MDP S A ℝ) :
    ContractingWith ⟨L, hl.L_nonneg⟩ (spec.bellmanOp M) := by
  refine ⟨by exact_mod_cast hL_lt, LipschitzWith.of_dist_le_mul fun V₁ V₂ => ?_⟩
  rw [pi_dist_eq_finMax, pi_dist_eq_finMax]
  refine finMax_le_iff.mpr fun s => ?_
  exact abs_bellmanOp_sub_le hl M V₁ V₂ s

/-- Unique Banach fixed-point value function `V*` for any contractive `BellmanSpec`. -/
noncomputable def fixedPointVal {L : ℝ} {spec : BellmanSpec S A ℝ}
    (hl : spec.IsLipschitz L) (hL_lt : L < 1) (M : MDP S A ℝ) : S → ℝ :=
  (bellmanOp_contractingWith hl hL_lt M).fixedPoint (spec.bellmanOp M)

theorem bellmanOp_fixedPointVal {L : ℝ} {spec : BellmanSpec S A ℝ}
    (hl : spec.IsLipschitz L) (hL_lt : L < 1) (M : MDP S A ℝ) :
    spec.bellmanOp M (spec.fixedPointVal hl hL_lt M) = spec.fixedPointVal hl hL_lt M :=
  (bellmanOp_contractingWith hl hL_lt M).fixedPoint_isFixedPt

theorem fixedPointVal_unique {L : ℝ} {spec : BellmanSpec S A ℝ}
    (hl : spec.IsLipschitz L) (hL_lt : L < 1) (M : MDP S A ℝ) {V : S → ℝ}
    (hfix : spec.bellmanOp M V = V) :
    V = spec.fixedPointVal hl hL_lt M :=
  (bellmanOp_contractingWith hl hL_lt M).fixedPoint_unique hfix

/-- Geometric convergence of value iteration `valueIter spec M V₀ h → fixedPointVal`. -/
theorem valueIter_tendsto_fixedPointVal {L : ℝ} {spec : BellmanSpec S A ℝ}
    (hl : spec.IsLipschitz L) (hL_lt : L < 1) (M : MDP S A ℝ) (V₀ : S → ℝ) :
    Filter.Tendsto (spec.valueIter M V₀) Filter.atTop
      (nhds (spec.fixedPointVal hl hL_lt M)) :=
  (bellmanOp_contractingWith hl hL_lt M).tendsto_iterate_fixedPoint V₀

/-- Stationary policy extracted from the unique Banach fixed point `V*`. -/
noncomputable def fixedPointPolicy {L : ℝ} {spec : BellmanSpec S A ℝ}
    (hl : spec.IsLipschitz L) (hL_lt : L < 1) (M : MDP S A ℝ) : Policy S A ℝ :=
  spec.extractPolicy M (spec.fixedPointVal hl hL_lt M)

/-- URMDP planner mapping each `θ` to the unique fixed-point policy of `U.toMDP θ`. -/
noncomputable def fixedPointPlanner {L : ℝ} {spec : BellmanSpec S A ℝ}
    (hl : spec.IsLipschitz L) (hL_lt : L < 1) (U : URMDP S A Θ ℝ) : Planner S A Θ ℝ :=
  fun θ => spec.fixedPointPolicy hl hL_lt (U.toMDP θ)

end RealFixedPoint

end BellmanSpec

end BellmanSpec

end Rati.Irrationality
