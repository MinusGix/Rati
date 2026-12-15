/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Cartesian.Dilemmas
import Rati.Math.FinExtrema
import Rati.LogicalInduction.Imprecise

/-!
# Finite `ℝ`-Free Infra-Bayesianism on Cartesian Frames (`Chu(W)`)

This module formalizes the finite, `ℚ`-valued algebraic core of Kosoy & Diffractor's
**Infra-Bayesian Decision Theory** directly on Cartesian Frames (`Rati.Cartesian`), bridging
simultaneously to **Walley's Coherent Lower Previsions** (`Rati.LogicalInduction.Imprecise`)
and **Policy-Level UDT 1.1** (`Rati.Cartesian.Decision`, `Rati.Cartesian.Dilemmas`):

## Main Results

1. **§1 Finite `sa`-Measures (`AMeasure E`) & Infra-Distributions (`InfraDist E`)**:
   * `AMeasure E`: affine measure `(m : E → ℚ, b : ℚ)` with `m ≥ 0`, evaluating `f : E → ℚ` by
     `∑ e, m e * f e + b`.
   * `InfraDist E`: finite nonempty credal family of `sa`-measures evaluated by worst-case
     expectation `Θ.eval f := finMin (fun i => (Θ.val i).eval f)`.
   * Full Walley / Kosoy functional axioms: monotonicity (`eval_mono`), exact **concavity**
     (`eval_concave`), superadditivity (`eval_add_ge`), shift equivariance (`eval_add_const`),
     positive homogeneity (`eval_smul`), **convex-hull invariance** (`eval_insert_convexCombo`),
     and **upper-closure / domination invariance** (`eval_insert_dominated`).
2. **§2 Direct Bridge to `Rati.LogicalInduction.Imprecise`**:
   * `InfraDist.toBidAskMarket`: induces a Walley `[bid, ask]` market (`Θ.eval`, `Θ.upperEval`)
     over any claim valuation `eval : E → Φ → ℚ`.
   * **`infraDist_toBidAskMarket_isBidAskLI`**: proved unexploitable against `Set.univ` (all
     traders!) via `walley_envelope_isBidAskLI`.
3. **§3 Exact 3-Way Dynamic Consistency Hierarchy (`Credal ⊊ Sub-Prob ⊊ sa-Measures`)**:
   * **`infraUpdate_exact_scaling` & `infraUpdate_dynamic_consistency`**: updating an `InfraDist`
     on an event `S` with global normalizer `Z > 0` and off-event offset
     `b' = (b + ∑_{e ∉ S} m e * u_off e) / Z` satisfies
     `Θ.eval f = Z * (Θ.infraUpdate S u_off Z hZ).eval f` for every `f` agreeing with
     `u_off` outside `S`, yielding **exact dynamic consistency** and chain composition
     (`infraUpdate_inter`).
   * **`credal_bayes_reverses_preference`**: explicit 3-world `ℚ` counterexample proving plain
     credal-set Bayes updating (`μ_i ↦ μ_i(· | S)`) **reverses strict preferences** even when
     off-event utility is `0`!
   * **`subprob_reverses_preference_nonzero_off`**: explicit 3-world `ℚ` counterexample proving
     global-normalized sub-probability updating (`b = 0`) **still reverses strict preferences**
     when off-event utility is nonzero (`u(T) = 1`), whereas `infraUpdate` preserves the exact
     ex-ante ranking—demonstrating that the affine offset `b` is strictly necessary!
4. **§4 Infra-Bayesian Cartesian Frames (`InfraFrame W`), Chu Duality, & Knightian Randomization**:
   * `InfraFrame W`, morphism pushforward preservation (`infraEU_eq_of_hom_pushforward`),
     zero precommitment incentive (`infra_no_precommit_incentive`), multiplicative time dynamic
     consistency (`infra_dynamic_consistency_externalPart`), Chu-dual minimax bound
     (`infra_le_dual_minimax`), and **Knightian Value of Randomization**
     (`knightian_mixed_strictly_beats_pure`: even on a purely causal frame, mixing `50/50`
     strictly beats every pure policy against Murphy, contrasting with
     `MixedPolicy.pure_achieves_mixed_opt_of_causal`).
5. **§5 The Nirvana Trick Theorem & Concrete Dilemma Instantiations**:
   * Constructs a **100% causal (policy-independent)** `StructuralModel` (`nirvanaSCM`) with
     Nirvana sentinel `none : Option W` (payoff `M`) and causal `InfraDist` `nirvanaInfra`.
   * **`nirvana_trick_exact_of_faithful`**: for any finite `PolicyProblem` with faithful support
     and finite `M ≥ U_min + (U_max - U_min) / p_min`, causal Infra-Bayesian maximin reproduces
     `P.policyEU π` **identically** for every policy `π`, yielding `IsInfraOpt ↔ P.IsUDT11`!
   * **Zero-Support Nirvana Phase Collapse (`zeroErrorTransparentNewcomb_nirvana_collapse`)**:
     proves that `HasFaithfulSupport` is *necessary* — in 100%-accurate Transparent Newcomb
     (`ε = 0`), where `Empty` is unreached under one-boxing, every policy `π` has a counterfeit
     two-boxing mimic `π₀` (`π₀ true = false, π₀ false = π false`) that avoids Nirvana, collapsing
     `alwaysOneBox` from `$1,000,000` to `≤ $0` and `id` to `≤ $1,000` for *every* `M : ℚ`,
     making `alwaysTwoBox` Nirvana-optimal! Contrasts sharply with `ε = 1/100`
     (`transparentNewcomb_nirvana_exact`, `$990,010`)!
   * Direct instantiations on `Rati.Cartesian.Dilemmas`: `newcomb_nirvana_onebox`,
     `transparentNewcomb_nirvana_id`, `parfitHitchhiker_nirvana_pays`, and
     `counterfactualMugging_nirvana_pays`.
-/

namespace Rati.Cartesian.InfraBayesian

open scoped BigOperators
open Rati.Cartesian Rati.Math Rati.LogicalInduction Rati.LogicalInduction.Imprecise

/-! ## §1 Finite `sa`-Measures (`AMeasure`) and Infra-Distributions (`InfraDist`) -/

/-- A finite **affine measure** (`sa`-measure) on `E`: a nonnegative weight function `m : E → ℚ`
paired with an affine off-history offset `b : ℚ`. It acts on bounded utility functions `f : E → ℚ`
by `μ.eval f = (∑ e, μ.m e * f e) + μ.b`. -/
structure AMeasure (E : Type) where
  m : E → ℚ
  b : ℚ
  m_nonneg : ∀ e, 0 ≤ m e

namespace AMeasure

variable {E : Type}

/-- Evaluate an `sa`-measure on a payoff function `f : E → ℚ`. -/
def eval [Fintype E] (μ : AMeasure E) (f : E → ℚ) : ℚ :=
  (∑ e : E, μ.m e * f e) + μ.b

/-- Total measure mass `∑ e, μ.m e`. -/
def mass [Fintype E] (μ : AMeasure E) : ℚ :=
  ∑ e : E, μ.m e

/-- A crisp (zero-offset) `sa`-measure `b = 0`. -/
def IsCrisp (μ : AMeasure E) : Prop :=
  μ.b = 0

/-- A standard probability distribution embedded as an `sa`-measure (`mass = 1` and `b = 0`). -/
def IsProb [Fintype E] (μ : AMeasure E) : Prop :=
  μ.mass = 1 ∧ μ.b = 0

/-- Embed a nonnegative distribution `p : E → ℚ` with zero offset `b = 0`. -/
def ofWeights (p : E → ℚ) (hp : ∀ e, 0 ≤ p e) : AMeasure E where
  m := p
  b := 0
  m_nonneg := hp

/-- Point mass `δ_{e₀}` at a single environment state `e₀`. -/
def dirac [DecidableEq E] (e₀ : E) : AMeasure E where
  m e := if e = e₀ then 1 else 0
  b := 0
  m_nonneg e := by split_ifs <;> norm_num

@[simp]
theorem eval_dirac [Fintype E] [DecidableEq E] (e₀ : E) (f : E → ℚ) :
    (dirac e₀).eval f = f e₀ := by
  unfold eval dirac
  simp only [add_zero]
  have h1 : (∑ e : E, (if e = e₀ then (1 : ℚ) else 0) * f e) =
      ∑ e : E, if e = e₀ then f e else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [h1, Finset.sum_ite_eq' Finset.univ e₀]
  simp

/-- Scale an `sa`-measure by a nonnegative rational `c ≥ 0`. -/
def scale (c : ℚ) (hc : 0 ≤ c) (μ : AMeasure E) : AMeasure E where
  m e := c * μ.m e
  b := c * μ.b
  m_nonneg e := mul_nonneg hc (μ.m_nonneg e)

/-- Convex combination `t • μ + (1 - t) • ν` for `t ∈ [0, 1]`. -/
def convexCombo (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (μ ν : AMeasure E) : AMeasure E where
  m e := t * μ.m e + (1 - t) * ν.m e
  b := t * μ.b + (1 - t) * ν.b
  m_nonneg e := add_nonneg (mul_nonneg ht0 (μ.m_nonneg e))
    (mul_nonneg (sub_nonneg.mpr ht1) (ν.m_nonneg e))

theorem mass_nonneg [Fintype E] (μ : AMeasure E) : 0 ≤ μ.mass :=
  Finset.sum_nonneg fun e _ => μ.m_nonneg e

theorem eval_mono [Fintype E] (μ : AMeasure E) {f g : E → ℚ} (h : ∀ e, f e ≤ g e) :
    μ.eval f ≤ μ.eval g := by
  unfold eval
  refine add_le_add ?_ le_rfl
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (μ.m_nonneg e)

theorem eval_const [Fintype E] (μ : AMeasure E) (c : ℚ) :
    μ.eval (fun _ => c) = μ.mass * c + μ.b := by
  unfold eval mass
  rw [Finset.sum_mul]

theorem eval_add_const [Fintype E] (μ : AMeasure E) (f : E → ℚ) (c : ℚ) :
    μ.eval (fun e => f e + c) = μ.eval f + μ.mass * c := by
  unfold eval mass
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_mul]
  ring

theorem eval_add [Fintype E] (μ : AMeasure E) (f g : E → ℚ) :
    μ.eval (fun e => f e + g e) = μ.eval f + μ.eval g - μ.b := by
  unfold eval
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  ring

theorem eval_smul [Fintype E] (μ : AMeasure E) (c : ℚ) (f : E → ℚ) :
    μ.eval (fun e => c * f e) = c * μ.eval f + (1 - c) * μ.b := by
  unfold eval
  have h : (∑ e : E, μ.m e * (c * f e)) = c * ∑ e : E, μ.m e * f e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [h]
  ring

theorem eval_affineCombo [Fintype E] (μ : AMeasure E) (t : ℚ) (f g : E → ℚ) :
    μ.eval (fun e => t * f e + (1 - t) * g e) = t * μ.eval f + (1 - t) * μ.eval g := by
  unfold eval
  have h : (∑ e : E, μ.m e * (t * f e + (1 - t) * g e)) =
      t * (∑ e : E, μ.m e * f e) + (1 - t) * (∑ e : E, μ.m e * g e) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [h]
  ring

theorem eval_scale [Fintype E] (c : ℚ) (hc : 0 ≤ c) (μ : AMeasure E) (f : E → ℚ) :
    (μ.scale c hc).eval f = c * μ.eval f := by
  unfold eval scale
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem eval_convexCombo [Fintype E] (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (μ ν : AMeasure E) (f : E → ℚ) :
    (convexCombo t ht0 ht1 μ ν).eval f = t * μ.eval f + (1 - t) * ν.eval f := by
  unfold eval convexCombo
  have h : (∑ e : E, (t * μ.m e + (1 - t) * ν.m e) * f e) =
      t * (∑ e : E, μ.m e * f e) + (1 - t) * (∑ e : E, ν.m e * f e) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [h]
  ring

/-- Push an `sa`-measure forward along a map `h : F → E`: preserves the affine offset `b`
and pushes the measure weights forward along `h`. -/
def pushforward {F : Type} [Fintype F] [DecidableEq E]
    (h : F → E) (μ : AMeasure F) : AMeasure E where
  m e := ∑ f : F, if h f = e then μ.m f else 0
  b := μ.b
  m_nonneg e := Finset.sum_nonneg fun f _ => by
    split_ifs
    · exact μ.m_nonneg f
    · exact le_rfl

theorem eval_pushforward {F : Type} [Fintype E] [Fintype F] [DecidableEq E]
    (h : F → E) (μ : AMeasure F) (u : E → ℚ) :
    (μ.pushforward h).eval u = μ.eval (fun f => u (h f)) := by
  unfold eval pushforward
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 : (∑ e : E, (if h f = e then μ.m f else 0) * u e) =
      ∑ e : E, if e = h f then μ.m f * u e else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : h f = e
    · subst he; simp
    · simp [he, Ne.symm he]
  rw [h1, Finset.sum_ite_eq' Finset.univ (h f)]
  simp

end AMeasure

/-- A finite nonempty **Infra-Distribution** on `E`: a finite credal family of `sa`-measures
representing Knightian uncertainty (Murphy's choice set). -/
structure InfraDist (E : Type) where
  Idx : Type
  idxFintype : Fintype Idx
  idxNonempty : Nonempty Idx
  val : Idx → AMeasure E

attribute [instance] InfraDist.idxFintype InfraDist.idxNonempty

namespace InfraDist

variable {E : Type}

/-- Lower expectation (pessimistic / Murphy maximin evaluation) of `f : E → ℚ`. -/
def eval [Fintype E] (Θ : InfraDist E) (f : E → ℚ) : ℚ :=
  finMin (fun i : Θ.Idx => (Θ.val i).eval f)

/-- Upper expectation (optimistic evaluation) of `f : E → ℚ`. -/
def upperEval [Fintype E] (Θ : InfraDist E) (f : E → ℚ) : ℚ :=
  finMax (fun i : Θ.Idx => (Θ.val i).eval f)

/-- Singleton (sharp) infra-distribution containing a single `sa`-measure `μ`. -/
def singleton (μ : AMeasure E) : InfraDist E where
  Idx := Unit
  idxFintype := inferInstance
  idxNonempty := ⟨()⟩
  val _ := μ

@[simp]
theorem eval_singleton [Fintype E] (μ : AMeasure E) (f : E → ℚ) :
    (singleton μ).eval f = μ.eval f := by
  change finMin (fun _ : Unit => μ.eval f) = μ.eval f
  exact finMin_const (μ.eval f)

/-- Full Knightian ignorance over `E`: Murphy can pick any point mass `δ_e` (`e : E`). -/
def fullIgnorance [Fintype E] [Nonempty E] [DecidableEq E] : InfraDist E where
  Idx := E
  idxFintype := inferInstance
  idxNonempty := inferInstance
  val := AMeasure.dirac

@[simp]
theorem eval_fullIgnorance [Fintype E] [Nonempty E] [DecidableEq E] (f : E → ℚ) :
    (fullIgnorance (E := E)).eval f = finMin f := by
  change finMin (fun e : E => (AMeasure.dirac e).eval f) = finMin f
  simp_rw [AMeasure.eval_dirac]

/-- Adjoin an extra `sa`-measure `ν` to `Θ` (index type `Option Θ.Idx`). -/
def insert (Θ : InfraDist E) (ν : AMeasure E) : InfraDist E where
  Idx := Option Θ.Idx
  idxFintype := inferInstance
  idxNonempty := ⟨none⟩
  val
    | none => ν
    | some i => Θ.val i

/-- Push an `InfraDist` forward along a map `h : F → E`. -/
def pushforward {F : Type} [Fintype F] [DecidableEq E]
    (h : F → E) (Θ : InfraDist F) : InfraDist E where
  Idx := Θ.Idx
  idxFintype := Θ.idxFintype
  idxNonempty := Θ.idxNonempty
  val i := (Θ.val i).pushforward h

theorem eval_pushforward {F : Type} [Fintype E] [Fintype F] [DecidableEq E]
    (h : F → E) (Θ : InfraDist F) (u : E → ℚ) :
    (Θ.pushforward h).eval u = Θ.eval (fun f => u (h f)) := by
  unfold eval pushforward
  congr 1
  funext i
  exact (Θ.val i).eval_pushforward h u

/-! ### Coherent Lower Prevision & Concavity Axioms -/

theorem eval_le [Fintype E] (Θ : InfraDist E) (f : E → ℚ) (i : Θ.Idx) :
    Θ.eval f ≤ (Θ.val i).eval f :=
  finMin_le _ i

theorem le_eval_iff [Fintype E] (Θ : InfraDist E) (f : E → ℚ) (c : ℚ) :
    c ≤ Θ.eval f ↔ ∀ i : Θ.Idx, c ≤ (Θ.val i).eval f :=
  le_finMin_iff

/-- Murphy witness: the minimum is always attained by some `sa`-measure `i : Θ.Idx`. -/
theorem eval_exists [Fintype E] (Θ : InfraDist E) (f : E → ℚ) :
    ∃ i : Θ.Idx, Θ.eval f = (Θ.val i).eval f :=
  finMin_exists _

theorem eval_le_upperEval [Fintype E] (Θ : InfraDist E) (f : E → ℚ) :
    Θ.eval f ≤ Θ.upperEval f :=
  finMin_le_finMax _

/-- **Monotonicity**: pointwise larger utility yields weakly higher infra-expectation. -/
theorem eval_mono [Fintype E] (Θ : InfraDist E) {f g : E → ℚ} (h : ∀ e, f e ≤ g e) :
    Θ.eval f ≤ Θ.eval g :=
  finMin_mono fun i => (Θ.val i).eval_mono h

/-- **Exact Concavity** (holds for *all* `sa`-measures, regardless of `b` or total mass!):
`t * Θ.eval f + (1 - t) * Θ.eval g ≤ Θ.eval (t • f + (1 - t) • g)`. -/
theorem eval_concave [Fintype E] (Θ : InfraDist E) {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (f g : E → ℚ) :
    t * Θ.eval f + (1 - t) * Θ.eval g ≤ Θ.eval (fun e => t * f e + (1 - t) * g e) := by
  rw [le_eval_iff]
  intro i
  rw [(Θ.val i).eval_affineCombo t f g]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Θ.eval_le f i) ht0)
    (mul_le_mul_of_nonneg_left (Θ.eval_le g i) (sub_nonneg.mpr ht1))

/-- **Superadditivity** (Walley's coherent lower prevision axiom when `b ≤ 0`, in particular for
all crisp `b = 0` credal sets). -/
theorem eval_add_ge [Fintype E] (Θ : InfraDist E) (hb : ∀ i, (Θ.val i).b ≤ 0) (f g : E → ℚ) :
    Θ.eval f + Θ.eval g ≤ Θ.eval (fun e => f e + g e) := by
  rw [le_eval_iff]
  intro i
  rw [(Θ.val i).eval_add f g]
  have h1 := Θ.eval_le f i
  have h2 := Θ.eval_le g i
  linarith [hb i]

/-- **Positive Homogeneity** (for crisp `b = 0` infra-distributions). -/
theorem eval_smul [Fintype E] (Θ : InfraDist E) (hb : ∀ i, (Θ.val i).IsCrisp)
    {c : ℚ} (hc : 0 ≤ c) (f : E → ℚ) :
    Θ.eval (fun e => c * f e) = c * Θ.eval f := by
  unfold eval
  have h : (fun i : Θ.Idx => (Θ.val i).eval (fun e => c * f e)) =
      (fun i : Θ.Idx => c * (Θ.val i).eval f) := by
    funext i
    rw [(Θ.val i).eval_smul c f, hb i]
    ring
  rw [h, finMin_mul_nonneg hc]

/-- **Shift Equivariance** (when every `sa`-measure has unit mass `mass = 1`). -/
theorem eval_add_const [Fintype E] (Θ : InfraDist E) (hm : ∀ i, (Θ.val i).mass = 1)
    (f : E → ℚ) (c : ℚ) :
    Θ.eval (fun e => f e + c) = Θ.eval f + c := by
  unfold eval
  have h : (fun i : Θ.Idx => (Θ.val i).eval (fun e => f e + c)) =
      (fun i : Θ.Idx => (Θ.val i).eval f + c) := by
    funext i
    rw [(Θ.val i).eval_add_const f c, hm i, one_mul]
  rw [h, finMin_add_const]

/-- **Convex-Hull Invariance**: adjoining any convex combination of two `sa`-measures already in `Θ`
leaves `Θ.eval f` **identically unchanged** for every payoff function `f`! -/
theorem eval_insert_convexCombo [Fintype E] (Θ : InfraDist E) (i j : Θ.Idx)
    {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f : E → ℚ) :
    (Θ.insert (AMeasure.convexCombo t ht0 ht1 (Θ.val i) (Θ.val j))).eval f = Θ.eval f := by
  apply le_antisymm
  · rw [le_eval_iff]
    intro k
    exact (Θ.insert _).eval_le f (some k)
  · rw [le_eval_iff]
    rintro (rfl | k)
    · simp only [insert, AMeasure.eval_convexCombo]
      have hi := Θ.eval_le f i
      have hj := Θ.eval_le f j
      have h1 : t * Θ.eval f ≤ t * (Θ.val i).eval f := mul_le_mul_of_nonneg_left hi ht0
      have h2 : (1 - t) * Θ.eval f ≤ (1 - t) * (Θ.val j).eval f :=
        mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr ht1)
      linarith
    · exact Θ.eval_le f k

/-- **Upper-Closure / Domination Invariance**: adjoining any `sa`-measure `ν` that weakly dominates
some existing `Θ.val i` leaves `Θ.eval f` **identically unchanged**! -/
theorem eval_insert_dominated [Fintype E] (Θ : InfraDist E) (ν : AMeasure E) (f : E → ℚ)
    (hdom : ∃ i : Θ.Idx, (Θ.val i).eval f ≤ ν.eval f) :
    (Θ.insert ν).eval f = Θ.eval f := by
  apply le_antisymm
  · rw [le_eval_iff]
    intro k
    exact (Θ.insert ν).eval_le f (some k)
  · rw [le_eval_iff]
    rintro (rfl | k)
    · rcases hdom with ⟨i, hi⟩
      exact le_trans (Θ.eval_le f i) hi
    · exact Θ.eval_le f k

/-- **Credal Refinement Monotonicity**: if every `sa`-measure in `Θ₁` appears in `Θ₂`,
then `Θ₂.eval f ≤ Θ₁.eval f` (less Knightian uncertainty raises guaranteed lower expectation). -/
theorem eval_le_of_map [Fintype E] (Θ₁ Θ₂ : InfraDist E)
    (ι : Θ₁.Idx → Θ₂.Idx) (hι : ∀ i, Θ₂.val (ι i) = Θ₁.val i) (f : E → ℚ) :
    Θ₂.eval f ≤ Θ₁.eval f := by
  rw [le_eval_iff]
  intro i
  rw [← hι i]
  exact Θ₂.eval_le f (ι i)

/-! ## §2 Direct Bridge to `Rati.LogicalInduction.Imprecise` (Walley Bid-Ask Markets) -/

/-- Every `InfraDist E` induces a static Walley **Bid-Ask Market** over arbitrary claims `Φ`
with valuation `val : E → Φ → ℚ`: `bid = Θ.eval`, `ask = Θ.upperEval`. -/
def toBidAskMarket [Fintype E] {Φ : Type*} (Θ : InfraDist E) (claimVal : E → Φ → ℚ) :
    BidAskMarket Φ ℚ where
  bid _ φ := Θ.eval (fun e => claimVal e φ)
  ask _ φ := Θ.upperEval (fun e => claimVal e φ)
  bid_le_ask _ φ := Θ.eval_le_upperEval (fun e => claimVal e φ)

/-- **Walley Coherence / Unexploitability Theorem for `InfraDist`**:
Relative to the credal set of `sa`-measure valuations `evalW i φ := (Θ.val i).eval (claimVal · φ)`,
the Bid-Ask market induced by `Θ` is a **Bid-Ask Logical Inductor against `Set.univ`**
(no trader whatsoever can exploit it!). -/
theorem toBidAskMarket_isBidAskLI [Fintype E] {Φ : Type*} (Θ : InfraDist E)
    (claimVal : E → Φ → ℚ) :
    IsBidAskLogicalInductor
      (WorldStream.const (Set.univ : Set Θ.Idx))
      (fun i φ => (Θ.val i).eval (fun e => claimVal e φ))
      Set.univ
      (Θ.toBidAskMarket claimVal) := by
  refine walley_envelope_isBidAskLI ?_
  intro _ i _ φ
  exact ⟨finMin_le (fun j : Θ.Idx => (Θ.val j).eval (fun e => claimVal e φ)) i,
    le_finMax (fun j : Θ.Idx => (Θ.val j).eval (fun e => claimVal e φ)) i⟩

/-! ## §3 Exact 3-Way Dynamic Consistency Hierarchy (`Credal ⊊ Sub-Prob ⊊ sa-Measures`) -/

/-- **Infra-Bayesian `sa`-Measure Update** on event `S` with off-event payoff `u_off` and global
positive normalizer `Z > 0`:
* Restricts `m` to `S` and divides by `Z`;
* Absorbs the off-event expectation `∑_{e ∉ S} m e * u_off e` into the affine offset `b'`, divided
  by the **same** global normalizer `Z`! -/
def _root_.Rati.Cartesian.InfraBayesian.AMeasure.infraUpdate [Fintype E]
    (μ : AMeasure E) (S : E → Prop) [DecidablePred S]
    (u_off : E → ℚ) (Z : ℚ) (hZ : 0 < Z) : AMeasure E where
  m e := if S e then μ.m e / Z else 0
  b := (μ.b + ∑ e : E, if S e then 0 else μ.m e * u_off e) / Z
  m_nonneg e := by
    split_ifs
    · exact div_nonneg (μ.m_nonneg e) hZ.le
    · exact le_rfl

/-- Exact scaling identity for a single `sa`-measure under `infraUpdate`. -/
theorem _root_.Rati.Cartesian.InfraBayesian.AMeasure.eval_infraUpdate_eq [Fintype E]
    (μ : AMeasure E) (S : E → Prop) [DecidablePred S]
    (u_off f : E → ℚ) (hf : ∀ e, ¬ S e → f e = u_off e)
    (Z : ℚ) (hZ : 0 < Z) :
    μ.eval f = Z * (μ.infraUpdate S u_off Z hZ).eval f := by
  unfold AMeasure.eval AMeasure.infraUpdate
  have hZne : Z ≠ 0 := ne_of_gt hZ
  have hsplit : (∑ e : E, μ.m e * f e) =
      (∑ e : E, if S e then μ.m e * f e else 0) +
      (∑ e : E, if S e then 0 else μ.m e * u_off e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hS : S e
    · simp [hS]
    · simp [hS, hf e hS]
  have hsumZ : Z * (∑ e : E, (if S e then μ.m e / Z else 0) * f e) =
      ∑ e : E, if S e then μ.m e * f e else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hS : S e
    · simp only [hS, ↓reduceIte]
      field_simp [hZne]
    · simp [hS]
  rw [mul_add, hsumZ, mul_div_cancel₀ _ hZne, hsplit]
  ring

/-- **Infra-Bayesian Update of an `InfraDist`** on event `S`, preserving off-event utility `u_off`
with a **single global normalizer `Z > 0`** shared across every `i : Θ.Idx`. -/
def infraUpdate [Fintype E] (Θ : InfraDist E) (S : E → Prop) [DecidablePred S]
    (u_off : E → ℚ) (Z : ℚ) (hZ : 0 < Z) : InfraDist E where
  Idx := Θ.Idx
  idxFintype := Θ.idxFintype
  idxNonempty := Θ.idxNonempty
  val i := (Θ.val i).infraUpdate S u_off Z hZ

/-- **Global-Normalized Sub-Probability Update** (`b = 0`): keeps the global normalizer `Z > 0`
but drops the affine offset `b` and all off-event utility. -/
def subProbUpdate [Fintype E] (Θ : InfraDist E) (S : E → Prop) [DecidablePred S]
    (Z : ℚ) (hZ : 0 < Z) : InfraDist E where
  Idx := Θ.Idx
  idxFintype := Θ.idxFintype
  idxNonempty := Θ.idxNonempty
  val i :=
    { m := fun e => if S e then (Θ.val i).m e / Z else 0
      b := 0
      m_nonneg := fun e => by
        split_ifs
        · exact div_nonneg ((Θ.val i).m_nonneg e) hZ.le
        · exact le_rfl }

/-- **Plain Credal-Set Bayes Update** (per-measure individual renormalization): divides each
measure `Θ.val i` individually by its own event mass `m_i(S)` and sets `b' = 0`. -/
def credalBayesUpdate [Fintype E] (Θ : InfraDist E) (S : E → Prop) [DecidablePred S]
    (hpos : ∀ i, 0 < ∑ e : E, if S e then (Θ.val i).m e else 0) : InfraDist E where
  Idx := Θ.Idx
  idxFintype := Θ.idxFintype
  idxNonempty := Θ.idxNonempty
  val i :=
    let massS := ∑ e : E, if S e then (Θ.val i).m e else 0
    { m := fun e => if S e then (Θ.val i).m e / massS else 0
      b := 0
      m_nonneg := fun e => by
        split_ifs
        · exact div_nonneg ((Θ.val i).m_nonneg e) (hpos i).le
        · exact le_rfl }

/-- **Flagship Scaling Identity (`infraUpdate_exact_scaling`)**:
For *any* `InfraDist Θ`, *any* event `S`, *any* `Z > 0`, and *any* payoff `f` agreeing with
`u_off` outside `S`, ex-ante infra-expectation equals `Z` times the updated infra-expectation! -/
theorem infraUpdate_exact_scaling [Fintype E] (Θ : InfraDist E) (S : E → Prop) [DecidablePred S]
    (u_off f : E → ℚ) (hf : ∀ e, ¬ S e → f e = u_off e) (Z : ℚ) (hZ : 0 < Z) :
    Θ.eval f = Z * (Θ.infraUpdate S u_off Z hZ).eval f := by
  unfold eval infraUpdate
  rw [← finMin_mul_nonneg hZ.le]
  congr 1
  funext i
  exact (Θ.val i).eval_infraUpdate_eq S u_off f hf Z hZ

/-- **Exact Dynamic Consistency of Infra-Bayesian `sa`-Measure Updating**:
For any two payoffs `f, g` agreeing with `u_off` outside `S`, ex-ante preference `≤` (and `<`)
coincides **identically** with ex-post preference after `infraUpdate`! -/
theorem infraUpdate_dynamic_consistency [Fintype E] (Θ : InfraDist E)
    (S : E → Prop) [DecidablePred S]
    (u_off f g : E → ℚ)
    (hf : ∀ e, ¬ S e → f e = u_off e) (hg : ∀ e, ¬ S e → g e = u_off e)
    (Z : ℚ) (hZ : 0 < Z) :
    (Θ.eval f ≤ Θ.eval g ↔
      (Θ.infraUpdate S u_off Z hZ).eval f ≤ (Θ.infraUpdate S u_off Z hZ).eval g) ∧
    (Θ.eval f < Θ.eval g ↔
      (Θ.infraUpdate S u_off Z hZ).eval f < (Θ.infraUpdate S u_off Z hZ).eval g) := by
  rw [Θ.infraUpdate_exact_scaling S u_off f hf Z hZ,
      Θ.infraUpdate_exact_scaling S u_off g hg Z hZ]
  exact ⟨mul_le_mul_iff_right₀ hZ, mul_lt_mul_iff_right₀ hZ⟩

/-- **Iterated / Chain Dynamic Consistency**:
Updating sequentially on `S₁` (normalizer `Z₁`) then `S₂` (normalizer `Z₂`) yields the exact same
evaluation as updating directly on `S₁ ∧ S₂` with normalizer `Z₁ * Z₂`! -/
theorem infraUpdate_inter [Fintype E] (Θ : InfraDist E)
    (S₁ S₂ : E → Prop) [DecidablePred S₁] [DecidablePred S₂]
    (u_off f : E → ℚ) (hf : ∀ e, ¬ (S₁ e ∧ S₂ e) → f e = u_off e)
    (Z₁ Z₂ : ℚ) (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) :
    ((Θ.infraUpdate S₁ u_off Z₁ hZ₁).infraUpdate S₂ u_off Z₂ hZ₂).eval f =
      (Θ.infraUpdate (fun e => S₁ e ∧ S₂ e) u_off (Z₁ * Z₂) (mul_pos hZ₁ hZ₂)).eval f := by
  have h1 : Θ.eval f =
      Z₁ * (Z₂ * ((Θ.infraUpdate S₁ u_off Z₁ hZ₁).infraUpdate S₂ u_off Z₂ hZ₂).eval f) := by
    rw [← (Θ.infraUpdate S₁ u_off Z₁ hZ₁).infraUpdate_exact_scaling S₂ u_off f
          (fun e h2 => hf e (fun h => h2 h.2)) Z₂ hZ₂]
    exact Θ.infraUpdate_exact_scaling S₁ u_off f (fun e h1 => hf e (fun h => h1 h.1)) Z₁ hZ₁
  have h2 : Θ.eval f =
      (Z₁ * Z₂) * (Θ.infraUpdate (fun e => S₁ e ∧ S₂ e) u_off (Z₁ * Z₂) (mul_pos hZ₁ hZ₂)).eval f :=
    Θ.infraUpdate_exact_scaling (fun e => S₁ e ∧ S₂ e) u_off f hf (Z₁ * Z₂) (mul_pos hZ₁ hZ₂)
  have hZne : Z₁ * Z₂ ≠ 0 := ne_of_gt (mul_pos hZ₁ hZ₂)
  apply mul_left_cancel₀ hZne
  linarith [h1, h2]

/-- Note: when `Θ` is crisp (`b = 0`) and off-event utility is identically `0`, `subProbUpdate`
coincides with `infraUpdate` (so sub-probability updating *does* work for `u_off = 0`). -/
theorem subProbUpdate_eq_infraUpdate_of_crisp_zero [Fintype E] (Θ : InfraDist E)
    (hcrisp : ∀ i, (Θ.val i).IsCrisp) (S : E → Prop) [DecidablePred S]
    (Z : ℚ) (hZ : 0 < Z) (f : E → ℚ) :
    (Θ.subProbUpdate S Z hZ).eval f = (Θ.infraUpdate S (fun _ => 0) Z hZ).eval f := by
  unfold eval subProbUpdate infraUpdate AMeasure.infraUpdate AMeasure.eval
  congr 1
  funext i
  have hb : (Θ.val i).b = 0 := hcrisp i
  simp [hb]

end InfraDist

/-! ### Exact 3-Way Counterexample Separation (`Plain Credal ⊊ Sub-Probability ⊊ sa-Measures`) -/

section DynamicConsistencySeparation

/-- 3-world state space `{H₁, H₂, T}`: observing Heads (`S = {H₁, H₂}`) leaves two sub-hypotheses
with *unequal* prior probability of Heads (`1/2` vs `1/4`). -/
inductive CoinWorld
  | H₁
  | H₂
  | T
  deriving DecidableEq, Repr

instance : Fintype CoinWorld where
  elems := {.H₁, .H₂, .T}
  complete x := by cases x <;> simp

private theorem sum_coinWorld (f : CoinWorld → ℚ) :
    (∑ w : CoinWorld, f w) = f .H₁ + f .H₂ + f .T := by
  change Finset.sum {.H₁, .H₂, .T} f = _
  simp [add_assoc]

/-- The Heads event `{H₁, H₂}` (`w ≠ .T`). -/
def isHeads (w : CoinWorld) : Prop := w ≠ .T

instance : DecidablePred isHeads := fun w => inferInstanceAs (Decidable (w ≠ .T))

/-- Two-distribution credal set:
* `μ₁ = (1/2, 0, 1/2)` (Heads has prob `1/2`, always `H₁`),
* `μ₂ = (0, 1/4, 3/4)` (Heads has prob `1/4`, always `H₂`). -/
def coinCredal : InfraDist CoinWorld where
  Idx := Bool
  idxFintype := inferInstance
  idxNonempty := ⟨true⟩
  val
    | true =>
        { m := fun | .H₁ => 1 / 2 | .H₂ => 0 | .T => 1 / 2
          b := 0
          m_nonneg := fun w => by cases w <;> norm_num }
    | false =>
        { m := fun | .H₁ => 0 | .H₂ => 1 / 4 | .T => 3 / 4
          b := 0
          m_nonneg := fun w => by cases w <;> norm_num }

private theorem finMin_bool (f : Bool → ℚ) : finMin f = min (f true) (f false) := by
  apply le_antisymm
  · exact le_min (finMin_le f true) (finMin_le f false)
  · rw [le_finMin_iff]
    intro b
    cases b
    · exact min_le_right _ _
    · exact min_le_left _ _

/-- Both measures in `coinCredal` are genuine probability distributions (`mass = 1, b = 0`). -/
theorem coinCredal_isProb (i : Bool) : (coinCredal.val i).IsProb := by
  cases i <;> constructor <;> simp [AMeasure.mass, coinCredal, sum_coinWorld] <;> norm_num

/-- Both measures in `coinCredal` assign positive probability to Heads (`1/2 > 0` and `1/4 > 0`). -/
theorem coinCredal_heads_pos (i : Bool) :
    0 < ∑ w : CoinWorld, if isHeads w then (coinCredal.val i).m w else 0 := by
  cases i <;> simp [coinCredal, sum_coinWorld, isHeads]

/-- Payoff with off-event utility `uT` on Tails: safe bet `A = (2/3, 2/3, uT)` vs
risky bet `B = (1/2, 1, uT)`. -/
def betA (uT : ℚ) : CoinWorld → ℚ
  | .H₁ => 2 / 3
  | .H₂ => 2 / 3
  | .T => uT

def betB (uT : ℚ) : CoinWorld → ℚ
  | .H₁ => 1 / 2
  | .H₂ => 1
  | .T => uT

/-- **Theorem 3.2 (Plain Credal Bayes Reverses Preferences even at `u(T) = 0`)**:
* Ex-ante: `betB 0` strictly beats `betA 0` (`1/4 > 1/6`).
* Plain credal Bayes update on Heads: `betA 0` strictly beats `betB 0` (`2/3 > 1/2`)!
* Global-normalized `infraUpdate` (and `subProbUpdate`) on Heads: `betB 0` still strictly beats
  `betA 0` (`1/2 > 1/3`). -/
theorem credal_bayes_reverses_preference :
    coinCredal.eval (betA 0) = 1 / 6 ∧
    coinCredal.eval (betB 0) = 1 / 4 ∧
    (coinCredal.credalBayesUpdate isHeads coinCredal_heads_pos).eval (betA 0) = 2 / 3 ∧
    (coinCredal.credalBayesUpdate isHeads coinCredal_heads_pos).eval (betB 0) = 1 / 2 ∧
    (coinCredal.infraUpdate isHeads (fun _ => 0) (1 / 2) (by norm_num)).eval (betA 0) = 1 / 3 ∧
    (coinCredal.infraUpdate isHeads (fun _ => 0) (1 / 2) (by norm_num)).eval (betB 0) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [InfraDist.eval, InfraDist.credalBayesUpdate, InfraDist.infraUpdate,
      AMeasure.infraUpdate, AMeasure.eval, coinCredal, finMin_bool, sum_coinWorld,
      betA, betB, isHeads] <;>
    norm_num

/-- **Theorem 3.3 (Sub-Probability Updating `b = 0` STILL Reverses Preferences at `u(T) = 1`!)**:
When off-event utility on Tails is `1` (rather than `0`):
* Ex-ante: `betA 1` strictly beats `betB 1` (`5/6 > 3/4`)!
* Global-normalized `subProbUpdate` (`b = 0`): **reverses** to `betB 1` strictly beating `betA 1`
  (`1/2 > 1/3`)!
* Affine `sa`-measure `infraUpdate` (tracking `b' = (∑_{e ∉ S} m e * u_off e) / Z`):
  **restores exact dynamic consistency** (`5/3 > 3/2`)!
This proves that **both** non-unit measure mass AND the affine offset `b` are strictly required
for dynamic consistency of imprecise probability! -/
theorem subprob_reverses_preference_nonzero_off :
    coinCredal.eval (betA 1) = 5 / 6 ∧
    coinCredal.eval (betB 1) = 3 / 4 ∧
    (coinCredal.subProbUpdate isHeads (1 / 2) (by norm_num)).eval (betA 1) = 1 / 3 ∧
    (coinCredal.subProbUpdate isHeads (1 / 2) (by norm_num)).eval (betB 1) = 1 / 2 ∧
    (coinCredal.infraUpdate isHeads (fun _ => 1) (1 / 2) (by norm_num)).eval (betA 1) = 5 / 3 ∧
    (coinCredal.infraUpdate isHeads (fun _ => 1) (1 / 2) (by norm_num)).eval (betB 1) = 3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [InfraDist.eval, InfraDist.subProbUpdate, InfraDist.infraUpdate,
      AMeasure.infraUpdate, AMeasure.eval, coinCredal, finMin_bool, sum_coinWorld,
      betA, betB, isHeads] <;>
    norm_num

/-- **Precommitment Tax Corollary**:
Because plain credal Bayes updating reverses `betB 0 ≻ betA 0` after Heads, and sub-probability
updating (`b = 0`) reverses `betA 1 ≻ betB 1` after Heads, the ex-ante `coinCredal` agent is
strictly willing to pay any positive fee `0 < c < 1/12` to precommit against its own future
updated self — whereas `infraUpdate` (affine `sa`-measures) requires zero precommitment fee! -/
theorem credal_and_subprob_precommitment_tax (c : ℚ) (hc : c < 1 / 12) :
    coinCredal.eval (betA 0) < coinCredal.eval (fun w => betB 0 w - c) ∧
    coinCredal.eval (betB 1) < coinCredal.eval (fun w => betA 1 w - c) := by
  have hmass : ∀ i : Bool, (coinCredal.val i).mass = 1 := fun i => (coinCredal_isProb i).1
  have hsubB : coinCredal.eval (fun w => betB 0 w - c) = coinCredal.eval (betB 0) + (-c) := by
    simpa [sub_eq_add_neg] using coinCredal.eval_add_const hmass (betB 0) (-c)
  have hsubA : coinCredal.eval (fun w => betA 1 w - c) = coinCredal.eval (betA 1) + (-c) := by
    simpa [sub_eq_add_neg] using coinCredal.eval_add_const hmass (betA 1) (-c)
  have h0 := credal_bayes_reverses_preference
  have h1 := subprob_reverses_preference_nonzero_off
  constructor <;> linarith [hsubB, hsubA, h0.1, h0.2.1, h1.1, h1.2.1]

end DynamicConsistencySeparation

/-! ## §4 Infra-Bayesian Cartesian Frames (`InfraFrame`), Chu Duality, & Knightian Randomization -/

open scoped Rati.Cartesian
open scoped Rati.Cartesian.CartesianFrame

/-- A Cartesian frame equipped with a finite `ℚ`-valued infra-distribution (`InfraDist`) over
environments and a utility function `util : W → ℚ`. -/
structure InfraFrame (W : Type) where
  frame : CartesianFrame W
  envFintype : Fintype frame.Env
  infra : InfraDist frame.Env
  util : W → ℚ

attribute [instance] InfraFrame.envFintype

namespace InfraFrame

variable {W : Type}

/-- Worst-case (Murphy maximin) infra-expected utility of agent policy `a`. -/
def eu (D : InfraFrame W) (a : D.frame.Agent) : ℚ :=
  D.infra.eval (fun e => D.util (D.frame.eval a e))

/-- Infra-Bayesian optimality: `a*` maximizes `D.eu` across all agent policies. -/
def IsOpt (D : InfraFrame W) (aStar : D.frame.Agent) : Prop :=
  ∀ a : D.frame.Agent, D.eu a ≤ D.eu aStar

/-- Embed any sharp `WeightedFrame W` as a singleton `InfraFrame W` with identical EU. -/
def ofWeighted (D : WeightedFrame W) : InfraFrame W where
  frame := D.frame
  envFintype := D.envFintype
  infra := InfraDist.singleton (AMeasure.ofWeights D.prior D.prior_nonneg)
  util := D.util

@[simp]
theorem ofWeighted_eu (D : WeightedFrame W) (a : D.frame.Agent) :
    (ofWeighted D).eu a = D.eu a := by
  unfold eu ofWeighted WeightedFrame.eu
  simp [AMeasure.eval, AMeasure.ofWeights]

/-- **Morphism Infra-EU Preservation**: pushing an `InfraDist` forward along `φ.h : D.Env → C.Env`
preserves infra-expected utility identically for every agent policy `a : C.Agent`. -/
theorem infraEU_eq_of_hom_pushforward {C D : CartesianFrame W}
    [Fintype C.Env] [Fintype D.Env] [DecidableEq C.Env]
    (φ : ChuHom C D) (Θ : InfraDist D.Env) (U : W → ℚ) (a : C.Agent) :
    (Θ.pushforward φ.h).eval (fun e => U (C.eval a e)) =
      Θ.eval (fun f => U (D.eval (φ.g a) f)) := by
  rw [Θ.eval_pushforward φ.h]
  congr 1
  funext f
  exact congrArg U (φ.comm a f)

/-- Restrict an `InfraFrame` to an additive subagent `S ⊆ D.frame.Agent` (`Commit_S`). -/
def commit (D : InfraFrame W) (S : Set D.frame.Agent) : InfraFrame W where
  frame := D.frame.restrictAgent S
  envFintype := D.envFintype
  infra := D.infra
  util := D.util

/-- **Zero Willingness to Pay for Precommitment**: restricting policies via `Commit_S` never
improves upon an infra-optimal policy `a*`. -/
theorem no_precommit_incentive (D : InfraFrame W) (S : Set D.frame.Agent)
    {aStar : D.frame.Agent} (hopt : D.IsOpt aStar) :
    ∀ a : (D.commit S).frame.Agent, (D.commit S).eu a ≤ D.eu aStar :=
  fun a => hopt a.1

theorem commit_preserves_opt (D : InfraFrame W) (S : Set D.frame.Agent)
    {aStar : D.frame.Agent} (hopt : D.IsOpt aStar) (hmem : aStar ∈ S) :
    (D.commit S).IsOpt ⟨aStar, hmem⟩ :=
  fun a => hopt a.1

/-- **Dynamic Consistency under Multiplicative Time (`External^P`)**:
If `a*` is infra-optimal in `D`, then in the externalized frame `External^P(D.frame)` under the
pushed-forward infra-distribution concentrated on realized past `⟦a*⟧`, any continuation section
`q*` with `q*.1 ⟦a*⟧ = a*` remains infra-optimal! -/
theorem dynamic_consistency_externalPart (D : InfraFrame W)
    (P : Setoid D.frame.Agent) [Fintype (Quotient P)]
    [DecidableEq (Quotient P)] [DecidableEq D.frame.Env]
    {aStar : D.frame.Agent} (hopt : D.IsOpt aStar)
    (qStar : CartesianFrame.AgentSection D.frame P)
    (hq : qStar.1 (Quotient.mk P aStar) = aStar) :
    let bStar : Quotient P := Quotient.mk P aStar
    let extΘ : InfraDist (Quotient P × D.frame.Env) :=
      D.infra.pushforward (fun e => (bStar, e))
    ∀ q : CartesianFrame.AgentSection D.frame P,
      extΘ.eval (fun be => D.util ((D.frame.externalPart P).eval q be)) ≤
      extΘ.eval (fun be => D.util ((D.frame.externalPart P).eval qStar be)) := by
  intro bStar extΘ q
  have h1 : extΘ.eval (fun be => D.util ((D.frame.externalPart P).eval q be)) =
      D.eu (q.1 bStar) := by
    exact D.infra.eval_pushforward (fun e => (bStar, e)) _
  have h2 : extΘ.eval (fun be => D.util ((D.frame.externalPart P).eval qStar be)) =
      D.eu (qStar.1 bStar) := by
    exact D.infra.eval_pushforward (fun e => (bStar, e)) _
  rw [h1, h2, hq]
  exact hopt (q.1 bStar)

/-- Independent product of two `InfraDist`s over a disjoint sum `E₀ ⊕ E₁`:
Murphy independently chooses `(i, j) : Θ₀.Idx × Θ₁.Idx`. -/
def _root_.Rati.Cartesian.InfraBayesian.InfraDist.sumProd {E₀ E₁ : Type}
    (Θ₀ : InfraDist E₀) (Θ₁ : InfraDist E₁) : InfraDist (E₀ ⊕ E₁) where
  Idx := Θ₀.Idx × Θ₁.Idx
  idxFintype := inferInstance
  idxNonempty := inferInstance
  val ij :=
    { m := Sum.elim (Θ₀.val ij.1).m (Θ₁.val ij.2).m
      b := (Θ₀.val ij.1).b + (Θ₁.val ij.2).b
      m_nonneg := fun e => by
        cases e with
        | inl e₀ => exact (Θ₀.val ij.1).m_nonneg e₀
        | inr e₁ => exact (Θ₁.val ij.2).m_nonneg e₁ }

/-- Exact additive decomposition of `sumProd` on `E₀ ⊕ E₁`. -/
theorem _root_.Rati.Cartesian.InfraBayesian.InfraDist.eval_sumProd {E₀ E₁ : Type}
    [Fintype E₀] [Fintype E₁]
    (Θ₀ : InfraDist E₀) (Θ₁ : InfraDist E₁) (f₀ : E₀ → ℚ) (f₁ : E₁ → ℚ) :
    (Θ₀.sumProd Θ₁).eval (Sum.elim f₀ f₁) = Θ₀.eval f₀ + Θ₁.eval f₁ := by
  have h : ∀ ij : Θ₀.Idx × Θ₁.Idx,
      ((Θ₀.sumProd Θ₁).val ij).eval (Sum.elim f₀ f₁) =
        (Θ₀.val ij.1).eval f₀ + (Θ₁.val ij.2).eval f₁ := by
    rintro ⟨i, j⟩
    unfold InfraDist.sumProd AMeasure.eval
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring
  change finMin (fun ij : Θ₀.Idx × Θ₁.Idx =>
      ((Θ₀.sumProd Θ₁).val ij).eval (Sum.elim f₀ f₁)) =
    finMin (fun i => (Θ₀.val i).eval f₀) + finMin (fun j => (Θ₁.val j).eval f₁)
  simp_rw [h]
  exact finMin_prod_add (fun i => (Θ₀.val i).eval f₀) (fun j => (Θ₁.val j).eval f₁)

/-- **Observable Split Factorization (`C₀ &ᶜ C₁`) for `InfraFrame`**:
On an additive product frame `C₀ &ᶜ C₁` with product infra-distribution `Θ₀.sumProd Θ₁`,
if `a₀` is optimal in `C₀` and `a₁` is optimal in `C₁`, then `(a₀, a₁)` is globally optimal! -/
theorem prod_infraOpt_of_components {C₀ C₁ : CartesianFrame W}
    [Fintype C₀.Env] [Fintype C₁.Env]
    (Θ₀ : InfraDist C₀.Env) (Θ₁ : InfraDist C₁.Env) (U : W → ℚ)
    {a₀ : C₀.Agent} {a₁ : C₁.Agent}
    (h₀ : ∀ b₀, Θ₀.eval (fun e₀ => U (C₀.eval b₀ e₀)) ≤ Θ₀.eval (fun e₀ => U (C₀.eval a₀ e₀)))
    (h₁ : ∀ b₁, Θ₁.eval (fun e₁ => U (C₁.eval b₁ e₁)) ≤ Θ₁.eval (fun e₁ => U (C₁.eval a₁ e₁))) :
    ∀ ab : (C₀ &ᶜ C₁).Agent,
      (Θ₀.sumProd Θ₁).eval (fun e => U ((C₀ &ᶜ C₁).eval ab e)) ≤
      (Θ₀.sumProd Θ₁).eval (fun e => U ((C₀ &ᶜ C₁).eval (a₀, a₁) e)) := by
  rintro ⟨b₀, b₁⟩
  have hL : (fun e : C₀.Env ⊕ C₁.Env => U ((C₀ &ᶜ C₁).eval (b₀, b₁) e)) =
      Sum.elim (fun e₀ => U (C₀.eval b₀ e₀)) (fun e₁ => U (C₁.eval b₁ e₁)) := by
    funext e; cases e <;> rfl
  have hR : (fun e : C₀.Env ⊕ C₁.Env => U ((C₀ &ᶜ C₁).eval (a₀, a₁) e)) =
      Sum.elim (fun e₀ => U (C₀.eval a₀ e₀)) (fun e₁ => U (C₁.eval a₁ e₁)) := by
    funext e; cases e <;> rfl
  rw [hL, hR, InfraDist.eval_sumProd, InfraDist.eval_sumProd]
  exact add_le_add (h₀ b₀) (h₁ b₁)

/-- **Chu Duality & Minimax Saddle-Point Bound**:
Under full Knightian ignorance on `C`, the agent's maximin value `max_a min_e U(a·e)` is always
bounded above by the Chu-dual `C*` minimax value `min_e max_a U(e ·* a)`. -/
theorem infra_le_dual_minimax (C : CartesianFrame W)
    [Fintype C.Agent] [Nonempty C.Agent] [Fintype C.Env] [Nonempty C.Env] [DecidableEq C.Env]
    (U : W → ℚ) :
    finMax (fun a : C.Agent => (InfraDist.fullIgnorance (E := C.Env)).eval
        (fun e => U (C.eval a e))) ≤
      finMin (fun e : C.Env => finMax (fun a : C.Agent => U (C.dual.eval e a))) := by
  simp only [InfraDist.eval_fullIgnorance]
  rw [le_finMin_iff]
  intro e
  rw [finMax_le_iff]
  intro a
  exact le_trans (finMin_le (fun e' => U (C.eval a e')) e)
    (le_finMax (fun a' : C.Agent => U (C.dual.eval e a')) a)

end InfraFrame

/-! ### Knightian Value of Randomization (Breaks Extreme-Point Theorem on Purely Causal Frames!) -/

section KnightianRandomization

/-- Mixed infra-expected utility on a causal `PolicyProblem` under an `InfraDist Θ` on `E`:
for each `sa`-measure `i`, the agent's mixed policy `σ` earns the linear expected utility
`∑ a, σ.prob (obs e) a * U(causalWorld a e)` inside environment `e`. -/
def causalMixedInfraEU {O Act E W : Type} [Fintype Act] [Fintype E]
    (P : PolicyProblem O Act E W) (Θ : InfraDist E) (πRef : O → Act)
    (σ : MixedPolicy O Act) : ℚ :=
  Θ.eval (fun e => ∑ a : Act, σ.prob (P.obs πRef e) a * P.util (P.causalWorld πRef a e))

/-- **Matching Pennies against Murphy** (100% causal, zero predictor!):
agent picks `a : Bool`, Murphy chooses hidden `e : Bool`, agent wins `1` iff `a = e`. -/
def murphyPenniesSCM : StructuralModel Unit Bool Bool Bool ℚ where
  pred _ e := e
  obsOf _ _ := ()
  outcome _ e a := if a = e then 1 else 0
  prior _ := 1 / 2
  prior_nonneg _ := by norm_num
  prior_sum := by rw [Fintype.sum_bool]; norm_num
  util w := w

def murphyPenniesProblem : PolicyProblem Unit Bool Bool ℚ := murphyPenniesSCM.toPolicyProblem

/-- `murphyPenniesProblem` is 100% causal (`IsCausalProblem`). -/
theorem murphyPennies_isCausal : murphyPenniesProblem.IsCausalProblem :=
  murphyPenniesSCM.isCausalProblem_of_pred_indep (fun _ _ _ => rfl)

/-- The `50/50` hedging mixed policy for Matching Pennies. -/
def halfMixPolicy : MixedPolicy Unit Bool where
  prob _ _ := 1 / 2
  nonneg _ _ := by norm_num
  sum_one _ := by rw [Fintype.sum_bool]; norm_num

/-- **Knightian Value of Randomization (`knightian_mixed_strictly_beats_pure`)**:
Even on the 100% causal `murphyPenniesProblem` (where `pure_achieves_mixed_opt_of_causal`
guarantees that a sharp Bayesian agent NEVER strictly benefits from randomization!):
* Every pure policy `π : Unit → Bool` earns **0** under full Knightian ignorance;
* The `50/50` mixed policy `halfMixPolicy` earns **`1/2 > 0`**! -/
theorem knightian_mixed_strictly_beats_pure :
    (∀ π : Unit → Bool,
      causalMixedInfraEU murphyPenniesProblem InfraDist.fullIgnorance π (MixedPolicy.pure π) = 0) ∧
    causalMixedInfraEU murphyPenniesProblem InfraDist.fullIgnorance (fun _ => true)
      halfMixPolicy = 1 / 2 := by
  constructor
  · intro π
    unfold causalMixedInfraEU
    rw [InfraDist.eval_fullIgnorance, finMin_bool]
    cases h : π () <;>
      simp [MixedPolicy.pure, murphyPenniesProblem, StructuralModel.toPolicyProblem,
        murphyPenniesSCM, h]
  · unfold causalMixedInfraEU
    rw [InfraDist.eval_fullIgnorance, finMin_bool]
    simp [halfMixPolicy, murphyPenniesProblem, StructuralModel.toPolicyProblem,
      murphyPenniesSCM]

end KnightianRandomization

/-! ## §5 The Nirvana Trick Theorem (Policy-Dependent UDT 1.1 → Causal Infra-Bayesianism) -/

section NirvanaTrick

variable {O Act E W : Type} [Fintype O] [Fintype Act] [DecidableEq O] [DecidableEq Act] [Fintype E]

/-- **Causal Nirvana Structural Model**:
Given *any* policy-dependent `PolicyProblem P` (with arbitrary Omega predictors inspecting `π`),
build a **100% policy-independent (causal)** `StructuralModel` over exogenous states
`(O → Act) × E` and outcome space `Option W` (`none` = **Nirvana**, `some w` = real world):
* `pred _ env := env` (completely ignores the agent's policy `π`!),
* `obsOf env _ := P.obs env.1 env.2` (observation depends only on the exogenous state `env`!),
* `outcome _ env a := if a = env.1 (P.obs env.1 env.2) then some (P.world env.1 env.2) else none`
  (returns the actual world if the agent's *causal* action matches `env.1`, else sends the agent
  to **Nirvana** `none`!). -/
def nirvanaSCM (P : PolicyProblem O Act E W) (M : ℚ)
    (q : (O → Act) × E → ℚ) (hq : ∀ env, 0 ≤ q env) (hqsum : ∑ env, q env = 1) :
    StructuralModel O Act ((O → Act) × E) ((O → Act) × E) (Option W) where
  pred _ env := env
  obsOf env _ := P.obs env.1 env.2
  outcome _ env a :=
    if a = env.1 (P.obs env.1 env.2) then some (P.world env.1 env.2) else none
  prior := q
  prior_nonneg := hq
  prior_sum := hqsum
  util
    | some w => P.util w
    | none => M

/-- **Mechanical Causality Certificate**: for *every* prior `q`, `nirvanaSCM` is a genuinely
**causal (policy-independent)** `PolicyProblem` (`IsCausalProblem`)! -/
theorem nirvanaSCM_isCausal (P : PolicyProblem O Act E W) (M : ℚ)
    (q : (O → Act) × E → ℚ) (hq : ∀ env, 0 ≤ q env) (hqsum : ∑ env, q env = 1) :
    (nirvanaSCM P M q hq hqsum).toPolicyProblem.IsCausalProblem :=
  (nirvanaSCM P M q hq hqsum).isCausalProblem_of_pred_indep (fun _ _ _ => rfl)

/-- Utility function on `Option W` assigning Nirvana (`none`) the finite payoff `M : ℚ`. -/
def nirvanaUtil (P : PolicyProblem O Act E W) (M : ℚ) : Option W → ℚ
  | some w => P.util w
  | none => M

/-- The causal Cartesian frame underlying the Nirvana Trick:
policy `π` interacts causally with exogenous state `(π₀, e)` via its action at `P.obs π₀ e`. -/
@[reducible]
def nirvanaCartesianFrame (P : PolicyProblem O Act E W) : CartesianFrame (Option W) where
  Agent := O → Act
  Env := (O → Act) × E
  eval π env :=
    if π (P.obs env.1 env.2) = env.1 (P.obs env.1 env.2) then
      some (P.world env.1 env.2)
    else none

/-- The **Nirvana `InfraDist`** on `(O → Act) × E`:
Murphy chooses a candidate policy hypothesis `π₀ : O → Act`, inducing the probability distribution
putting weight `P.prior e` on `(π₀, e)` and `0` elsewhere. -/
def nirvanaInfra (P : PolicyProblem O Act E W) [Nonempty Act] : InfraDist ((O → Act) × E) where
  Idx := O → Act
  idxFintype := inferInstance
  idxNonempty := ⟨fun _ => Classical.arbitrary Act⟩
  val π₀ :=
    { m := fun env => if env.1 = π₀ then P.prior env.2 else 0
      b := 0
      m_nonneg := fun env => by
        split_ifs
        · exact P.prior_nonneg env.2
        · exact le_rfl }

/-- Complete **Causal Nirvana `InfraFrame`** embedding `P` with finite Nirvana payoff `M`. -/
def nirvanaFrame (P : PolicyProblem O Act E W) [Nonempty Act] (M : ℚ) : InfraFrame (Option W) where
  frame := nirvanaCartesianFrame P
  envFintype := inferInstance
  infra := nirvanaInfra P
  util := nirvanaUtil P M

/-- Closed-form evaluation of a single Nirvana branch `π₀` against policy `π`. -/
theorem nirvanaBranch_eval (P : PolicyProblem O Act E W) [Nonempty Act] (M : ℚ)
    (π₀ π : O → Act) :
    ((nirvanaInfra P).val π₀).eval
        (fun env => nirvanaUtil P M ((nirvanaCartesianFrame P).eval π env)) =
      ∑ e : E, P.prior e *
        (if π (P.obs π₀ e) = π₀ (P.obs π₀ e) then P.util (P.world π₀ e) else M) := by
  unfold AMeasure.eval nirvanaInfra nirvanaCartesianFrame nirvanaUtil
  simp only [add_zero]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ π₁ : O → Act,
      (∑ e : E, (if π₁ = π₀ then P.prior e else 0) *
        (match (if π (P.obs π₁ e) = π₁ (P.obs π₁ e) then some (P.world π₁ e) else none) with
         | some w => P.util w | none => M)) =
      if π₁ = π₀ then
        ∑ e : E, P.prior e *
          (if π (P.obs π₀ e) = π₀ (P.obs π₀ e) then P.util (P.world π₀ e) else M)
      else 0 := by
    intro π₁
    by_cases hπ : π₁ = π₀
    · subst hπ
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> rfl
    · simp [hπ]
  simp_rw [h1]
  rw [Finset.sum_ite_eq' Finset.univ π₀]
  simp

/-- When `π` matches `π₀` on every positive-probability state `e`, branch `π₀` evaluates to
`P.policyEU π₀` (in particular, `π₀ = π` always evaluates to `P.policyEU π`). -/
theorem nirvanaBranch_eq_of_agree (P : PolicyProblem O Act E W) [Nonempty Act] (M : ℚ)
    (π₀ π : O → Act)
    (hagree : ∀ e : E, 0 < P.prior e → π (P.obs π₀ e) = π₀ (P.obs π₀ e)) :
    ((nirvanaInfra P).val π₀).eval
        (fun env => nirvanaUtil P M ((nirvanaCartesianFrame P).eval π env)) =
      P.policyEU π₀ := by
  rw [nirvanaBranch_eval]
  unfold PolicyProblem.policyEU
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hpos : 0 < P.prior e
  · simp [hagree e hpos]
  · have hz : P.prior e = 0 := le_antisymm (not_lt.mp hpos) (P.prior_nonneg e)
    simp [hz]

/-- Upper bound: `(nirvanaFrame P M).eu π ≤ P.policyEU π` ALWAYS holds (witnessed by `π₀ = π`). -/
theorem nirvanaFrame_eu_le_policyEU (P : PolicyProblem O Act E W) [Nonempty Act] (M : ℚ)
    (π : O → Act) :
    (nirvanaFrame P M).eu π ≤ P.policyEU π := by
  have hself : ((nirvanaInfra P).val π).eval
      (fun env => nirvanaUtil P M ((nirvanaCartesianFrame P).eval π env)) = P.policyEU π :=
    nirvanaBranch_eq_of_agree P M π π (fun _ _ => rfl)
  rw [← hself]
  exact (nirvanaInfra P).eval_le _ π

/-- Key Nirvana Lower Bound: if `π` disagrees with `π₀` on some state `e*` with
`P.prior e* ≥ p_min`, and the finite Nirvana payoff `M` satisfies
`U_max - U_min ≤ p_min * (M - U_min)`, then branch `π₀` pays at least `U_max` (hence
`≥ P.policyEU π`) — so Murphy NEVER picks a deviating `π₀`! -/
theorem nirvanaBranch_ge_of_disagree (P : PolicyProblem O Act E W) [Nonempty Act]
    {U_min U_max p_min M : ℚ}
    (hU : ∀ π' e, U_min ≤ P.util (P.world π' e) ∧ P.util (P.world π' e) ≤ U_max)
    (hp_pos : 0 < p_min)
    (hp_min : ∀ e, P.prior e = 0 ∨ p_min ≤ P.prior e)
    (hM : U_max - U_min ≤ p_min * (M - U_min))
    (π₀ π : O → Act)
    (hdis : ∃ e : E, 0 < P.prior e ∧ π (P.obs π₀ e) ≠ π₀ (P.obs π₀ e)) :
    P.policyEU π ≤
      ((nirvanaInfra P).val π₀).eval
        (fun env => nirvanaUtil P M ((nirvanaCartesianFrame P).eval π env)) := by
  rcases hdis with ⟨eStar, hposStar, hneStar⟩
  classical
  have hU_le : U_min ≤ U_max := le_trans (hU π₀ eStar).1 (hU π₀ eStar).2
  have hM_ge : U_min ≤ M := by
    have h1 : 0 ≤ p_min * (M - U_min) := by linarith
    have h2 : 0 ≤ M - U_min := nonneg_of_mul_nonneg_right h1 hp_pos
    linarith
  have hpStar : p_min ≤ P.prior eStar := by
    rcases hp_min eStar with hz | hge
    · linarith
    · exact hge
  -- First bound `P.policyEU π ≤ U_max`.
  have hEU_le : P.policyEU π ≤ U_max := by
    unfold PolicyProblem.policyEU
    calc ∑ e : E, P.prior e * P.util (P.world π e)
        ≤ ∑ e : E, P.prior e * U_max := by
          refine Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (hU π e).2 (P.prior_nonneg e)
      _ = (∑ e : E, P.prior e) * U_max := by rw [← Finset.sum_mul]
      _ = U_max := by rw [P.prior_sum, one_mul]
  -- Next bound the Nirvana branch from below by `U_min + P.prior eStar * (M - U_min) ≥ U_max`.
  rw [nirvanaBranch_eval]
  have hterm : ∀ e : E,
      P.prior e * U_min + (if e = eStar then P.prior eStar * (M - U_min) else 0) ≤
        P.prior e *
          (if π (P.obs π₀ e) = π₀ (P.obs π₀ e) then P.util (P.world π₀ e) else M) := by
    intro e
    by_cases he : e = eStar
    · subst he
      simp only [↓reduceIte, hneStar]
      ring_nf
      exact le_rfl
    · simp only [he, ↓reduceIte, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (P.prior_nonneg e)
      split_ifs
      · exact (hU π₀ e).1
      · exact hM_ge
  have hsum_ge :
      U_min + P.prior eStar * (M - U_min) ≤
        ∑ e : E, P.prior e *
          (if π (P.obs π₀ e) = π₀ (P.obs π₀ e) then P.util (P.world π₀ e) else M) := by
    calc U_min + P.prior eStar * (M - U_min)
        = (∑ e : E, P.prior e) * U_min +
            ∑ e : E, (if e = eStar then P.prior eStar * (M - U_min) else 0) := by
          rw [P.prior_sum, one_mul, Finset.sum_ite_eq' Finset.univ eStar]
          simp
      _ = ∑ e : E, (P.prior e * U_min +
            (if e = eStar then P.prior eStar * (M - U_min) else 0)) := by
          rw [Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ ∑ e : E, P.prior e *
            (if π (P.obs π₀ e) = π₀ (P.obs π₀ e) then P.util (P.world π₀ e) else M) :=
          Finset.sum_le_sum fun e _ => hterm e
  have hgap : p_min * (M - U_min) ≤ P.prior eStar * (M - U_min) :=
    mul_le_mul_of_nonneg_right hpStar (sub_nonneg.mpr hM_ge)
  linarith

/-- **Faithful Support Condition**: any two distinct policies `π ≠ π₀` disagree on the observation
reached in at least one positive-probability state `e` under `π₀`. -/
def HasFaithfulSupport (P : PolicyProblem O Act E W) : Prop :=
  ∀ π π₀ : O → Act, π ≠ π₀ → ∃ e : E, 0 < P.prior e ∧ π (P.obs π₀ e) ≠ π₀ (P.obs π₀ e)

/-- **Flagship Nirvana Trick Theorem (`nirvana_trick_exact_of_faithful`)**:
For *any* finite policy-dependent `PolicyProblem P` with faithful support and finite Nirvana payoff
`M` satisfying `U_max - U_min ≤ p_min * (M - U_min)`:
1. For **every** policy `π : O → Act`, the purely causal Infra-Bayesian evaluation
   `(nirvanaFrame P M).eu π` equals `P.policyEU π` **identically**!
2. Causal Infra-Bayesian optimality is **equivalent** to acausal UDT 1.1 optimality:
   `(nirvanaFrame P M).IsOpt π* ↔ P.IsUDT11 π*`! -/
theorem nirvana_trick_exact_of_faithful (P : PolicyProblem O Act E W) [Nonempty Act]
    (hfaith : HasFaithfulSupport P)
    {U_min U_max p_min M : ℚ}
    (hU : ∀ π' e, U_min ≤ P.util (P.world π' e) ∧ P.util (P.world π' e) ≤ U_max)
    (hp_pos : 0 < p_min)
    (hp_min : ∀ e, P.prior e = 0 ∨ p_min ≤ P.prior e)
    (hM : U_max - U_min ≤ p_min * (M - U_min)) :
    (∀ π : O → Act, (nirvanaFrame P M).eu π = P.policyEU π) ∧
    (∀ πStar : O → Act, (nirvanaFrame P M).IsOpt πStar ↔ P.IsUDT11 πStar) := by
  have heq : ∀ π : O → Act, (nirvanaFrame P M).eu π = P.policyEU π := by
    intro π
    apply le_antisymm (nirvanaFrame_eu_le_policyEU P M π)
    unfold InfraFrame.eu nirvanaFrame
    rw [InfraDist.le_eval_iff]
    intro π₀
    by_cases hπ : π = π₀
    · subst hπ
      rw [nirvanaBranch_eq_of_agree P M π π (fun _ _ => rfl)]
    · exact nirvanaBranch_ge_of_disagree P hU hp_pos hp_min hM π₀ π (hfaith π π₀ hπ)
  refine ⟨heq, fun πStar => ?_⟩
  unfold InfraFrame.IsOpt PolicyProblem.IsUDT11
  change (∀ a : O → Act, (nirvanaFrame P M).eu a ≤ (nirvanaFrame P M).eu πStar) ↔
    ∀ π : O → Act, P.policyEU π ≤ P.policyEU πStar
  simp_rw [heq]

/-- **General Nirvana Formula (Even Without Faithful Support!)**:
When some observations have zero probability under `π₀`, `(nirvanaFrame P M).eu π` equals the
minimum of `P.policyEU π₀` over all policies `π₀` that `π` mimics on `π₀`'s positive-probability
observations! In particular, `eu π = P.policyEU π` iff `π` is no better than every `π₀` it mimics
on `supp(π₀)`. -/
theorem nirvana_trick_eq_of_no_worse_mimic (P : PolicyProblem O Act E W) [Nonempty Act]
    {U_min U_max p_min M : ℚ}
    (hU : ∀ π' e, U_min ≤ P.util (P.world π' e) ∧ P.util (P.world π' e) ≤ U_max)
    (hp_pos : 0 < p_min)
    (hp_min : ∀ e, P.prior e = 0 ∨ p_min ≤ P.prior e)
    (hM : U_max - U_min ≤ p_min * (M - U_min))
    (π : O → Act)
    (hrobust : ∀ π₀ : O → Act,
      (∀ e : E, 0 < P.prior e → π (P.obs π₀ e) = π₀ (P.obs π₀ e)) →
      P.policyEU π ≤ P.policyEU π₀) :
    (nirvanaFrame P M).eu π = P.policyEU π := by
  apply le_antisymm (nirvanaFrame_eu_le_policyEU P M π)
  unfold InfraFrame.eu nirvanaFrame
  rw [InfraDist.le_eval_iff]
  intro π₀
  by_cases hagree : ∀ e : E, 0 < P.prior e → π (P.obs π₀ e) = π₀ (P.obs π₀ e)
  · rw [nirvanaBranch_eq_of_agree P M π₀ π hagree]
    exact hrobust π₀ hagree
  · push Not at hagree
    exact nirvanaBranch_ge_of_disagree P hU hp_pos hp_min hM π₀ π hagree

end NirvanaTrick

/-! ### Concrete Nirvana Trick Instantiations on `Rati.Cartesian.Dilemmas` -/

section NirvanaDilemmas

open Rati.Cartesian.Dilemmas

/-- **1. Opaque Newcomb via Causal Nirvana Trick** (`M = 101000000` suffices since `p_min = 1/100`):
causal Infra-Bayesian maximin reproduces `newcombProblem.policyEU` identically and uniquely
one-boxes (`990000 > 11000`)! -/
theorem newcomb_nirvana_exact :
    (∀ π : Unit → Bool, (nirvanaFrame newcombProblem 101000000).eu π = newcombProblem.policyEU π) ∧
    (nirvanaFrame newcombProblem 101000000).IsOpt (fun _ => true) ∧
    ¬(nirvanaFrame newcombProblem 101000000).IsOpt (fun _ => false) := by
  have hfaith : HasFaithfulSupport newcombProblem := by
    intro π π₀ hne
    refine ⟨true, ?_, ?_⟩
    · simp [newcombProblem, StructuralModel.toPolicyProblem, newcombSCM]
    · intro heq
      apply hne
      funext u
      cases u
      exact heq
  have hmain := nirvana_trick_exact_of_faithful newcombProblem hfaith
    (U_min := 0) (U_max := 1001000) (p_min := 1 / 100) (M := 101000000)
    (fun π' acc => by
      simp only [newcombProblem, StructuralModel.toPolicyProblem, newcombSCM]
      cases acc <;> cases π' () <;> norm_num)
    (by norm_num)
    (fun acc => by
      simp only [newcombProblem, StructuralModel.toPolicyProblem, newcombSCM]
      cases acc <;> norm_num)
    (by norm_num)
  exact ⟨hmain.1, (hmain.2 _).mpr newcomb_udt11_onebox.1,
    fun h => newcomb_udt11_onebox.2 ((hmain.2 _).mp h)⟩

/-- **2. Transparent Newcomb via Causal Nirvana Trick**:
causal Infra-Bayesian maximin reproduces `transparentNewcombProblem.policyEU` identically and
uniquely selects `id` (`990010 > 11000`)! -/
theorem transparentNewcomb_nirvana_exact :
    (∀ π : Bool → Bool,
      (nirvanaFrame transparentNewcombProblem 101000000).eu π =
        transparentNewcombProblem.policyEU π) ∧
    (nirvanaFrame transparentNewcombProblem 101000000).IsOpt id := by
  have hfaith : HasFaithfulSupport transparentNewcombProblem := by
    intro π π₀ hne
    have hex : ∃ o : Bool, π o ≠ π₀ o := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨o, ho⟩
    by_cases hmatch : o = π₀ true
    · refine ⟨true, ?_, ?_⟩
      · simp [transparentNewcombProblem, StructuralModel.toPolicyProblem, transparentNewcombSCM]
      · simpa [transparentNewcombProblem, StructuralModel.toPolicyProblem,
          transparentNewcombSCM, ← hmatch] using ho
    · refine ⟨false, ?_, ?_⟩
      · simp [transparentNewcombProblem, StructuralModel.toPolicyProblem, transparentNewcombSCM]
      · have hobs : transparentNewcombProblem.obs π₀ false = o := by
          simp only [transparentNewcombProblem, StructuralModel.toPolicyProblem,
            transparentNewcombSCM, Bool.false_eq_true, ↓reduceIte]
          cases o <;> cases h : π₀ true <;> simp_all
        rw [hobs]
        exact ho
  have hmain := nirvana_trick_exact_of_faithful transparentNewcombProblem hfaith
    (U_min := 0) (U_max := 1001000) (p_min := 1 / 100) (M := 101000000)
    (fun π' acc => by
      simp only [transparentNewcombProblem, StructuralModel.toPolicyProblem, transparentNewcombSCM]
      cases acc <;> cases h1 : π' true <;> cases h2 : π' false <;> norm_num [h1, h2])
    (by norm_num)
    (fun acc => by
      simp only [transparentNewcombProblem, StructuralModel.toPolicyProblem, transparentNewcombSCM]
      cases acc <;> norm_num)
    (by norm_num)
  exact ⟨hmain.1, (hmain.2 _).mpr transparentNewcomb_udt11.1⟩

/-- **3. Parfit's Hitchhiker via Causal Nirvana Trick**:
causal Infra-Bayesian maximin reproduces `parfitHitchhikerProblem.policyEU` identically and
pays the driver (`891 > 10`)! -/
theorem parfitHitchhiker_nirvana_exact :
    (∀ π : Bool → Bool,
      (nirvanaFrame parfitHitchhikerProblem 100000).eu π = parfitHitchhikerProblem.policyEU π) ∧
    (nirvanaFrame parfitHitchhikerProblem 100000).IsOpt (fun _ => true) := by
  have hfaith : HasFaithfulSupport parfitHitchhikerProblem := by
    intro π π₀ hne
    have hex : ∃ o : Bool, π o ≠ π₀ o := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨o, ho⟩
    by_cases hmatch : o = π₀ true
    · refine ⟨true, ?_, ?_⟩
      · simp [parfitHitchhikerProblem, StructuralModel.toPolicyProblem, parfitHitchhikerSCM]
      · simpa [parfitHitchhikerProblem, StructuralModel.toPolicyProblem,
          parfitHitchhikerSCM, ← hmatch] using ho
    · refine ⟨false, ?_, ?_⟩
      · simp [parfitHitchhikerProblem, StructuralModel.toPolicyProblem, parfitHitchhikerSCM]
      · have hobs : parfitHitchhikerProblem.obs π₀ false = o := by
          simp only [parfitHitchhikerProblem, StructuralModel.toPolicyProblem,
            parfitHitchhikerSCM, Bool.false_eq_true, ↓reduceIte]
          cases o <;> cases h : π₀ true <;> simp_all
        rw [hobs]
        exact ho
  have hmain := nirvana_trick_exact_of_faithful parfitHitchhikerProblem hfaith
    (U_min := 0) (U_max := 1000) (p_min := 1 / 100) (M := 100000)
    (fun π' acc => by
      simp only [parfitHitchhikerProblem, StructuralModel.toPolicyProblem, parfitHitchhikerSCM]
      cases acc <;> cases h1 : π' true <;> cases h2 : π' false <;> norm_num [h1, h2])
    (by norm_num)
    (fun acc => by
      simp only [parfitHitchhikerProblem, StructuralModel.toPolicyProblem, parfitHitchhikerSCM]
      cases acc <;> norm_num)
    (by norm_num)
  exact ⟨hmain.1, (hmain.2 _).mpr parfitHitchhiker_udt11_pays_cdt_tdt_defect.1⟩

/-- **4. Counterfactual Mugging via Causal Nirvana Trick**:
causal Infra-Bayesian maximin reproduces `counterfactualMuggingProblem.policyEU` identically and
pays `$100` on Tails (`4950 > 0`)! -/
theorem counterfactualMugging_nirvana_exact :
    (∀ π : Bool → Bool,
      (nirvanaFrame counterfactualMuggingProblem 25000).eu π =
        counterfactualMuggingProblem.policyEU π) ∧
    (nirvanaFrame counterfactualMuggingProblem 25000).IsOpt (fun _ => true) := by
  have hfaith : HasFaithfulSupport counterfactualMuggingProblem := by
    intro π π₀ hne
    have hex : ∃ o : Bool, π o ≠ π₀ o := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨o, ho⟩
    refine ⟨o, ?_, ?_⟩
    · simp [counterfactualMuggingProblem, StructuralModel.toPolicyProblem,
        counterfactualMuggingSCM]
    · simpa [counterfactualMuggingProblem, StructuralModel.toPolicyProblem,
        counterfactualMuggingSCM] using ho
  have hmain := nirvana_trick_exact_of_faithful counterfactualMuggingProblem hfaith
    (U_min := -100) (U_max := 10000) (p_min := 1 / 2) (M := 25000)
    (fun π' coin => by
      simp only [counterfactualMuggingProblem, StructuralModel.toPolicyProblem,
        counterfactualMuggingSCM]
      cases coin <;> cases h1 : π' true <;> norm_num [h1])
    (by norm_num)
    (fun coin => by
      simp only [counterfactualMuggingProblem, StructuralModel.toPolicyProblem,
        counterfactualMuggingSCM]
      norm_num)
    (by norm_num)
  exact ⟨hmain.1, (hmain.2 _).mpr counterfactualMugging_udt11_pays_cdt_tdt_refuse.1⟩

/-! ### Discovery: Zero-Support Nirvana Phase Collapse (Zero-Error Transparent Newcomb) -/

/-- **Zero-Error Transparent Newcomb**: Omega is 100% accurate (`prior true = 1, prior false = 0`).
Because `Empty` (`false`) is never observed when `π true = true`, `HasFaithfulSupport` fails! -/
def zeroErrorTransparentNewcombSCM : StructuralModel Bool Bool Bool Bool ℚ where
  pred π acc := if acc then π true else !π true
  obsOf boxBFull _ := boxBFull
  outcome _ boxBFull a := (if boxBFull then 1000000 else 0) + (if a then 0 else 1000)
  prior acc := if acc then 1 else 0
  prior_nonneg acc := by cases acc <;> norm_num
  prior_sum := by rw [Fintype.sum_bool]; norm_num
  util w := w

def zeroErrorTransparentNewcomb : PolicyProblem Bool Bool Bool ℚ :=
  zeroErrorTransparentNewcombSCM.toPolicyProblem

/-- **Zero-Support Nirvana Phase Collapse Theorem**:
In 100%-accurate Transparent Newcomb (`ε = 0`, where `HasFaithfulSupport` fails):
1. Under **UDT 1.1**, both `alwaysOneBox` (`fun _ => true`) and `id` earn **`$1,000,000`**.
2. Under the **Causal Nirvana Trick**, for **EVERY** Nirvana payoff `M : ℚ` (no matter how huge!):
   * **Every** policy `π` earns at most `$1,000` (because the counterfeit two-boxing mimic
     `π₀ := fun b => if b then false else π false` shows `Empty` and agrees with `π` on `Empty`,
     never triggering Nirvana!),
   * **`alwaysOneBox` collapses all the way to `≤ $0`** (mimicked by `fun b => !b`!),
   * **`id` collapses to `≤ $1,000`** (mimicked by `fun _ => false`!).
3. For `M = 2000000`, **`alwaysTwoBox` (`fun _ => false`) achieves `$1,000` and is Nirvana-optimal**
   while **`alwaysOneBox` is strictly suboptimal (`≤ 0 < 1000`)**!

Contrasted with `transparentNewcomb_nirvana_exact` (`ε = 1/100` restores `$990,010`), this proves
that `HasFaithfulSupport` (nonzero observation coverage / exploration / predictor error) is a
**necessary** structural threshold for the Causal Nirvana Trick! -/
theorem zeroErrorTransparentNewcomb_nirvana_collapse :
    zeroErrorTransparentNewcomb.policyEU (fun _ => true) = 1000000 ∧
    zeroErrorTransparentNewcomb.policyEU id = 1000000 ∧
    (∀ M : ℚ, ∀ π : Bool → Bool, (nirvanaFrame zeroErrorTransparentNewcomb M).eu π ≤ 1000) ∧
    (∀ M : ℚ, (nirvanaFrame zeroErrorTransparentNewcomb M).eu (fun _ => true) ≤ 0) ∧
    (nirvanaFrame zeroErrorTransparentNewcomb 2000000).eu (fun _ => false) = 1000 ∧
    (nirvanaFrame zeroErrorTransparentNewcomb 2000000).IsOpt (fun _ => false) ∧
    ¬(nirvanaFrame zeroErrorTransparentNewcomb 2000000).IsOpt (fun _ => true) := by
  have heu_tt : zeroErrorTransparentNewcomb.policyEU (fun _ => true) = 1000000 := by
    simp [PolicyProblem.policyEU, zeroErrorTransparentNewcomb,
      StructuralModel.toPolicyProblem, zeroErrorTransparentNewcombSCM]
  have heu_id : zeroErrorTransparentNewcomb.policyEU id = 1000000 := by
    simp [PolicyProblem.policyEU, zeroErrorTransparentNewcomb,
      StructuralModel.toPolicyProblem, zeroErrorTransparentNewcombSCM]
  have heu_ff : zeroErrorTransparentNewcomb.policyEU (fun _ => false) = 1000 := by
    simp [PolicyProblem.policyEU, zeroErrorTransparentNewcomb,
      StructuralModel.toPolicyProblem, zeroErrorTransparentNewcombSCM]
  have hcollapse_all : ∀ (M : ℚ) (π : Bool → Bool),
      (nirvanaFrame zeroErrorTransparentNewcomb M).eu π ≤ 1000 := by
    intro M π
    let π₀ : Bool → Bool := fun b => if b then false else π false
    have hbr : ((nirvanaInfra zeroErrorTransparentNewcomb).val π₀).eval
        (fun env => nirvanaUtil zeroErrorTransparentNewcomb M
          ((nirvanaCartesianFrame zeroErrorTransparentNewcomb).eval π env)) =
        zeroErrorTransparentNewcomb.policyEU π₀ := by
      refine nirvanaBranch_eq_of_agree zeroErrorTransparentNewcomb M π₀ π ?_
      intro acc hpos
      cases acc
      · simp [zeroErrorTransparentNewcomb, StructuralModel.toPolicyProblem,
          zeroErrorTransparentNewcombSCM] at hpos
      · simp [π₀, zeroErrorTransparentNewcomb, StructuralModel.toPolicyProblem,
          zeroErrorTransparentNewcombSCM]
    have hle : (nirvanaFrame zeroErrorTransparentNewcomb M).eu π ≤
        zeroErrorTransparentNewcomb.policyEU π₀ := by
      rw [← hbr]
      exact (nirvanaInfra zeroErrorTransparentNewcomb).eval_le _ π₀
    refine le_trans hle ?_
    simp only [PolicyProblem.policyEU, zeroErrorTransparentNewcomb,
      StructuralModel.toPolicyProblem, zeroErrorTransparentNewcombSCM, π₀, Fintype.sum_bool]
    cases h : π false <;> norm_num [h]
  have hcollapse_tt : ∀ M : ℚ,
      (nirvanaFrame zeroErrorTransparentNewcomb M).eu (fun _ => true) ≤ 0 := by
    intro M
    let π₀ : Bool → Bool := fun b => !b
    have hbr : ((nirvanaInfra zeroErrorTransparentNewcomb).val π₀).eval
        (fun env => nirvanaUtil zeroErrorTransparentNewcomb M
          ((nirvanaCartesianFrame zeroErrorTransparentNewcomb).eval (fun _ => true) env)) = 0 := by
      rw [nirvanaBranch_eq_of_agree zeroErrorTransparentNewcomb M π₀ (fun _ => true) ?_]
      · simp [PolicyProblem.policyEU, zeroErrorTransparentNewcomb,
          StructuralModel.toPolicyProblem, zeroErrorTransparentNewcombSCM, π₀]
      · intro acc hpos
        cases acc
        · simp [zeroErrorTransparentNewcomb, StructuralModel.toPolicyProblem,
            zeroErrorTransparentNewcombSCM] at hpos
        · simp [π₀, zeroErrorTransparentNewcomb, StructuralModel.toPolicyProblem,
            zeroErrorTransparentNewcombSCM]
    rw [← hbr]
    exact (nirvanaInfra zeroErrorTransparentNewcomb).eval_le _ π₀
  have hU : ∀ (π' : Bool → Bool) (acc : Bool),
      (0 : ℚ) ≤ zeroErrorTransparentNewcomb.util (zeroErrorTransparentNewcomb.world π' acc) ∧
      zeroErrorTransparentNewcomb.util (zeroErrorTransparentNewcomb.world π' acc) ≤ 1001000 := by
    intro π' acc
    simp only [zeroErrorTransparentNewcomb, StructuralModel.toPolicyProblem,
      zeroErrorTransparentNewcombSCM]
    cases acc <;> cases h1 : π' true <;> cases h2 : π' false <;> norm_num [h1, h2]
  have hp_min : ∀ acc : Bool,
      zeroErrorTransparentNewcomb.prior acc = 0 ∨
      (1 : ℚ) ≤ zeroErrorTransparentNewcomb.prior acc := by
    intro acc
    simp only [zeroErrorTransparentNewcomb, StructuralModel.toPolicyProblem,
      zeroErrorTransparentNewcombSCM]
    cases acc <;> norm_num
  have hnirv_ff :
      (nirvanaFrame zeroErrorTransparentNewcomb 2000000).eu (fun _ => false) = 1000 := by
    rw [← heu_ff]
    refine nirvana_trick_eq_of_no_worse_mimic zeroErrorTransparentNewcomb hU
      (by norm_num) hp_min (by norm_num) (fun _ => false) ?_
    intro π₀ hagree
    have h1 : (false : Bool) = π₀ (π₀ true) :=
      hagree true (by simp [zeroErrorTransparentNewcomb, StructuralModel.toPolicyProblem,
        zeroErrorTransparentNewcombSCM])
    rw [heu_ff]
    simp only [PolicyProblem.policyEU, zeroErrorTransparentNewcomb,
      StructuralModel.toPolicyProblem, zeroErrorTransparentNewcombSCM, Fintype.sum_bool]
    cases hπt : π₀ true
    · rw [hπt] at h1
      have hπf : π₀ false = false := h1.symm
      norm_num [hπt, hπf]
    · rw [hπt] at h1
      norm_num [hπt] at h1
  have hopt_ff : (nirvanaFrame zeroErrorTransparentNewcomb 2000000).IsOpt (fun _ => false) := by
    intro π
    rw [hnirv_ff]
    exact hcollapse_all 2000000 π
  refine ⟨heu_tt, heu_id, hcollapse_all, hcollapse_tt, hnirv_ff, hopt_ff, ?_⟩
  intro hopt_tt
  have h1 := hopt_tt (fun _ => false)
  have h2 := hcollapse_tt 2000000
  linarith

end NirvanaDilemmas

end Rati.Cartesian.InfraBayesian
