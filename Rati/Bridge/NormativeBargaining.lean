/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.Axiomatic
import Rati.Irrationality.NormativeUncertainty

/-!
# Bridge: Two-Theory Normative Uncertainty and Axiomatic Bargaining (ROSE, Nash, Range-Norm)

Connects two-theory normative uncertainty (`Rati.Irrationality.NormativeUncertainty`) directly to
2-player axiomatic bargaining (`Rati.Bargaining.Axiomatic`), completely `ℝ`-free over any linearly
ordered field `R` (`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`):

## Main definitions & results

1. **§1 Bridging Two-Theory Normative Uncertainty to `Rati.Bargaining.Axiomatic`**:
   * `feasibleUtilitySet u₁ u₂`: lottery-feasible normative utility pairs
     `{(π.expect u₁, π.expect u₂) | π : ProbDist A R}`.
   * `feasibleUtilitySet_isConvex2D`: exact convexity via `ProbDist.mix`.
   * `normativeBargainingProblem u₁ u₂ d`: induced 2-player bargaining problem on
     `feasibleUtilitySet u₁ u₂` with disagreement baseline `d`.
   * `feasibleUtilitySet_utopia_of_dictators_ir` & **`feasibleUtilitySet_utopia`**:
     `(finMax u₁, finMax u₂)` is the exact bargaining utopia point (`IsUtopiaPoint`) whenever the
     disagreement baseline `d` does not exclude the two theories' dictator points (in particular
     whenever `d.1 ≤ finMin u₁` and `d.2 ≤ finMin u₂`).
   * `IsROSEMetaPoint u₁ u₂ p`: ROSE normative meta-aggregation defined directly as
     `IsROSEBargainingPoint (feasibleUtilitySet u₁ u₂) (finMax u₁, finMax u₂) p`.
   * `roseMeta_pareto`: every ROSE meta-aggregation point is strongly Pareto optimal.
   * **`roseMeta_affine_invariance`**: exact scale- and shift-invariance under independent positive
     affine rescalings `(a₁ * u₁ + b₁, a₂ * u₂ + b₂)` (`0 < a₁, 0 < a₂`), directly via
     `roseBargaining_affine_invariance` (immune to intertheoretic scale-hacking).
   * **`roseMeta_disagreement_invariant`**: complete invariance to arbitrary disagreement baselines
     `d₁, d₂` (directly via `roseBargaining_disagreement_invariance` — zero dependence on esoteric
     "counterfactual without AI" status-quo points).
   * **`roseMeta_dominates_random_theory_dictator`**: directly via
     `roseBargaining_dominates_randomDictator` — weakly Pareto-dominates flipping a `50/50` coin
     between maximizing theory 1 and maximizing theory 2 (`coinFlipLottery`).

2. **§2 Honest Three-Way Comparison: Exact Reference-Anchor Separation Witnesses**:
   Every scale-invariant normative aggregation rule anchors intertheoretic trade-offs on *some*
   reference feature of the feasible set. Three concrete `ℝ`-free witnesses isolate each method's
   exact trade-off:
   * **Witness 1 — `rangeNorm_sensitive_to_irrelevant_bad_option`** (`finMin` anchor):
     Adding a single strictly Pareto-dominated terrible option `(-100, 0)` to a 3-action menu
     flips `normLinearMetaAgg` under uniform `50/50` credence from strictly preferring action `0`
     (`13/20 < 7/10`) to strictly preferring action `1` (`7/10 < 213/220`), whereas both ROSE
     (`(13/2, 7)`) and Nash at `(0, 0)` (`(22/3, 44/7)`) stay identically invariant.
   * **Witness 2 — `nash_sensitive_to_disagreement_point_while_rose_invariant`** (`d` anchor):
     On the simplex `{(x, y) | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 10}` realized by `(10, 0), (0, 10), (0, 0)`,
     shifting the disagreement baseline from `d₁ = (0, 0)` to `d₂ = (-4, 0)` shifts the unique Nash
     solution from `(5, 5)` to `(3, 7) ≠ (5, 5)` (and shifting upward to `d₃ = (4, 0)` shifts Nash
     to `(7, 3) ≠ (5, 5)`), whereas the ROSE bargaining point stays uniquely `(5, 5)` (with both
     `d₁` and `d₂` preserving the exact `IsUtopiaPoint` `(10, 10)`).
   * **Witness 3 — `rose_sensitive_to_utopia_corner`** (`finMax` / utopia anchor):
     Honest limitation of ROSE: adding a single extreme unilateral corner `(12, 0)` to the 3-action
     menu `{(0, 0), (10, 4), (4, 10)}` leaves `(7, 7)` strongly Pareto optimal and leaves the
     unique Nash solution at `(0, 0)` unchanged at `(7, 7)`, yet shifts the utopia from `(10, 10)`
     to `(12, 10)` so `(7, 7)` is *no longer* a ROSE point and the unique ROSE point moves strictly
     toward theory 1 to `(8, 6) ≠ (7, 7)`.
-/

namespace Rati.Bridge.NormativeBargaining

open Rati.Bargaining Rati.Irrationality Rati.Learning Rati.Math

/-! ## §1 Bridging Two-Theory Normative Uncertainty to `Rati.Bargaining.Axiomatic` -/

section Bridge

variable {A R : Type*} [Fintype A] [Field R] [LinearOrder R]

/-- The **lottery-feasible normative utility set** of two competing normative theories
`u₁, u₂ : A → R`: all expected utility pairs `(π.expect u₁, π.expect u₂)` attained by finite
lotteries `π : ProbDist A R`. -/
def feasibleUtilitySet (u₁ u₂ : A → R) : Set (R × R) :=
  {p | ∃ π : ProbDist A R, p = (π.expect u₁, π.expect u₂)}

lemma mem_feasibleUtilitySet {u₁ u₂ : A → R} {p : R × R} :
    p ∈ feasibleUtilitySet u₁ u₂ ↔ ∃ π : ProbDist A R, p = (π.expect u₁, π.expect u₂) :=
  Iff.rfl

/-- The 2-player bargaining problem induced by two competing normative theories `u₁, u₂ : A → R`
and a disagreement baseline `d : R × R`. -/
def normativeBargainingProblem (u₁ u₂ : A → R) (d : R × R) : BargainingProblem R where
  S := feasibleUtilitySet u₁ u₂
  d := d

lemma feasibleUtilitySet_mapAffine (u₁ u₂ : A → R) (a₁ b₁ a₂ b₂ : R) :
    feasibleUtilitySet (fun a => a₁ * u₁ a + b₁) (fun a => a₂ * u₂ a + b₂) =
      affineMap a₁ b₁ a₂ b₂ '' feasibleUtilitySet u₁ u₂ := by
  ext p
  constructor
  · rintro ⟨π, rfl⟩
    refine ⟨(π.expect u₁, π.expect u₂), ⟨π, rfl⟩, ?_⟩
    simp only [affineMap, ProbDist.expect_add, ProbDist.expect_const_mul, ProbDist.expect_const]
  · rintro ⟨_, ⟨π, rfl⟩, rfl⟩
    refine ⟨π, ?_⟩
    simp only [affineMap, ProbDist.expect_add, ProbDist.expect_const_mul, ProbDist.expect_const]

section OrderedBridge

variable [IsStrictOrderedRing R]

/-- Every pure action `a : A` attains its utility pair `(u₁ a, u₂ a)` in `feasibleUtilitySet` via
the point-mass lottery `ProbDist.dirac a`. -/
lemma dirac_mem_feasibleUtilitySet (u₁ u₂ : A → R) (a : A) :
    (u₁ a, u₂ a) ∈ feasibleUtilitySet u₁ u₂ := by
  classical
  exact ⟨ProbDist.dirac a, by simp⟩

/-- Any convex combination of two pure action utility pairs lies in `feasibleUtilitySet`. -/
lemma mix_dirac_mem_feasibleUtilitySet (u₁ u₂ : A → R) (a b : A)
    {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * u₁ a + t * u₁ b, (1 - t) * u₂ a + t * u₂ b) ∈ feasibleUtilitySet u₁ u₂ := by
  classical
  refine ⟨ProbDist.mix t ht0 ht1 (ProbDist.dirac a) (ProbDist.dirac b), ?_⟩
  simp [ProbDist.expect_mix]

/-- Any linear upper bound `c₁ * u₁ a + c₂ * u₂ a ≤ M` valid on all pure actions `a : A`
automatically holds on the entire lottery-feasible set `feasibleUtilitySet u₁ u₂`. -/
lemma feasibleUtilitySet_linear_bound {u₁ u₂ : A → R} {c₁ c₂ M : R}
    (h : ∀ a : A, c₁ * u₁ a + c₂ * u₂ a ≤ M) :
    ∀ q ∈ feasibleUtilitySet u₁ u₂, c₁ * q.1 + c₂ * q.2 ≤ M := by
  rintro _ ⟨π, rfl⟩
  calc c₁ * π.expect u₁ + c₂ * π.expect u₂
      = π.expect (fun a => c₁ * u₁ a + c₂ * u₂ a) := by
          rw [ProbDist.expect_add, ProbDist.expect_const_mul, ProbDist.expect_const_mul]
    _ ≤ π.expect (fun _ => M) := π.expect_mono h
    _ = M := π.expect_const M

/-- **Convexity of the Lottery-Feasible Normative Utility Set (`feasibleUtilitySet_isConvex2D`)**:
`feasibleUtilitySet u₁ u₂` is convex in `R × R`, witnessed directly by `ProbDist.mix`. -/
theorem feasibleUtilitySet_isConvex2D (u₁ u₂ : A → R) :
    IsConvex2D (feasibleUtilitySet u₁ u₂) := by
  rintro _ ⟨π₁, rfl⟩ _ ⟨π₂, rfl⟩ t ht0 ht1
  refine ⟨ProbDist.mix t ht0 ht1 π₁ π₂, ?_⟩
  simp only [ProbDist.expect_mix]

/-- Every feasible lottery utility pair is bounded coordinatewise by `(finMax u₁, finMax u₂)`. -/
lemma feasibleUtilitySet_le_utopia [Nonempty A] (u₁ u₂ : A → R) :
    ∀ q ∈ feasibleUtilitySet u₁ u₂, q.1 ≤ finMax u₁ ∧ q.2 ≤ finMax u₂ := by
  rintro _ ⟨π, rfl⟩
  exact ⟨π.expect_le_finMax u₁, π.expect_le_finMax u₂⟩

/-- Every feasible lottery utility pair is bounded below coordinatewise by `(finMin u₁, finMin u₂)`.
-/
lemma nadir_le_feasibleUtilitySet [Nonempty A] (u₁ u₂ : A → R) :
    ∀ q ∈ feasibleUtilitySet u₁ u₂, finMin u₁ ≤ q.1 ∧ finMin u₂ ≤ q.2 := by
  rintro _ ⟨π, rfl⟩
  exact ⟨π.finMin_le_expect u₁, π.finMin_le_expect u₂⟩

/-- `(finMax u₁, finMax u₂)` is the bargaining utopia point (`IsUtopiaPoint`) of
`normativeBargainingProblem u₁ u₂ d` whenever both theories have dictator actions that remain
individually rational with respect to `d`. -/
theorem feasibleUtilitySet_utopia_of_dictators_ir [Nonempty A]
    (u₁ u₂ : A → R) (d : R × R)
    (hd₁ : ∃ a₁ : A, u₁ a₁ = finMax u₁ ∧ d.2 ≤ u₂ a₁)
    (hd₂ : ∃ a₂ : A, u₂ a₂ = finMax u₂ ∧ d.1 ≤ u₁ a₂) :
    IsUtopiaPoint (normativeBargainingProblem u₁ u₂ d) (finMax u₁, finMax u₂) := by
  rcases hd₁ with ⟨a₁, ha₁, hda₁⟩
  rcases hd₂ with ⟨a₂, ha₂, hda₂⟩
  refine ⟨fun q hq _ => feasibleUtilitySet_le_utopia u₁ u₂ q hq, ?_, ?_⟩
  · refine ⟨u₂ a₁, ?_, ?_⟩
    · rw [normativeBargainingProblem, ← ha₁]
      exact dirac_mem_feasibleUtilitySet u₁ u₂ a₁
    · exact ⟨le_trans hda₂ (le_finMax u₁ a₂), hda₁⟩
  · refine ⟨u₁ a₂, ?_, ?_⟩
    · rw [normativeBargainingProblem, ← ha₂]
      exact dirac_mem_feasibleUtilitySet u₁ u₂ a₂
    · exact ⟨hda₂, le_trans hda₁ (le_finMax u₂ a₁)⟩

/-- **Normative Utopia Point (`feasibleUtilitySet_utopia`)**:
For any disagreement baseline `d` weakly below the nadir `(finMin u₁, finMin u₂)`, the exact
bargaining utopia point (`IsUtopiaPoint`) of `normativeBargainingProblem u₁ u₂ d` is
`(finMax u₁, finMax u₂)`, attained on each coordinate by a Dirac maximizer `ProbDist.dirac a_star`.
-/
theorem feasibleUtilitySet_utopia [Nonempty A]
    (u₁ u₂ : A → R) (d : R × R) (hd₁ : d.1 ≤ finMin u₁) (hd₂ : d.2 ≤ finMin u₂) :
    IsUtopiaPoint (normativeBargainingProblem u₁ u₂ d) (finMax u₁, finMax u₂) := by
  rcases finMax_exists u₁ with ⟨a₁, ha₁⟩
  rcases finMax_exists u₂ with ⟨a₂, ha₂⟩
  exact feasibleUtilitySet_utopia_of_dictators_ir u₁ u₂ d
    ⟨a₁, ha₁.symm, le_trans hd₂ (finMin_le u₂ a₁)⟩
    ⟨a₂, ha₂.symm, le_trans hd₁ (finMin_le u₁ a₂)⟩

/-- **ROSE Normative Meta-Aggregation (`IsROSEMetaPoint`)**:
A utility pair `p ∈ R × R` is a ROSE normative meta-aggregation point for competing theories
`u₁, u₂ : A → R` when `p` is a ROSE bargaining point of `feasibleUtilitySet u₁ u₂` with respect to
the normative utopia point `(finMax u₁, finMax u₂)`. -/
def IsROSEMetaPoint [Nonempty A] (u₁ u₂ : A → R) (p : R × R) : Prop :=
  IsROSEBargainingPoint (feasibleUtilitySet u₁ u₂) (finMax u₁, finMax u₂) p

/-- Every ROSE normative meta-aggregation point is strongly Pareto optimal on
`feasibleUtilitySet u₁ u₂`. -/
theorem roseMeta_pareto [Nonempty A] {u₁ u₂ : A → R} {p : R × R}
    (hROSE : IsROSEMetaPoint u₁ u₂ p) :
    IsParetoOptimal (feasibleUtilitySet u₁ u₂) p := by
  rcases hROSE with ⟨hpS, a₁, a₂, ha₁, ha₂, hsup, _⟩
  refine ⟨hpS, fun q hq hq1 hq2 => ?_⟩
  have hle := hsup q hq
  have h1 : 0 ≤ a₁ * (q.1 - p.1) := mul_nonneg ha₁.le (sub_nonneg.mpr hq1)
  have h2 : 0 ≤ a₂ * (q.2 - p.2) := mul_nonneg ha₂.le (sub_nonneg.mpr hq2)
  have hz1 : a₁ * (q.1 - p.1) = 0 := by linarith
  have hz2 : a₂ * (q.2 - p.2) = 0 := by linarith
  have hx : q.1 = p.1 := sub_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_left ha₁.ne')
  have hy : q.2 = p.2 := sub_eq_zero.mp ((mul_eq_zero.mp hz2).resolve_left ha₂.ne')
  exact Prod.ext hx hy

/-- **Core Property 1 — Affine Invariance of ROSE Meta-Aggregation (`roseMeta_affine_invariance`)**:
Independently rescaling and shifting competing normative theories `(u₁, u₂)` to
`(a₁ * u₁ + b₁, a₂ * u₂ + b₂)` (`0 < a₁, 0 < a₂`) maps `IsROSEMetaPoint` identically via
`(a₁ * p.1 + b₁, a₂ * p.2 + b₂)`, directly invoking `roseBargaining_affine_invariance`.
Thus ROSE meta-aggregation is 100% immune to intertheoretic scale-hacking. -/
theorem roseMeta_affine_invariance [Nonempty A] {u₁ u₂ : A → R} {p : R × R}
    {a₁ b₁ a₂ b₂ : R} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsROSEMetaPoint (fun a => a₁ * u₁ a + b₁) (fun a => a₂ * u₂ a + b₂)
        (a₁ * p.1 + b₁, a₂ * p.2 + b₂) ↔
      IsROSEMetaPoint u₁ u₂ p := by
  unfold IsROSEMetaPoint
  have hS := feasibleUtilitySet_mapAffine u₁ u₂ a₁ b₁ a₂ b₂
  have hU : (finMax (fun a => a₁ * u₁ a + b₁), finMax (fun a => a₂ * u₂ a + b₂)) =
      affineMap a₁ b₁ a₂ b₂ (finMax u₁, finMax u₂) := by
    ext <;> simp only [affineMap, finMax_add_const, finMax_mul_nonneg ha₁.le,
      finMax_mul_nonneg ha₂.le]
  rw [hS, hU]
  exact roseBargaining_affine_invariance ha₁ ha₂

/-- **Core Property 2 — Disagreement-Point Invariance of ROSE Meta-Aggregation
(`roseMeta_disagreement_invariant`)**:
For ANY two disagreement points `d₁, d₂ : R × R`, the ROSE bargaining point of
`normativeBargainingProblem u₁ u₂ d₁` and `normativeBargainingProblem u₁ u₂ d₂` at the normative
utopia `(finMax u₁, finMax u₂)` is completely independent of `d₁` and `d₂` (proved directly via
`roseBargaining_disagreement_invariance` anchored at the nadir problem). -/
theorem roseMeta_disagreement_invariant [Nonempty A]
    (u₁ u₂ : A → R) (d₁ d₂ p : R × R) :
    IsROSEBargainingPoint (normativeBargainingProblem u₁ u₂ d₁).S (finMax u₁, finMax u₂) p ↔
      IsROSEBargainingPoint (normativeBargainingProblem u₁ u₂ d₂).S (finMax u₁, finMax u₂) p := by
  let P₀ := normativeBargainingProblem u₁ u₂ (finMin u₁, finMin u₂)
  have hU₀ : IsUtopiaPoint P₀ (finMax u₁, finMax u₂) :=
    feasibleUtilitySet_utopia u₁ u₂ (finMin u₁, finMin u₂) le_rfl le_rfl
  have h1 :
      IsROSEBargainingPoint (normativeBargainingProblem u₁ u₂ d₁).S (finMax u₁, finMax u₂) p ↔
        IsROSEBargainingPoint P₀.S (finMax u₁, finMax u₂) p :=
    roseBargaining_disagreement_invariance rfl hU₀ hU₀
  have h2 :
      IsROSEBargainingPoint (normativeBargainingProblem u₁ u₂ d₂).S (finMax u₁, finMax u₂) p ↔
        IsROSEBargainingPoint P₀.S (finMax u₁, finMax u₂) p :=
    roseBargaining_disagreement_invariance rfl hU₀ hU₀
  exact h1.trans h2.symm

/-- Disagreement-point invariance for arbitrary IR-induced utopia points `U₁, U₂`: whenever two
disagreement baselines `d₁, d₂` both leave the theories' dictator points individually rational,
their bargaining utopia points `U₁, U₂` both equal `(finMax u₁, finMax u₂)` and induce the exact
same ROSE points as `IsROSEMetaPoint u₁ u₂`. -/
theorem roseMeta_disagreement_invariant_utopia [Nonempty A]
    {u₁ u₂ : A → R} {d₁ d₂ U₁ U₂ p : R × R}
    (hd₁ : (∃ a₁ : A, u₁ a₁ = finMax u₁ ∧ d₁.2 ≤ u₂ a₁) ∧
           (∃ a₂ : A, u₂ a₂ = finMax u₂ ∧ d₁.1 ≤ u₁ a₂))
    (hd₂ : (∃ a₁ : A, u₁ a₁ = finMax u₁ ∧ d₂.2 ≤ u₂ a₁) ∧
           (∃ a₂ : A, u₂ a₂ = finMax u₂ ∧ d₂.1 ≤ u₁ a₂))
    (hU₁ : IsUtopiaPoint (normativeBargainingProblem u₁ u₂ d₁) U₁)
    (hU₂ : IsUtopiaPoint (normativeBargainingProblem u₁ u₂ d₂) U₂) :
    (IsROSEBargainingPoint (normativeBargainingProblem u₁ u₂ d₁).S U₁ p ↔
      IsROSEBargainingPoint (normativeBargainingProblem u₁ u₂ d₂).S U₂ p) ∧
    (IsROSEBargainingPoint (normativeBargainingProblem u₁ u₂ d₁).S U₁ p ↔
      IsROSEMetaPoint u₁ u₂ p) := by
  have hM₁ : IsUtopiaPoint (normativeBargainingProblem u₁ u₂ d₁) (finMax u₁, finMax u₂) :=
    feasibleUtilitySet_utopia_of_dictators_ir u₁ u₂ d₁ hd₁.1 hd₁.2
  have hM₂ : IsUtopiaPoint (normativeBargainingProblem u₁ u₂ d₂) (finMax u₁, finMax u₂) :=
    feasibleUtilitySet_utopia_of_dictators_ir u₁ u₂ d₂ hd₂.1 hd₂.2
  have hiff₁ :
      IsROSEBargainingPoint (normativeBargainingProblem u₁ u₂ d₁).S U₁ p ↔
        IsROSEMetaPoint u₁ u₂ p :=
    roseBargaining_disagreement_invariance rfl hU₁ hM₁
  have hiff₂ :
      IsROSEBargainingPoint (normativeBargainingProblem u₁ u₂ d₂).S U₂ p ↔
        IsROSEMetaPoint u₁ u₂ p :=
    roseBargaining_disagreement_invariance rfl hU₂ hM₂
  exact ⟨hiff₁.trans hiff₂.symm, hiff₁⟩

/-- The `50/50` coin-flip lottery between actions `a₁` and `a₂`. -/
def coinFlipLottery [DecidableEq A] (a₁ a₂ : A) : ProbDist A R :=
  ProbDist.mix (1 / 2) (by positivity) (by linarith) (ProbDist.dirac a₁) (ProbDist.dirac a₂)

@[simp]
lemma coinFlipLottery_expect [DecidableEq A] (a₁ a₂ : A) (f : A → R) :
    (coinFlipLottery (R := R) a₁ a₂).expect f = (f a₁ + f a₂) / 2 := by
  unfold coinFlipLottery
  rw [ProbDist.expect_mix, ProbDist.expect_dirac, ProbDist.expect_dirac]
  ring

/-- **Core Property 3 — Random-Theory-Dictator Dominance of ROSE Meta-Aggregation
(`roseMeta_dominates_random_theory_dictator`)**:
For any theory-1 maximizer `a₁` (`u₁ a₁ = finMax u₁`) and theory-2 maximizer `a₂`
(`u₂ a₂ = finMax u₂`), every ROSE normative meta-aggregation point `p` weakly Pareto-dominates
flipping a `50/50` coin between maximizing theory 1 and maximizing theory 2 (`coinFlipLottery`),
directly via `roseBargaining_dominates_randomDictator`. -/
theorem roseMeta_dominates_random_theory_dictator [DecidableEq A] [Nonempty A]
    {u₁ u₂ : A → R} {a₁ a₂ : A} {p : R × R}
    (ha₁ : u₁ a₁ = finMax u₁) (ha₂ : u₂ a₂ = finMax u₂)
    (hROSE : IsROSEMetaPoint u₁ u₂ p) :
    (coinFlipLottery (R := R) a₁ a₂).expect u₁ ≤ p.1 ∧
      (coinFlipLottery (R := R) a₁ a₂).expect u₂ ≤ p.2 := by
  have hp₁ : (finMax u₁, u₂ a₁) ∈ feasibleUtilitySet u₁ u₂ := by
    rw [← ha₁]; exact dirac_mem_feasibleUtilitySet u₁ u₂ a₁
  have hp₂ : (u₁ a₂, finMax u₂) ∈ feasibleUtilitySet u₁ u₂ := by
    rw [← ha₂]; exact dirac_mem_feasibleUtilitySet u₁ u₂ a₂
  have hdom := roseBargaining_dominates_randomDictator hp₁ hp₂ hROSE
  rw [coinFlipLottery_expect, coinFlipLottery_expect, ha₁, ha₂]
  exact hdom

end OrderedBridge

end Bridge

/-! ## §2 Honest Three-Way Comparison: Exact Reference-Anchor Separation Witnesses -/

section SeparationWitnesses

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### Witness 1: `rangeNorm` Is Sensitive to an Irrelevant Bad Option (`finMin` Anchor) -/

/-- Base 3-action menu for Witness 1: theory 1 assigns `(10, 3, 0)`. -/
def badOptBaseU₁ : Fin 3 → R
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 0

/-- Base 3-action menu for Witness 1: theory 2 assigns `(4, 10, 0)`. -/
def badOptBaseU₂ : Fin 3 → R
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 0

/-- Packaged two-theory utility family on `Bool × Fin 3` for Witness 1. -/
def badOptBaseU : Bool → Fin 3 → R
  | false => badOptBaseU₁
  | true => badOptBaseU₂

/-- Extended 4-action menu for Witness 1: adds a strictly Pareto-dominated terrible action `3`
with payoff `-100` for theory 1. -/
def badOptExtU₁ : Fin 4 → R
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => -100

/-- Extended 4-action menu for Witness 1: adds action `3` with payoff `0` for theory 2. -/
def badOptExtU₂ : Fin 4 → R
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

/-- Packaged two-theory utility family on `Bool × Fin 4` for Witness 1. -/
def badOptExtU : Bool → Fin 4 → R
  | false => badOptExtU₁
  | true => badOptExtU₂

private lemma badOptBaseU₁_finMax : finMax (badOptBaseU₁ (R := R)) = 10 := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [badOptBaseU₁]; norm_num
      | ⟨1, _⟩ => dsimp [badOptBaseU₁]; norm_num
      | ⟨2, _⟩ => dsimp [badOptBaseU₁]; norm_num
  · simpa [badOptBaseU₁] using le_finMax (badOptBaseU₁ (R := R)) 0

private lemma badOptBaseU₁_finMin : finMin (badOptBaseU₁ (R := R)) = 0 := by
  apply le_antisymm
  · simpa [badOptBaseU₁] using finMin_le (badOptBaseU₁ (R := R)) 2
  · exact le_finMin_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [badOptBaseU₁]; norm_num
      | ⟨1, _⟩ => dsimp [badOptBaseU₁]; norm_num
      | ⟨2, _⟩ => dsimp [badOptBaseU₁]; norm_num

private lemma badOptBaseU₂_finMax : finMax (badOptBaseU₂ (R := R)) = 10 := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [badOptBaseU₂]; norm_num
      | ⟨1, _⟩ => dsimp [badOptBaseU₂]; norm_num
      | ⟨2, _⟩ => dsimp [badOptBaseU₂]; norm_num
  · simpa [badOptBaseU₂] using le_finMax (badOptBaseU₂ (R := R)) 1

private lemma badOptBaseU₂_finMin : finMin (badOptBaseU₂ (R := R)) = 0 := by
  apply le_antisymm
  · simpa [badOptBaseU₂] using finMin_le (badOptBaseU₂ (R := R)) 2
  · exact le_finMin_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [badOptBaseU₂]; norm_num
      | ⟨1, _⟩ => dsimp [badOptBaseU₂]; norm_num
      | ⟨2, _⟩ => dsimp [badOptBaseU₂]; norm_num

private lemma badOptExtU₁_finMax : finMax (badOptExtU₁ (R := R)) = 10 := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [badOptExtU₁]; norm_num
      | ⟨1, _⟩ => dsimp [badOptExtU₁]; norm_num
      | ⟨2, _⟩ => dsimp [badOptExtU₁]; norm_num
      | ⟨3, _⟩ => dsimp [badOptExtU₁]; norm_num
  · simpa [badOptExtU₁] using le_finMax (badOptExtU₁ (R := R)) 0

private lemma badOptExtU₁_finMin : finMin (badOptExtU₁ (R := R)) = -100 := by
  apply le_antisymm
  · simpa [badOptExtU₁] using finMin_le (badOptExtU₁ (R := R)) 3
  · exact le_finMin_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [badOptExtU₁]; norm_num
      | ⟨1, _⟩ => dsimp [badOptExtU₁]; norm_num
      | ⟨2, _⟩ => dsimp [badOptExtU₁]; norm_num
      | ⟨3, _⟩ => dsimp [badOptExtU₁]; norm_num

private lemma badOptExtU₂_finMax : finMax (badOptExtU₂ (R := R)) = 10 := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [badOptExtU₂]; norm_num
      | ⟨1, _⟩ => dsimp [badOptExtU₂]; norm_num
      | ⟨2, _⟩ => dsimp [badOptExtU₂]; norm_num
      | ⟨3, _⟩ => dsimp [badOptExtU₂]; norm_num
  · simpa [badOptExtU₂] using le_finMax (badOptExtU₂ (R := R)) 1

private lemma badOptExtU₂_finMin : finMin (badOptExtU₂ (R := R)) = 0 := by
  apply le_antisymm
  · simpa [badOptExtU₂] using finMin_le (badOptExtU₂ (R := R)) 2
  · exact le_finMin_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [badOptExtU₂]; norm_num
      | ⟨1, _⟩ => dsimp [badOptExtU₂]; norm_num
      | ⟨2, _⟩ => dsimp [badOptExtU₂]; norm_num
      | ⟨3, _⟩ => dsimp [badOptExtU₂]; norm_num

private lemma badOptBase_frontier :
    ∀ q ∈ feasibleUtilitySet (badOptBaseU₁ (R := R)) badOptBaseU₂,
      6 * q.1 + 7 * q.2 ≤ 88 :=
  feasibleUtilitySet_linear_bound fun a => by
    match a with
    | ⟨0, _⟩ => dsimp [badOptBaseU₁, badOptBaseU₂]; norm_num
    | ⟨1, _⟩ => dsimp [badOptBaseU₁, badOptBaseU₂]; norm_num
    | ⟨2, _⟩ => dsimp [badOptBaseU₁, badOptBaseU₂]; norm_num

private lemma badOptExt_frontier :
    ∀ q ∈ feasibleUtilitySet (badOptExtU₁ (R := R)) badOptExtU₂,
      6 * q.1 + 7 * q.2 ≤ 88 :=
  feasibleUtilitySet_linear_bound fun a => by
    match a with
    | ⟨0, _⟩ => dsimp [badOptExtU₁, badOptExtU₂]; norm_num
    | ⟨1, _⟩ => dsimp [badOptExtU₁, badOptExtU₂]; norm_num
    | ⟨2, _⟩ => dsimp [badOptExtU₁, badOptExtU₂]; norm_num
    | ⟨3, _⟩ => dsimp [badOptExtU₁, badOptExtU₂]; norm_num

/-- **Separation Witness 1 (`rangeNorm_sensitive_to_irrelevant_bad_option`)**:
Adding a single strictly Pareto-dominated terrible option `3` with utilities `(-100, 0)` to the
3-action menu `{(10, 4), (3, 10), (0, 0)}`:
1. Action `3` is strictly worse than every base action for theory 1 and weakly worse for theory 2.
2. Under uniform `50/50` credence, `normLinearMetaAgg` strictly prefers action `0` over action `1`
   on `Fin 3` (`13/20 < 7/10`), yet **flips** on `Fin 4` to strictly prefer action `1` over
   action `0` (`7/10 < 213/220`).
3. By contrast, both **ROSE** (`(13/2, 7)`) and **Nash** at `d = (0, 0)` (`(22/3, 44/7)`) remain
   uniquely and identically unchanged on `Fin 3` and `Fin 4`. -/
theorem rangeNorm_sensitive_to_irrelevant_bad_option :
    let w : ProbDist Bool R := ProbDist.uniform
    let P_base := normativeBargainingProblem (badOptBaseU₁ (R := R)) badOptBaseU₂ (0, 0)
    let P_ext := normativeBargainingProblem (badOptExtU₁ (R := R)) badOptExtU₂ (0, 0)
    (∀ a : Fin 3,
      badOptExtU₁ (R := R) 3 < badOptExtU₁ a.castSucc ∧
      badOptExtU₂ (R := R) 3 ≤ badOptExtU₂ a.castSucc) ∧
    normLinearMetaAgg w (badOptBaseU (R := R)) 1 <
      normLinearMetaAgg w (badOptBaseU (R := R)) 0 ∧
    normLinearMetaAgg w (badOptExtU (R := R)) 0 <
      normLinearMetaAgg w (badOptExtU (R := R)) 1 ∧
    (IsROSEMetaPoint (badOptBaseU₁ (R := R)) badOptBaseU₂ (13 / 2, 7) ∧
      ∀ p, IsROSEMetaPoint (badOptBaseU₁ (R := R)) badOptBaseU₂ p → p = (13 / 2, 7)) ∧
    (IsROSEMetaPoint (badOptExtU₁ (R := R)) badOptExtU₂ (13 / 2, 7) ∧
      ∀ p, IsROSEMetaPoint (badOptExtU₁ (R := R)) badOptExtU₂ p → p = (13 / 2, 7)) ∧
    (IsNashSolution P_base (22 / 3, 44 / 7) ∧
      ∀ p, IsNashSolution P_base p → p = (22 / 3, 44 / 7)) ∧
    (IsNashSolution P_ext (22 / 3, 44 / 7) ∧
      ∀ p, IsNashSolution P_ext p → p = (22 / 3, 44 / 7)) := by
  intro w P_base P_ext
  have hdom : ∀ a : Fin 3,
      badOptExtU₁ (R := R) 3 < badOptExtU₁ a.castSucc ∧
      badOptExtU₂ (R := R) 3 ≤ badOptExtU₂ a.castSucc := by
    intro a
    match a with
    | ⟨0, _⟩ => dsimp [badOptExtU₁, badOptExtU₂, Fin.castSucc]; constructor <;> norm_num
    | ⟨1, _⟩ => dsimp [badOptExtU₁, badOptExtU₂, Fin.castSucc]; constructor <;> norm_num
    | ⟨2, _⟩ => dsimp [badOptExtU₁, badOptExtU₂, Fin.castSucc]; constructor <;> norm_num
  have hbase_agg :
      normLinearMetaAgg w (badOptBaseU (R := R)) 1 <
        normLinearMetaAgg w (badOptBaseU (R := R)) 0 := by
    simp only [normLinearMetaAgg, ProbDist.expect, Fintype.sum_bool, w, ProbDist.uniform_apply,
      Fintype.card_bool, badOptBaseU, rangeNorm, badOptBaseU₁_finMax, badOptBaseU₁_finMin,
      badOptBaseU₂_finMax, badOptBaseU₂_finMin]
    have h10 : (10 : R) ≠ 0 := by norm_num
    simp only [h10, ↓reduceIte, badOptBaseU₁, badOptBaseU₂]
    norm_num
  have hext_agg :
      normLinearMetaAgg w (badOptExtU (R := R)) 0 <
        normLinearMetaAgg w (badOptExtU (R := R)) 1 := by
    simp only [normLinearMetaAgg, ProbDist.expect, Fintype.sum_bool, w, ProbDist.uniform_apply,
      Fintype.card_bool, badOptExtU, rangeNorm, badOptExtU₁_finMax, badOptExtU₁_finMin,
      badOptExtU₂_finMax, badOptExtU₂_finMin]
    have h1 : (10 : R) ≠ -100 := by norm_num
    have h2 : (10 : R) ≠ 0 := by norm_num
    simp only [h1, h2, ↓reduceIte, badOptExtU₁, badOptExtU₂]
    norm_num
  have hROSE_base_mem :
      ((13 / 2 : R), (7 : R)) ∈ feasibleUtilitySet (badOptBaseU₁ (R := R)) badOptBaseU₂ := by
    have h := mix_dirac_mem_feasibleUtilitySet (badOptBaseU₁ (R := R)) badOptBaseU₂ 0 1
      (t := 1 / 2) (by norm_num) (by norm_num)
    convert h using 1
    ext <;> dsimp [badOptBaseU₁, badOptBaseU₂] <;> norm_num
  have hROSE_base : IsROSEMetaPoint (badOptBaseU₁ (R := R)) badOptBaseU₂ (13 / 2, 7) := by
    refine ⟨hROSE_base_mem, 6, 7, by norm_num, by norm_num, fun q hq => ?_, ?_⟩
    · linarith [badOptBase_frontier q hq]
    · rw [badOptBaseU₁_finMax, badOptBaseU₂_finMax]; norm_num
  have hROSE_base_uniq :
      ∀ p, IsROSEMetaPoint (badOptBaseU₁ (R := R)) badOptBaseU₂ p → p = (13 / 2, 7) := by
    intro p hp
    have hrd := roseMeta_dominates_random_theory_dictator
      (a₁ := 0) (a₂ := 1)
      (by dsimp [badOptBaseU₁]; exact badOptBaseU₁_finMax.symm)
      (by dsimp [badOptBaseU₂]; exact badOptBaseU₂_finMax.symm) hp
    simp only [coinFlipLottery_expect, badOptBaseU₁, badOptBaseU₂] at hrd
    have hfr := badOptBase_frontier p hp.1
    exact Prod.ext (by linarith) (by linarith)
  have hROSE_ext_mem :
      ((13 / 2 : R), (7 : R)) ∈ feasibleUtilitySet (badOptExtU₁ (R := R)) badOptExtU₂ := by
    have h := mix_dirac_mem_feasibleUtilitySet (badOptExtU₁ (R := R)) badOptExtU₂ 0 1
      (t := 1 / 2) (by norm_num) (by norm_num)
    convert h using 1
    ext <;> dsimp [badOptExtU₁, badOptExtU₂] <;> norm_num
  have hROSE_ext : IsROSEMetaPoint (badOptExtU₁ (R := R)) badOptExtU₂ (13 / 2, 7) := by
    refine ⟨hROSE_ext_mem, 6, 7, by norm_num, by norm_num, fun q hq => ?_, ?_⟩
    · linarith [badOptExt_frontier q hq]
    · rw [badOptExtU₁_finMax, badOptExtU₂_finMax]; norm_num
  have hROSE_ext_uniq :
      ∀ p, IsROSEMetaPoint (badOptExtU₁ (R := R)) badOptExtU₂ p → p = (13 / 2, 7) := by
    intro p hp
    have hrd := roseMeta_dominates_random_theory_dictator
      (a₁ := 0) (a₂ := 1)
      (by dsimp [badOptExtU₁]; exact badOptExtU₁_finMax.symm)
      (by dsimp [badOptExtU₂]; exact badOptExtU₂_finMax.symm) hp
    simp only [coinFlipLottery_expect, badOptExtU₁, badOptExtU₂] at hrd
    have hfr := badOptExt_frontier p hp.1
    exact Prod.ext (by linarith) (by linarith)
  have hNash_base_mem :
      ((22 / 3 : R), (44 / 7 : R)) ∈ feasibleUtilitySet (badOptBaseU₁ (R := R)) badOptBaseU₂ := by
    have h := mix_dirac_mem_feasibleUtilitySet (badOptBaseU₁ (R := R)) badOptBaseU₂ 0 1
      (t := 8 / 21) (by norm_num) (by norm_num)
    convert h using 1
    ext <;> dsimp [badOptBaseU₁, badOptBaseU₂] <;> norm_num
  have hNash_base : IsNashSolution P_base (22 / 3, 44 / 7) := by
    refine ⟨hNash_base_mem,
      ⟨by dsimp [P_base, normativeBargainingProblem]; norm_num,
       by dsimp [P_base, normativeBargainingProblem]; norm_num⟩,
      fun q hq hqIR => ?_⟩
    have hfr := badOptBase_frontier q hq
    have hq1 : (0 : R) ≤ q.1 := hqIR.1
    have hq2 : (0 : R) ≤ q.2 := hqIR.2
    simp only [P_base, normativeBargainingProblem, sub_zero]
    nlinarith [sq_nonneg (6 * q.1 - 7 * q.2)]
  have hNash_base_uniq : ∀ p, IsNashSolution P_base p → p = (22 / 3, 44 / 7) := by
    intro p hp
    exact (nashSolution_unique (feasibleUtilitySet_isConvex2D _ _) hNash_base hp
      (by dsimp [P_base, normativeBargainingProblem]; norm_num)).symm
  have hNash_ext_mem :
      ((22 / 3 : R), (44 / 7 : R)) ∈ feasibleUtilitySet (badOptExtU₁ (R := R)) badOptExtU₂ := by
    have h := mix_dirac_mem_feasibleUtilitySet (badOptExtU₁ (R := R)) badOptExtU₂ 0 1
      (t := 8 / 21) (by norm_num) (by norm_num)
    convert h using 1
    ext <;> dsimp [badOptExtU₁, badOptExtU₂] <;> norm_num
  have hNash_ext : IsNashSolution P_ext (22 / 3, 44 / 7) := by
    refine ⟨hNash_ext_mem,
      ⟨by dsimp [P_ext, normativeBargainingProblem]; norm_num,
       by dsimp [P_ext, normativeBargainingProblem]; norm_num⟩,
      fun q hq hqIR => ?_⟩
    have hfr := badOptExt_frontier q hq
    have hq1 : (0 : R) ≤ q.1 := hqIR.1
    have hq2 : (0 : R) ≤ q.2 := hqIR.2
    simp only [P_ext, normativeBargainingProblem, sub_zero]
    nlinarith [sq_nonneg (6 * q.1 - 7 * q.2)]
  have hNash_ext_uniq : ∀ p, IsNashSolution P_ext p → p = (22 / 3, 44 / 7) := by
    intro p hp
    exact (nashSolution_unique (feasibleUtilitySet_isConvex2D _ _) hNash_ext hp
      (by dsimp [P_ext, normativeBargainingProblem]; norm_num)).symm
  exact ⟨hdom, hbase_agg, hext_agg, ⟨hROSE_base, hROSE_base_uniq⟩,
    ⟨hROSE_ext, hROSE_ext_uniq⟩, ⟨hNash_base, hNash_base_uniq⟩, ⟨hNash_ext, hNash_ext_uniq⟩⟩

/-! ### Witness 2: Nash Is Sensitive to Disagreement Point While ROSE Is Invariant (`d` Anchor) -/

/-- Simplex 3-action menu for Witness 2: theory 1 assigns `(10, 0, 0)`. -/
def simplexU₁ : Fin 3 → R
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

/-- Simplex 3-action menu for Witness 2: theory 2 assigns `(0, 10, 0)`. -/
def simplexU₂ : Fin 3 → R
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 0

private lemma simplexU₁_finMax : finMax (simplexU₁ (R := R)) = 10 := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [simplexU₁]; norm_num
      | ⟨1, _⟩ => dsimp [simplexU₁]; norm_num
      | ⟨2, _⟩ => dsimp [simplexU₁]; norm_num
  · simpa [simplexU₁] using le_finMax (simplexU₁ (R := R)) 0

private lemma simplexU₁_finMin : finMin (simplexU₁ (R := R)) = 0 := by
  apply le_antisymm
  · simpa [simplexU₁] using finMin_le (simplexU₁ (R := R)) 1
  · exact le_finMin_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [simplexU₁]; norm_num
      | ⟨1, _⟩ => dsimp [simplexU₁]; norm_num
      | ⟨2, _⟩ => dsimp [simplexU₁]; norm_num

private lemma simplexU₂_finMax : finMax (simplexU₂ (R := R)) = 10 := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [simplexU₂]; norm_num
      | ⟨1, _⟩ => dsimp [simplexU₂]; norm_num
      | ⟨2, _⟩ => dsimp [simplexU₂]; norm_num
  · simpa [simplexU₂] using le_finMax (simplexU₂ (R := R)) 1

private lemma simplexU₂_finMin : finMin (simplexU₂ (R := R)) = 0 := by
  apply le_antisymm
  · simpa [simplexU₂] using finMin_le (simplexU₂ (R := R)) 0
  · exact le_finMin_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [simplexU₂]; norm_num
      | ⟨1, _⟩ => dsimp [simplexU₂]; norm_num
      | ⟨2, _⟩ => dsimp [simplexU₂]; norm_num

/-- Exact simplex characterization: `feasibleUtilitySet simplexU₁ simplexU₂` is precisely
`{(x, y) | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 10}`. -/
lemma feasibleUtilitySet_simplex_eq :
    feasibleUtilitySet (simplexU₁ (R := R)) simplexU₂ =
      {q : R × R | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 10} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨π, hp⟩
    have hx : x = π.expect simplexU₁ := congrArg Prod.fst hp
    have hy : y = π.expect simplexU₂ := congrArg Prod.snd hp
    have hsum : x + y ≤ 10 := by
      have h := feasibleUtilitySet_linear_bound (u₁ := simplexU₁ (R := R)) (u₂ := simplexU₂)
        (c₁ := 1) (c₂ := 1) (M := 10)
        (fun a => by
          match a with
          | ⟨0, _⟩ => dsimp [simplexU₁, simplexU₂]; norm_num
          | ⟨1, _⟩ => dsimp [simplexU₁, simplexU₂]; norm_num
          | ⟨2, _⟩ => dsimp [simplexU₁, simplexU₂]; norm_num)
        (x, y) ⟨π, hp⟩
      linarith
    have hx0 : 0 ≤ x := by
      rw [hx, ← simplexU₁_finMin]
      exact π.finMin_le_expect simplexU₁
    have hy0 : 0 ≤ y := by
      rw [hy, ← simplexU₂_finMin]
      exact π.finMin_le_expect simplexU₂
    exact ⟨hx0, hy0, hsum⟩
  · rintro ⟨hx0, hy0, hsum⟩
    let π : ProbDist (Fin 3) R :=
      { prob := fun a =>
          match a with
          | ⟨0, _⟩ => x / 10
          | ⟨1, _⟩ => y / 10
          | ⟨2, _⟩ => (10 - x - y) / 10
        nonneg := fun a => by
          match a with
          | ⟨0, _⟩ => exact div_nonneg hx0 (by norm_num)
          | ⟨1, _⟩ => exact div_nonneg hy0 (by norm_num)
          | ⟨2, _⟩ => exact div_nonneg (by linarith) (by norm_num)
        sum_eq_one := by
          rw [Fin.sum_univ_three]
          dsimp only
          ring }
    refine ⟨π, Prod.ext ?_ ?_⟩
    · simp only [ProbDist.expect, Fin.sum_univ_three, π, simplexU₁]
      ring
    · simp only [ProbDist.expect, Fin.sum_univ_three, π, simplexU₂]
      ring

/-- **Separation Witness 2 (`nash_sensitive_to_disagreement_point_while_rose_invariant`)**:
On the convex simplex `S = {(x, y) | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 10}` realized by
`feasibleUtilitySet simplexU₁ simplexU₂` on `Fin 3` with pure actions `(10, 0), (0, 10), (0, 0)`:
1. With disagreement `d₁ = (0, 0)`, the exact utopia is `(10, 10)` and the unique `IsNashSolution`
   is **`(5, 5)`**.
2. Shifting disagreement downward to `d₂ = (-4, 0)` (a worse "counterfactual without AI" for
   theory 1 that still keeps every feasible point individually rational and leaves `IsUtopiaPoint`
   identically `(10, 10)`) shifts the unique `IsNashSolution` to **`(3, 7) ≠ (5, 5)`**.
3. Shifting disagreement upward to `d₃ = (4, 0)` shifts the unique `IsNashSolution` to
   **`(7, 3) ≠ (5, 5)`**.
4. Whereas **ROSE** (`IsROSEMetaPoint` and `IsROSEBargainingPoint Pᵢ.S (10, 10)`) stays uniquely
   and identically **`(5, 5)`** across all three baselines! -/
theorem nash_sensitive_to_disagreement_point_while_rose_invariant :
    let P₁ := normativeBargainingProblem (simplexU₁ (R := R)) simplexU₂ (0, 0)
    let P₂ := normativeBargainingProblem (simplexU₁ (R := R)) simplexU₂ (-4, 0)
    let P₃ := normativeBargainingProblem (simplexU₁ (R := R)) simplexU₂ (4, 0)
    IsUtopiaPoint P₁ (10, 10) ∧
    IsUtopiaPoint P₂ (10, 10) ∧
    (IsNashSolution P₁ (5, 5) ∧ ∀ p, IsNashSolution P₁ p → p = (5, 5)) ∧
    (IsNashSolution P₂ (3, 7) ∧ (∀ p, IsNashSolution P₂ p → p = (3, 7)) ∧
      ((3 : R), (7 : R)) ≠ (5, 5)) ∧
    (IsNashSolution P₃ (7, 3) ∧ (∀ p, IsNashSolution P₃ p → p = (7, 3)) ∧
      ((7 : R), (3 : R)) ≠ (5, 5)) ∧
    (IsROSEMetaPoint (simplexU₁ (R := R)) simplexU₂ (5, 5) ∧
      ∀ p, IsROSEMetaPoint (simplexU₁ (R := R)) simplexU₂ p → p = (5, 5)) ∧
    IsROSEBargainingPoint P₁.S (10, 10) (5, 5) ∧
    IsROSEBargainingPoint P₂.S (10, 10) (5, 5) ∧
    IsROSEBargainingPoint P₃.S (10, 10) (5, 5) := by
  intro P₁ P₂ P₃
  have hS : feasibleUtilitySet (simplexU₁ (R := R)) simplexU₂ =
      {q : R × R | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 10} :=
    feasibleUtilitySet_simplex_eq
  have hU₁ : IsUtopiaPoint P₁ (10, 10) := by
    have h := feasibleUtilitySet_utopia (simplexU₁ (R := R)) simplexU₂ (0, 0)
      (by rw [simplexU₁_finMin]) (by rw [simplexU₂_finMin])
    rwa [simplexU₁_finMax, simplexU₂_finMax] at h
  have hU₂ : IsUtopiaPoint P₂ (10, 10) := by
    have h := feasibleUtilitySet_utopia (simplexU₁ (R := R)) simplexU₂ (-4, 0)
      (by rw [simplexU₁_finMin]; norm_num) (by rw [simplexU₂_finMin])
    rwa [simplexU₁_finMax, simplexU₂_finMax] at h
  have h55_mem : ((5 : R), (5 : R)) ∈ feasibleUtilitySet (simplexU₁ (R := R)) simplexU₂ := by
    rw [hS]; norm_num
  have h37_mem : ((3 : R), (7 : R)) ∈ feasibleUtilitySet (simplexU₁ (R := R)) simplexU₂ := by
    rw [hS]; norm_num
  have h73_mem : ((7 : R), (3 : R)) ∈ feasibleUtilitySet (simplexU₁ (R := R)) simplexU₂ := by
    rw [hS]; norm_num
  have hN₁ : IsNashSolution P₁ (5, 5) := by
    refine ⟨h55_mem,
      ⟨by dsimp [P₁, normativeBargainingProblem]; norm_num,
       by dsimp [P₁, normativeBargainingProblem]; norm_num⟩,
      fun q hq _ => ?_⟩
    dsimp only [P₁, normativeBargainingProblem] at hq
    rw [hS] at hq
    rcases hq with ⟨hq1, hq2, hsum⟩
    dsimp [P₁, normativeBargainingProblem]
    nlinarith [sq_nonneg (q.1 - q.2)]
  have hN₁_uniq : ∀ p, IsNashSolution P₁ p → p = (5, 5) := fun p hp =>
    (nashSolution_unique (feasibleUtilitySet_isConvex2D _ _) hN₁ hp
      (by dsimp [P₁, normativeBargainingProblem]; norm_num)).symm
  have hN₂ : IsNashSolution P₂ (3, 7) := by
    refine ⟨h37_mem,
      ⟨by dsimp [P₂, normativeBargainingProblem]; norm_num,
       by dsimp [P₂, normativeBargainingProblem]; norm_num⟩,
      fun q hq _ => ?_⟩
    dsimp only [P₂, normativeBargainingProblem] at hq
    rw [hS] at hq
    rcases hq with ⟨hq1, hq2, hsum⟩
    dsimp [P₂, normativeBargainingProblem]
    nlinarith [sq_nonneg ((q.1 + 4) - q.2)]
  have hN₂_uniq : ∀ p, IsNashSolution P₂ p → p = (3, 7) := fun p hp =>
    (nashSolution_unique (feasibleUtilitySet_isConvex2D _ _) hN₂ hp
      (by dsimp [P₂, normativeBargainingProblem]; norm_num)).symm
  have hN₃ : IsNashSolution P₃ (7, 3) := by
    refine ⟨h73_mem,
      ⟨by dsimp [P₃, normativeBargainingProblem]; norm_num,
       by dsimp [P₃, normativeBargainingProblem]; norm_num⟩,
      fun q hq hqIR => ?_⟩
    dsimp only [P₃, normativeBargainingProblem] at hq
    rw [hS] at hq
    rcases hq with ⟨_, hq2, hsum⟩
    have hq1 : (4 : R) ≤ q.1 := hqIR.1
    dsimp [P₃, normativeBargainingProblem]
    nlinarith [sq_nonneg ((q.1 - 4) - q.2)]
  have hN₃_uniq : ∀ p, IsNashSolution P₃ p → p = (7, 3) := fun p hp =>
    (nashSolution_unique (feasibleUtilitySet_isConvex2D _ _) hN₃ hp
      (by dsimp [P₃, normativeBargainingProblem]; norm_num)).symm
  have hROSE : IsROSEMetaPoint (simplexU₁ (R := R)) simplexU₂ (5, 5) := by
    refine ⟨h55_mem, 1, 1, by norm_num, by norm_num, fun q hq => ?_, ?_⟩
    · rw [hS] at hq; linarith [hq.2.2]
    · rw [simplexU₁_finMax, simplexU₂_finMax]
  have hROSE_uniq : ∀ p, IsROSEMetaPoint (simplexU₁ (R := R)) simplexU₂ p → p = (5, 5) := by
    intro p hp
    have hrd := roseMeta_dominates_random_theory_dictator
      (a₁ := 0) (a₂ := 1)
      (by dsimp [simplexU₁]; exact simplexU₁_finMax.symm)
      (by dsimp [simplexU₂]; exact simplexU₂_finMax.symm) hp
    simp only [coinFlipLottery_expect, simplexU₁, simplexU₂] at hrd
    have hpS := hp.1
    rw [hS] at hpS
    exact Prod.ext (by linarith [hpS.2.2]) (by linarith [hpS.2.2])
  have hROSE_10 :
      IsROSEBargainingPoint (feasibleUtilitySet (simplexU₁ (R := R)) simplexU₂) (10, 10) (5, 5) :=
    by rwa [IsROSEMetaPoint, simplexU₁_finMax, simplexU₂_finMax] at hROSE
  refine ⟨hU₁, hU₂, ⟨hN₁, hN₁_uniq⟩, ⟨hN₂, hN₂_uniq, by norm_num⟩,
    ⟨hN₃, hN₃_uniq, by norm_num⟩, ⟨hROSE, hROSE_uniq⟩, hROSE_10, hROSE_10, hROSE_10⟩

/-! ### Witness 3: ROSE Is Sensitive to an Extreme Unilateral Utopia Corner (`finMax` Anchor) -/

/-- Base 3-action menu for Witness 3: theory 1 assigns `(0, 10, 4)` (pure outcomes
`(0, 0), (10, 4), (4, 10)`). -/
def utopiaBaseU₁ : Fin 3 → R
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 4

/-- Base 3-action menu for Witness 3: theory 2 assigns `(0, 4, 10)`. -/
def utopiaBaseU₂ : Fin 3 → R
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 10

/-- Extended 4-action menu for Witness 3: adds an extreme unilateral corner `3 ↦ (12, 0)` that
raises theory 1's utopia from `10` to `12` without dominating `(7, 7)`. -/
def utopiaExtU₁ : Fin 4 → R
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 12

/-- Extended 4-action menu for Witness 3: theory 2 assigns `0` to the extreme corner `3`. -/
def utopiaExtU₂ : Fin 4 → R
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 0

private lemma utopiaBaseU₁_finMax : finMax (utopiaBaseU₁ (R := R)) = 10 := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [utopiaBaseU₁]; norm_num
      | ⟨1, _⟩ => dsimp [utopiaBaseU₁]; norm_num
      | ⟨2, _⟩ => dsimp [utopiaBaseU₁]; norm_num
  · simpa [utopiaBaseU₁] using le_finMax (utopiaBaseU₁ (R := R)) 1

private lemma utopiaBaseU₂_finMax : finMax (utopiaBaseU₂ (R := R)) = 10 := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [utopiaBaseU₂]; norm_num
      | ⟨1, _⟩ => dsimp [utopiaBaseU₂]; norm_num
      | ⟨2, _⟩ => dsimp [utopiaBaseU₂]; norm_num
  · simpa [utopiaBaseU₂] using le_finMax (utopiaBaseU₂ (R := R)) 2

private lemma utopiaExtU₁_finMax : finMax (utopiaExtU₁ (R := R)) = 12 := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [utopiaExtU₁]; norm_num
      | ⟨1, _⟩ => dsimp [utopiaExtU₁]; norm_num
      | ⟨2, _⟩ => dsimp [utopiaExtU₁]; norm_num
      | ⟨3, _⟩ => dsimp [utopiaExtU₁]; norm_num
  · simpa [utopiaExtU₁] using le_finMax (utopiaExtU₁ (R := R)) 3

private lemma utopiaExtU₂_finMax : finMax (utopiaExtU₂ (R := R)) = 10 := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [utopiaExtU₂]; norm_num
      | ⟨1, _⟩ => dsimp [utopiaExtU₂]; norm_num
      | ⟨2, _⟩ => dsimp [utopiaExtU₂]; norm_num
      | ⟨3, _⟩ => dsimp [utopiaExtU₂]; norm_num
  · simpa [utopiaExtU₂] using le_finMax (utopiaExtU₂ (R := R)) 2

private lemma utopiaBase_sum_le :
    ∀ q ∈ feasibleUtilitySet (utopiaBaseU₁ (R := R)) utopiaBaseU₂, q.1 + q.2 ≤ 14 := by
  intro q hq
  have h := feasibleUtilitySet_linear_bound (u₁ := utopiaBaseU₁ (R := R)) (u₂ := utopiaBaseU₂)
    (c₁ := 1) (c₂ := 1) (M := 14)
    (fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [utopiaBaseU₁, utopiaBaseU₂]; norm_num
      | ⟨1, _⟩ => dsimp [utopiaBaseU₁, utopiaBaseU₂]; norm_num
      | ⟨2, _⟩ => dsimp [utopiaBaseU₁, utopiaBaseU₂]; norm_num) q hq
  linarith

private lemma utopiaExt_sum_le :
    ∀ q ∈ feasibleUtilitySet (utopiaExtU₁ (R := R)) utopiaExtU₂, q.1 + q.2 ≤ 14 := by
  intro q hq
  have h := feasibleUtilitySet_linear_bound (u₁ := utopiaExtU₁ (R := R)) (u₂ := utopiaExtU₂)
    (c₁ := 1) (c₂ := 1) (M := 14)
    (fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [utopiaExtU₁, utopiaExtU₂]; norm_num
      | ⟨1, _⟩ => dsimp [utopiaExtU₁, utopiaExtU₂]; norm_num
      | ⟨2, _⟩ => dsimp [utopiaExtU₁, utopiaExtU₂]; norm_num
      | ⟨3, _⟩ => dsimp [utopiaExtU₁, utopiaExtU₂]; norm_num) q hq
  linarith

private lemma utopiaExt_facet2_le :
    ∀ q ∈ feasibleUtilitySet (utopiaExtU₁ (R := R)) utopiaExtU₂, 2 * q.1 + q.2 ≤ 24 := by
  intro q hq
  have h := feasibleUtilitySet_linear_bound (u₁ := utopiaExtU₁ (R := R)) (u₂ := utopiaExtU₂)
    (c₁ := 2) (c₂ := 1) (M := 24)
    (fun a => by
      match a with
      | ⟨0, _⟩ => dsimp [utopiaExtU₁, utopiaExtU₂]; norm_num
      | ⟨1, _⟩ => dsimp [utopiaExtU₁, utopiaExtU₂]; norm_num
      | ⟨2, _⟩ => dsimp [utopiaExtU₁, utopiaExtU₂]; norm_num
      | ⟨3, _⟩ => dsimp [utopiaExtU₁, utopiaExtU₂]; norm_num) q hq
  linarith

/-- **Separation Witness 3 (`rose_sensitive_to_utopia_corner`)**:
Honest limitation of ROSE bargaining: on `S₁ = conv{(0, 0), (10, 4), (4, 10)}` (utopia `(10, 10)`),
`(7, 7)` is the **unique** ROSE meta-aggregation point (and unique Nash solution at `(0, 0)`).
Adding a single extreme unilateral corner `(12, 0)` to form
`S₂ = conv{(0, 0), (10, 4), (4, 10), (12, 0)}` (utopia `(12, 10)`):
1. Leaves `(7, 7)` **strongly Pareto optimal** in `S₂`.
2. Leaves the unique **Nash** solution at `d = (0, 0)` completely unchanged at **`(7, 7)`**.
3. Yet **`(7, 7)` is NO LONGER a ROSE point of `S₂`**: the unique ROSE point shifts strictly
   toward theory 1 along the Pareto edge to **`(8, 6) ≠ (7, 7)`**! -/
theorem rose_sensitive_to_utopia_corner :
    let P₁ := normativeBargainingProblem (utopiaBaseU₁ (R := R)) utopiaBaseU₂ (0, 0)
    let P₂ := normativeBargainingProblem (utopiaExtU₁ (R := R)) utopiaExtU₂ (0, 0)
    (finMax (utopiaBaseU₁ (R := R)) = 10 ∧ finMax (utopiaBaseU₂ (R := R)) = 10) ∧
    (finMax (utopiaExtU₁ (R := R)) = 12 ∧ finMax (utopiaExtU₂ (R := R)) = 10) ∧
    (IsROSEMetaPoint (utopiaBaseU₁ (R := R)) utopiaBaseU₂ (7, 7) ∧
      ∀ p, IsROSEMetaPoint (utopiaBaseU₁ (R := R)) utopiaBaseU₂ p → p = (7, 7)) ∧
    IsParetoOptimal P₂.S (7, 7) ∧
    (IsNashSolution P₁ (7, 7) ∧ ∀ p, IsNashSolution P₁ p → p = (7, 7)) ∧
    (IsNashSolution P₂ (7, 7) ∧ ∀ p, IsNashSolution P₂ p → p = (7, 7)) ∧
    ¬ IsROSEMetaPoint (utopiaExtU₁ (R := R)) utopiaExtU₂ (7, 7) ∧
    (IsROSEMetaPoint (utopiaExtU₁ (R := R)) utopiaExtU₂ (8, 6) ∧
      (∀ p, IsROSEMetaPoint (utopiaExtU₁ (R := R)) utopiaExtU₂ p → p = (8, 6)) ∧
      ((8 : R), (6 : R)) ≠ (7, 7)) := by
  intro P₁ P₂
  have h77_base : ((7 : R), (7 : R)) ∈ feasibleUtilitySet (utopiaBaseU₁ (R := R)) utopiaBaseU₂ := by
    have h := mix_dirac_mem_feasibleUtilitySet (utopiaBaseU₁ (R := R)) utopiaBaseU₂ 1 2
      (t := 1 / 2) (by norm_num) (by norm_num)
    convert h using 1
    ext <;> dsimp [utopiaBaseU₁, utopiaBaseU₂] <;> norm_num
  have h77_ext : ((7 : R), (7 : R)) ∈ feasibleUtilitySet (utopiaExtU₁ (R := R)) utopiaExtU₂ := by
    have h := mix_dirac_mem_feasibleUtilitySet (utopiaExtU₁ (R := R)) utopiaExtU₂ 1 2
      (t := 1 / 2) (by norm_num) (by norm_num)
    convert h using 1
    ext <;> dsimp [utopiaExtU₁, utopiaExtU₂] <;> norm_num
  have h86_ext : ((8 : R), (6 : R)) ∈ feasibleUtilitySet (utopiaExtU₁ (R := R)) utopiaExtU₂ := by
    have h := mix_dirac_mem_feasibleUtilitySet (utopiaExtU₁ (R := R)) utopiaExtU₂ 1 2
      (t := 1 / 3) (by norm_num) (by norm_num)
    convert h using 1
    ext <;> dsimp [utopiaExtU₁, utopiaExtU₂] <;> norm_num
  have hROSE_base : IsROSEMetaPoint (utopiaBaseU₁ (R := R)) utopiaBaseU₂ (7, 7) := by
    refine ⟨h77_base, 1, 1, by norm_num, by norm_num, fun q hq => ?_, ?_⟩
    · linarith [utopiaBase_sum_le q hq]
    · rw [utopiaBaseU₁_finMax, utopiaBaseU₂_finMax]
  have hROSE_base_uniq :
      ∀ p, IsROSEMetaPoint (utopiaBaseU₁ (R := R)) utopiaBaseU₂ p → p = (7, 7) := by
    intro p hp
    have hrd := roseMeta_dominates_random_theory_dictator
      (a₁ := 1) (a₂ := 2)
      (by dsimp [utopiaBaseU₁]; exact utopiaBaseU₁_finMax.symm)
      (by dsimp [utopiaBaseU₂]; exact utopiaBaseU₂_finMax.symm) hp
    simp only [coinFlipLottery_expect, utopiaBaseU₁, utopiaBaseU₂] at hrd
    have hsum := utopiaBase_sum_le p hp.1
    exact Prod.ext (by linarith) (by linarith)
  have hPareto_77 : IsParetoOptimal P₂.S (7, 7) := by
    refine ⟨h77_ext, fun q hq hq1 hq2 => ?_⟩
    have hsum := utopiaExt_sum_le q hq
    exact Prod.ext (by linarith) (by linarith)
  have hNash_base : IsNashSolution P₁ (7, 7) := by
    refine ⟨h77_base,
      ⟨by dsimp [P₁, normativeBargainingProblem]; norm_num,
       by dsimp [P₁, normativeBargainingProblem]; norm_num⟩,
      fun q hq hqIR => ?_⟩
    have hsum := utopiaBase_sum_le q hq
    have hq1 : (0 : R) ≤ q.1 := hqIR.1
    have hq2 : (0 : R) ≤ q.2 := hqIR.2
    dsimp [P₁, normativeBargainingProblem]
    nlinarith [sq_nonneg (q.1 - q.2)]
  have hNash_base_uniq : ∀ p, IsNashSolution P₁ p → p = (7, 7) := fun p hp =>
    (nashSolution_unique (feasibleUtilitySet_isConvex2D _ _) hNash_base hp
      (by dsimp [P₁, normativeBargainingProblem]; norm_num)).symm
  have hNash_ext : IsNashSolution P₂ (7, 7) := by
    refine ⟨h77_ext,
      ⟨by dsimp [P₂, normativeBargainingProblem]; norm_num,
       by dsimp [P₂, normativeBargainingProblem]; norm_num⟩,
      fun q hq hqIR => ?_⟩
    have hsum := utopiaExt_sum_le q hq
    have hq1 : (0 : R) ≤ q.1 := hqIR.1
    have hq2 : (0 : R) ≤ q.2 := hqIR.2
    dsimp [P₂, normativeBargainingProblem]
    nlinarith [sq_nonneg (q.1 - q.2)]
  have hNash_ext_uniq : ∀ p, IsNashSolution P₂ p → p = (7, 7) := fun p hp =>
    (nashSolution_unique (feasibleUtilitySet_isConvex2D _ _) hNash_ext hp
      (by dsimp [P₂, normativeBargainingProblem]; norm_num)).symm
  have hROSE_ext : IsROSEMetaPoint (utopiaExtU₁ (R := R)) utopiaExtU₂ (8, 6) := by
    refine ⟨h86_ext, 1, 1, by norm_num, by norm_num, fun q hq => ?_, ?_⟩
    · linarith [utopiaExt_sum_le q hq]
    · rw [utopiaExtU₁_finMax, utopiaExtU₂_finMax]; norm_num
  have hROSE_ext_uniq :
      ∀ p, IsROSEMetaPoint (utopiaExtU₁ (R := R)) utopiaExtU₂ p → p = (8, 6) := by
    rintro ⟨x, y⟩ ⟨hpS, a₁, a₂, ha₁, ha₂, hsup, hdist⟩
    rw [utopiaExtU₁_finMax, utopiaExtU₂_finMax] at hdist
    have hsum : x + y ≤ 14 := utopiaExt_sum_le (x, y) hpS
    have hfac : 2 * x + y ≤ 24 := utopiaExt_facet2_le (x, y) hpS
    have hleU := feasibleUtilitySet_le_utopia (utopiaExtU₁ (R := R)) utopiaExtU₂ (x, y) hpS
    rw [utopiaExtU₁_finMax, utopiaExtU₂_finMax] at hleU
    have hx12 : x ≤ 12 := hleU.1
    have hy10 : y ≤ 10 := hleU.2
    have h410 : ((4 : R), (10 : R)) ∈ feasibleUtilitySet (utopiaExtU₁ (R := R)) utopiaExtU₂ := by
      simpa [utopiaExtU₁, utopiaExtU₂] using
        dirac_mem_feasibleUtilitySet (utopiaExtU₁ (R := R)) utopiaExtU₂ 2
    have h104 : ((10 : R), (4 : R)) ∈ feasibleUtilitySet (utopiaExtU₁ (R := R)) utopiaExtU₂ := by
      simpa [utopiaExtU₁, utopiaExtU₂] using
        dirac_mem_feasibleUtilitySet (utopiaExtU₁ (R := R)) utopiaExtU₂ 1
    have h120 : ((12 : R), (0 : R)) ∈ feasibleUtilitySet (utopiaExtU₁ (R := R)) utopiaExtU₂ := by
      simpa [utopiaExtU₁, utopiaExtU₂] using
        dirac_mem_feasibleUtilitySet (utopiaExtU₁ (R := R)) utopiaExtU₂ 3
    have hs410 : a₁ * 4 + a₂ * 10 ≤ a₁ * x + a₂ * y := hsup (4, 10) h410
    have hs104 : a₁ * 10 + a₂ * 4 ≤ a₁ * x + a₂ * y := hsup (10, 4) h104
    have hs120 : a₁ * 12 + a₂ * 0 ≤ a₁ * x + a₂ * y := hsup (12, 0) h120
    have ha_eq : a₁ = a₂ := by
      rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
      · exfalso
        have hdecomp : a₁ * x + a₂ * y = a₁ * (x + y) + (a₂ - a₁) * y := by ring
        have h1 : a₁ * (x + y) ≤ a₁ * 14 := mul_le_mul_of_nonneg_left hsum ha₁.le
        have h2 : (a₂ - a₁) * y ≤ (a₂ - a₁) * 10 :=
          mul_le_mul_of_nonneg_left hy10 (sub_nonneg.mpr hlt.le)
        have hy_eq : (a₂ - a₁) * (10 - y) = 0 := by linarith
        have hy10' : y = 10 :=
          (sub_eq_zero.mp ((mul_eq_zero.mp hy_eq).resolve_left (sub_pos.mpr hlt).ne')).symm
        have hx12' : x = 12 := by
          rw [hy10'] at hdist
          have h0 : a₁ * (12 - x) = 0 := by linarith
          exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ha₁.ne')).symm
        linarith
      · exact heq
      · exfalso
        rcases le_or_gt a₁ (2 * a₂) with hle2 | hgt2
        · have hdecomp : a₁ * x + a₂ * y =
              (2 * a₂ - a₁) * (x + y) + (a₁ - a₂) * (2 * x + y) := by ring
          have h1 : (2 * a₂ - a₁) * (x + y) ≤ (2 * a₂ - a₁) * 14 :=
            mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hle2)
          have h2 : (a₁ - a₂) * (2 * x + y) ≤ (a₁ - a₂) * 24 :=
            mul_le_mul_of_nonneg_left hfac (sub_nonneg.mpr hgt.le)
          have hfac_zero : (a₁ - a₂) * (24 - (2 * x + y)) = 0 := by linarith
          have hfac_eq : 2 * x + y = 24 :=
            (sub_eq_zero.mp ((mul_eq_zero.mp hfac_zero).resolve_left (sub_pos.mpr hgt).ne')).symm
          have hbound : a₂ * (10 - y) ≤ 2 * a₂ * (12 - x) := by
            rw [← hdist]
            exact mul_le_mul_of_nonneg_right hle2 (sub_nonneg.mpr hx12)
          have hbound' : 10 - y ≤ 2 * (12 - x) :=
            le_of_mul_le_mul_left (by linarith : a₂ * (10 - y) ≤ a₂ * (2 * (12 - x))) ha₂
          linarith
        · have hdecomp : a₁ * x + a₂ * y = a₂ * (2 * x + y) + (a₁ - 2 * a₂) * x := by ring
          have h1 : a₂ * (2 * x + y) ≤ a₂ * 24 := mul_le_mul_of_nonneg_left hfac ha₂.le
          have h2 : (a₁ - 2 * a₂) * x ≤ (a₁ - 2 * a₂) * 12 :=
            mul_le_mul_of_nonneg_left hx12 (sub_nonneg.mpr hgt2.le)
          have hx_zero : (a₁ - 2 * a₂) * (12 - x) = 0 := by linarith
          have hx12' : x = 12 :=
            (sub_eq_zero.mp ((mul_eq_zero.mp hx_zero).resolve_left (sub_pos.mpr hgt2).ne')).symm
          have hy10' : y = 10 := by
            rw [hx12'] at hdist
            have h0 : a₂ * (10 - y) = 0 := by linarith
            exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ha₂.ne')).symm
          linarith
    subst ha_eq
    have hdiff : 12 - x = 10 - y := mul_left_cancel₀ ha₁.ne' hdist
    have hsum_ge : 14 ≤ x + y :=
      le_of_mul_le_mul_left (by linarith : a₁ * 14 ≤ a₁ * (x + y)) ha₁
    exact Prod.ext (by linarith) (by linarith)
  have hnot_77 : ¬ IsROSEMetaPoint (utopiaExtU₁ (R := R)) utopiaExtU₂ (7, 7) := by
    intro h
    have heq := hROSE_ext_uniq (7, 7) h
    have hx : (7 : R) = 8 := congrArg Prod.fst heq
    norm_num at hx
  refine ⟨⟨utopiaBaseU₁_finMax, utopiaBaseU₂_finMax⟩,
    ⟨utopiaExtU₁_finMax, utopiaExtU₂_finMax⟩,
    ⟨hROSE_base, hROSE_base_uniq⟩,
    hPareto_77,
    ⟨hNash_base, hNash_base_uniq⟩,
    ⟨hNash_ext, hNash_ext_uniq⟩,
    hnot_77,
    ⟨hROSE_ext, hROSE_ext_uniq, by norm_num⟩⟩

end SeparationWitnesses

end Rati.Bridge.NormativeBargaining
