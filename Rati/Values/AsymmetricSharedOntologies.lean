/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.QuantitativeSplitting
import Rati.Values.StochasticReflectiveEquilibria

/-!
# Partially Shared & Asymmetric Ontologies and Non-Adversarial Multi-Intelligence Cooperation

Formalizes Track B of `docs/threads/VALUES_REFLECTION_AND_BOUNDED_AGENCY.md`: what happens when
agents of **different conceptual resolution / intelligence** (`ψ_i` vs. shared language `φ_S`, or
Human coarse `φ` vs. AI fine `ψ`) interact, cooperate, delegate, teach concepts, or form coalitions
inside a common underlying world `Ω`.

All core theory (§§1, 2, 3a, 4) is **100% `ℝ`-free** over arbitrary linearly ordered fields `R`
(and exact rationals `ℚ` where bridging to `BoundedReflectiveValues`);
§3b bridges directly into `QuantitativeSplitting`'s `Condensation.Law` Dirichlet crack energy over
`ℝ` to prove the endogenous concept-splitting trigger vs. infinite deductive compute.

## Core Results

1. **§1 Partially Shared Ontology Lattices, Cautious Contract Sufficiency & Non-Refining
   Re-Carvings (`Type*` / Ordered Field `R`):**
   * `PartiallySharedOntology`: agents `i : I` with private refinements `ψ i : Ω → Z i` over a
     shared contract language `φ_S : Ω → Z_S` (`∀ i, Function.FactorsThrough φ_S (ψ i)`), plus
     conceptual join `joinMap ψ`.
   * `fiberDiam` & `cautiousBest`: exact pointwise intra-fiber crack diameter and cautious
     `φ`-measurable optimal payoff (`fiberDiam_nonneg`, `fiberDiam_le_of_refines`,
     `fiberDiam_eq_zero_iff_faithful`).
   * **`partiallyShared_cone_sandwich`**: canonical cone & cautious-value lattice sandwich
     `{u} ⊆ fiberBox (joinMap ψ) u ⊆ fiberBox (ψ i) u ⊆ fiberBox φ_S u` and
     `cautiousBest φ_S u ≤ cautiousBest (ψ i) u ≤ cautiousBest (joinMap ψ) u ≤ finMax u`.
   * **`fiberBox_eq_of_refines_iff`**: exact `↔` characterization of when a private distinction
     strictly narrows the shared cone (`fiberBox ψ u = fiberBox φ_S u` iff every fiber preserves
     both `fiberMin` and `fiberMax`).
   * **`cautious_shared_contract_regret_le_diam`** &
     **`cautious_vs_proxy_regret_exact_factor_two_separation`**: cautious maximin over a shared
     contract vocabulary `φ_S` achieves exact regret **`≤ Δ`** (half the `2 * Δ` bound of
     arbitrary coarse proxies in `ontology_mismatch_regret_le`!) whenever `fiberDiam φ_S u ≤ Δ`,
     and `Fin 4` proves honest conditional-expectation proxies `r_c ∈ [fiberMin, fiberMax]` hit
     exact regret `2 * Δ` while cautious maximin hits exact `1 * Δ`!
   * **`nonRefining_recarving_compatible_iff_no_neg_cycle`** &
     **`nonRefining_join_shrinks_both_cones`**: extends comparative `DiffBounds` beyond monotone
     refinements to **incomparable (non-refining) ontology re-carvings** `(φ₁, φ₂)` via their common
     join `Z₁ × Z₂` and our Bellman-Ford theorem, proving exact compatibility iff
     `HasNoNegCycle (recarveCap C₁ C₂)`.
   * `DiffBounds.Retains` says old judgments are still *permitted*; `DiffBounds.Binds` says old
     commitments still *constrain* new judgments, on the weighted average `fiberAvg` over each old
     concept (`binds_iff` reduces it to pairs). The certificates below ask for both.
   * **`nonRefining_recarveCert_guarantees`**: a `NonRefiningRecarveCert` transfers old judgments to
     the new ontology within `δ_merge + ε₁` at every world, and new judgments back within `ε_b`.
     `NonRefiningRecarveCert.of_overlap` checks it on `C₁` and `C₂` alone, and
     `nonRefining_recarveCert_crossCutting` is a nontrivial example with every tolerance zero.

2. **§2 Asymmetric Ontology Lag, Intra-Fiber Extraction & The Safe Intelligence Amplification
   Phase Boundary (Ordered Field `R`):**
   * **`intraFiber_extraction_exact_cap`**: any unconstrained fine agent inside a coarse fiber
     `φ⁻¹(z)` extracts at most `fiberDiam φ u_H`, and indifferent/adversarial optimization inside
     a cracked fiber attains 100% of `fiberDiam φ u_H`.
   * **`safe_intelligence_amplification_threshold`**,
     **`stochastic_safe_intelligence_amplification`**,
     **`cone_safe_intelligence_amplification`**, & **`safe_amplification_two_delta_sharp`**:
     deterministic cautious, general stochastic/policy-class (`ProbDist Ω R` with `η`-approximate
     optimization), and unresolved-cone (`U_H, U_A` at Hausdorff distance `≤ δ`) characterizations
     of non-adversarial Human–AI cooperation — proving strict welfare amplification whenever
     `2 * δ + η < optGain`, monotone scaling under finer AI ontologies, and exact sharpness of
     the `2 * δ` constant!
   * **`coarse_check_certifies_iff`**: `IsCertifiedConeDelegation U_H η` bounds by `η` the loss of a
     delegated move relative to the outcome the human already has, under every completion of the
     unresolved cone `U_H`. Checking only that the coarse concept was kept certifies this exactly
     when every completion has crack diameter at most `η`. Zero loss is unanimous improvement
     (`certifiedConeDelegation_zero_iff`), and losses of successive delegations add
     (`certified_cone_delegation_guarantees`).
   * **`capability_amplification_vs_goodhart_inversion_separation`**: sharp general-field `Fin 4`
     phase-boundary witness parameterized by arbitrary `G > 0, F > 0`: cautious `φ`-autonomy and a
     coarse AI (`ψ₁ = φ`) both stay at `0`; refining the AI to `ψ₂ = id` **strictly amplifies
     human welfare `0 → +G`** when `F < 2 * G`, yet triggers **Goodhart capability inversion
     `0 → -G`** when `2 * G < F` (making the AI smarter strictly hurts the human!).

3. **§3 Auditable Concept-Splitting Certificates & The Endogenous Splitting Trigger (`R`/`ℚ`/`ℝ`):**
   * `ConceptSplitCertificate`, **`conceptSplitCertificate_guarantees`**, &
     **`conceptSplitCertificate_chain`**: single-step and `T`-round multi-step sequential
     certificates guaranteeing monotone cone narrowing & `cautiousBest` improvement, two-way
     comparative commitments (old judgments stay permitted, old commitments stay binding) with
     additive tolerance `∑_{k < T} ε_k`, and exact zero bystander weight-share distortion.
   * **`conceptSplitCertificate_keeps_rankings`**: settled rankings survive a certified split.
     `conceptSplitCertificate_rejects_loosening` shows that erasing commitments forces a tolerance
     in proportion, and `conceptSplitCertificate_admits_new_distinction` gives a zero-tolerance
     split that opens a genuinely new distinction.
   * **`certified_split_anti_steering_bound`** & **`certified_split_online_stoch_anti_steering`**
     (`ℚ`-exact): after a certified split, values elicited on the new concepts still honour the
     original commitments. The error is the certificate's tolerance plus Track A's elicitation
     error, for anchored performative equilibria and, with probability `1 - δ`, for online yes/no
   answers. * **`endogenous_split_trigger_vs_logical_compute`** (Unifying Synthesis with
     `QuantitativeSplitting`): even an infinitely smart logical inductor inside coarse ontology `z`
     hits the hard MSE floor `energy (μ.flow z) u / 2`; refining `z → z'` drops that irreducible
     floor by `E[(E[u | z'] - E[u | z])^2]`, strictly beating infinite additional in-ontology
     compute **iff** the split changes conditional expectations on some state!

4. **§4 Multi-Agent Strategic Dark Side & Anti-Gerrymandering (`R`):**
   * **`shared_ontology_hirshleifer_destroys_surplus`**: exact dual of
     `concept_split_unlocks_bargaining_surplus` — under a coarse veil-of-ignorance ontology, mutual
     insurance `(2*S, 2*S)` strictly Pareto-dominates autarky `((3/2)*S, (3/2)*S)` for both
     players, whereas refining the shared concept breaks individual rationality in EVERY fine state
     and collapses welfare strictly back down to `((3/2)*S, (3/2)*S)`.
   * **`general_nPlayer_coalitional_refinement_bounds`** &
     **`nonPredatory_refinement_preserves_bystander_core`**: general `n`-player bounds on
     selective private refinement by coalition `S` (exact `alphaMaximin` jump cap `∑_{j ∈ T} Δ j`,
     frozen bystander outside options, exact bystander core-squeeze inequality, and heterogeneous
     `cautiousRoseVal` distortion cap `2^n * ∑_{j ∈ S} Δ j`), plus constitutional
     anti-gerrymandering proving non-predatory refinements upgrade every pre-refinement `α`-core
     deal with zero bystander loss!
   * **`threePlayer_coalitional_concept_gerrymandering`**: concrete `n = 3` witness where
     coalition `{1, 2}`'s private refinement jumps `cautiousAlphaMaximin` `0 → 5`, blocks
     `(2, 2, 2)`, caps Player `0` at `≤ 1 < 2`, drops `cautiousRoseVal` `2 → 4 / 3`, and ejects
     `cautiousRoseVal` from the cautious `α`-core!
-/

namespace Rati.Values

open scoped BigOperators
open Rati.Learning Rati.Math Rati.Bargaining Rati.Irrationality
open Rati.Condensation Rati.Condensation.Law
open Rati.LogicalInduction Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.BanditDefensiveLI
open Rati.LogicalInduction.ContextualBanditLI Rati.LogicalInduction.BanditOmniprediction
open Rati.LogicalInduction.Omniprediction Rati.LogicalInduction.AdaptiveBanditOmniprediction
open Rati.LogicalInduction.PerformativeOmniprediction

/-! ## §1. Partially Shared Ontology Lattices, Contract Sufficiency & Non-Refining Re-Carvings -/

section PartiallySharedOntologies

/-- A **partially shared ontology** over underlying world space `Ω` for agents `I`:
all agents share a common communication/contract language `φ_S : Ω → Z_S`, while each agent `i`
possesses private conceptual distinctions `ψ i : Ω → Z i` refining `φ_S`. -/
structure PartiallySharedOntology (I Ω Z_S : Type*) (Z : I → Type*) where
  φ_S : Ω → Z_S
  ψ : (i : I) → Ω → Z i
  factors : ∀ i : I, Function.FactorsThrough φ_S (ψ i)

/-- The **conceptual join** `⋁_i ψ i : Ω → ((i : I) → Z i)` combining all agents' private
conceptual distinctions. -/
def joinMap {I Ω : Type*} {Z : I → Type*} (ψ : (i : I) → Ω → Z i) (ω : Ω) : (i : I) → Z i :=
  fun i => ψ i ω

theorem factorsThrough_joinMap {I Ω : Type*} {Z : I → Type*}
    (ψ : (i : I) → Ω → Z i) (i : I) :
    Function.FactorsThrough (ψ i) (joinMap ψ) :=
  fun _ _ h => congrFun h i

variable {Ω C C' R : Type*}

section FiberOrderGeometry

variable [Fintype Ω] [LinearOrder R]

/-- Best guaranteed payoff achievable by a **cautious `φ`-measurable agent**: choosing the coarse
concept `φ ω` with the highest worst-case intra-fiber payoff `fiberMin φ u ω`. -/
def cautiousBest [Nonempty Ω] [DecidableEq C] (φ : Ω → C) (u : Ω → R) : R :=
  finMax (fun ω : Ω => fiberMin φ u ω)

lemma fiberMin_le_self [DecidableEq C] (φ : Ω → C) (u : Ω → R) (ω : Ω) :
    fiberMin φ u ω ≤ u ω :=
  Finset.inf'_le u (mem_fiber_self φ ω)

lemma self_le_fiberMax [DecidableEq C] (φ : Ω → C) (u : Ω → R) (ω : Ω) :
    u ω ≤ fiberMax φ u ω :=
  Finset.le_sup' u (mem_fiber_self φ ω)

lemma fiberMin_le_of_eq [DecidableEq C] (φ : Ω → C) (u : Ω → R) {ω₁ ω₂ : Ω}
    (h : φ ω₁ = φ ω₂) : fiberMin φ u ω₁ ≤ u ω₂ :=
  Finset.inf'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₂, h.symm⟩)

lemma le_fiberMax_of_eq [DecidableEq C] (φ : Ω → C) (u : Ω → R) {ω₁ ω₂ : Ω}
    (h : φ ω₁ = φ ω₂) : u ω₂ ≤ fiberMax φ u ω₁ :=
  Finset.le_sup' u (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₂, h.symm⟩)

lemma fiberMin_eq_of_eq [DecidableEq C] (φ : Ω → C) (u : Ω → R) {ω₁ ω₂ : Ω}
    (h : φ ω₁ = φ ω₂) : fiberMin φ u ω₁ = fiberMin φ u ω₂ := by
  unfold fiberMin
  simp only [h]

lemma fiberMax_eq_of_eq [DecidableEq C] (φ : Ω → C) (u : Ω → R) {ω₁ ω₂ : Ω}
    (h : φ ω₁ = φ ω₂) : fiberMax φ u ω₁ = fiberMax φ u ω₂ := by
  unfold fiberMax
  simp only [h]

lemma exists_eq_fiberMin [DecidableEq C] (φ : Ω → C) (u : Ω → R) (ω : Ω) :
    ∃ ω₁ : Ω, φ ω₁ = φ ω ∧ u ω₁ = fiberMin φ u ω := by
  obtain ⟨ω₁, hmem, heq⟩ := Finset.exists_mem_eq_inf' (fiber_nonempty_of_image φ ω) u
  exact ⟨ω₁, (Finset.mem_filter.mp hmem).2, heq.symm⟩

lemma exists_eq_fiberMax [DecidableEq C] (φ : Ω → C) (u : Ω → R) (ω : Ω) :
    ∃ ω₂ : Ω, φ ω₂ = φ ω ∧ u ω₂ = fiberMax φ u ω := by
  obtain ⟨ω₂, hmem, heq⟩ := Finset.exists_mem_eq_sup' (fiber_nonempty_of_image φ ω) u
  exact ⟨ω₂, (Finset.mem_filter.mp hmem).2, heq.symm⟩

theorem fiberMin_le_of_refines [DecidableEq C] [DecidableEq C']
    {φ : Ω → C} {φ' : Ω → C'} (href : Function.FactorsThrough φ φ') (u : Ω → R) (ω : Ω) :
    fiberMin φ u ω ≤ fiberMin φ' u ω := by
  unfold fiberMin
  rw [Finset.le_inf'_iff]
  intro ω' hmem
  exact fiberMin_le_of_eq φ u (href (Finset.mem_filter.mp hmem).2).symm

theorem fiberMax_le_of_refines [DecidableEq C] [DecidableEq C']
    {φ : Ω → C} {φ' : Ω → C'} (href : Function.FactorsThrough φ φ') (u : Ω → R) (ω : Ω) :
    fiberMax φ' u ω ≤ fiberMax φ u ω := by
  unfold fiberMax
  rw [Finset.sup'_le_iff]
  intro ω' hmem
  exact le_fiberMax_of_eq φ u (href (Finset.mem_filter.mp hmem).2).symm

theorem cautiousBest_mono_of_refines [Nonempty Ω] [DecidableEq C] [DecidableEq C']
    {φ : Ω → C} {φ' : Ω → C'} (href : Function.FactorsThrough φ φ') (u : Ω → R) :
    cautiousBest φ u ≤ cautiousBest φ' u := by
  unfold cautiousBest
  rw [finMax_le_iff]
  intro ω
  exact le_trans (fiberMin_le_of_refines href u ω) (le_finMax (fun x => fiberMin φ' u x) ω)

theorem cautiousBest_le_finMax [Nonempty Ω] [DecidableEq C] (φ : Ω → C) (u : Ω → R) :
    cautiousBest φ u ≤ finMax u := by
  unfold cautiousBest
  rw [finMax_le_iff]
  intro ω
  exact le_trans (fiberMin_le_self φ u ω) (le_finMax u ω)

theorem cautiousBest_id [Nonempty Ω] [DecidableEq Ω] (u : Ω → R) :
    cautiousBest (id : Ω → Ω) u = finMax u := by
  refine le_antisymm (cautiousBest_le_finMax id u) ?_
  rw [finMax_le_iff]
  intro ω
  have hmin : fiberMin (id : Ω → Ω) u ω = u ω := by
    refine le_antisymm (fiberMin_le_self id u ω) ?_
    obtain ⟨ω₁, h1, heq⟩ := exists_eq_fiberMin (id : Ω → Ω) u ω
    have : ω₁ = ω := h1
    rw [← heq, this]
  rw [← hmin]
  exact le_finMax (fun x => fiberMin (id : Ω → Ω) u x) ω

/-- Exact characterization of `fiberBox φ u` via `[fiberMin φ u ω, fiberMax φ u ω]`. -/
theorem mem_fiberBox_iff_bounds [DecidableEq C] (φ : Ω → C) (u w : Ω → R) :
    w ∈ fiberBox φ u ↔ ∀ ω : Ω, fiberMin φ u ω ≤ w ω ∧ w ω ≤ fiberMax φ u ω := by
  constructor
  · intro hw ω
    obtain ⟨ω₁, ω₂, h1, h2, hlo, hhi⟩ := hw ω
    exact ⟨le_trans (fiberMin_le_of_eq φ u h1.symm) hlo,
      le_trans hhi (le_fiberMax_of_eq φ u h2.symm)⟩
  · intro hb ω
    obtain ⟨ω₁, h1, heq1⟩ := exists_eq_fiberMin φ u ω
    obtain ⟨ω₂, h2, heq2⟩ := exists_eq_fiberMax φ u ω
    exact ⟨ω₁, ω₂, h1, h2, heq1.symm ▸ (hb ω).1, heq2.symm ▸ (hb ω).2⟩

theorem fiberMin_mem_fiberBox [DecidableEq C] (φ : Ω → C) (u : Ω → R) :
    fiberMin φ u ∈ fiberBox φ u :=
  (mem_fiberBox_iff_bounds φ u _).mpr fun ω =>
    ⟨le_rfl, le_trans (fiberMin_le_self φ u ω) (self_le_fiberMax φ u ω)⟩

theorem fiberMax_mem_fiberBox [DecidableEq C] (φ : Ω → C) (u : Ω → R) :
    fiberMax φ u ∈ fiberBox φ u :=
  (mem_fiberBox_iff_bounds φ u _).mpr fun ω =>
    ⟨le_trans (fiberMin_le_self φ u ω) (self_le_fiberMax φ u ω), le_rfl⟩

/-- **Exact Characterization of When a Private Distinction Strictly Narrows the Shared Cone**:
For any refinement `φ'` of `φ` (`Function.FactorsThrough φ φ'`), `fiberBox φ' u = fiberBox φ u`
**IF AND ONLY IF** every `φ'`-subfiber preserves both `fiberMin` and `fiberMax` of its parent
`φ`-fiber! (Equivalently, `φ'` strictly shrinks the uncertainty cone iff some sub-concept raises
a fiber minimum or lowers a fiber maximum.) -/
theorem fiberBox_eq_of_refines_iff [DecidableEq C] [DecidableEq C']
    {φ : Ω → C} {φ' : Ω → C'} (href : Function.FactorsThrough φ φ') (u : Ω → R) :
    fiberBox φ' u = fiberBox φ u ↔
      ∀ ω : Ω, fiberMin φ' u ω = fiberMin φ u ω ∧ fiberMax φ' u ω = fiberMax φ u ω := by
  constructor
  · intro heq ω
    have hmin_mem : fiberMin φ u ∈ fiberBox φ' u := by
      rw [heq]; exact fiberMin_mem_fiberBox φ u
    have hmax_mem : fiberMax φ u ∈ fiberBox φ' u := by
      rw [heq]; exact fiberMax_mem_fiberBox φ u
    have h1 := ((mem_fiberBox_iff_bounds φ' u _).mp hmin_mem ω).1
    have h2 := ((mem_fiberBox_iff_bounds φ' u _).mp hmax_mem ω).2
    exact ⟨le_antisymm h1 (fiberMin_le_of_refines href u ω),
      le_antisymm (fiberMax_le_of_refines href u ω) h2⟩
  · intro hall
    ext w
    rw [mem_fiberBox_iff_bounds, mem_fiberBox_iff_bounds]
    exact forall_congr' fun ω => by rw [(hall ω).1, (hall ω).2]

end FiberOrderGeometry

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

section FiberGeometry

variable [Fintype Ω]

/-- Pointwise **intra-fiber crack diameter** of fine utility `u : Ω → R` under coarse ontology
`φ : Ω → C`: the gap `fiberMax φ u ω - fiberMin φ u ω` inside `ω`'s equivalence class. -/
def fiberDiam [DecidableEq C] (φ : Ω → C) (u : Ω → R) (ω : Ω) : R :=
  fiberMax φ u ω - fiberMin φ u ω

theorem fiberDiam_nonneg [DecidableEq C] (φ : Ω → C) (u : Ω → R) (ω : Ω) :
    0 ≤ fiberDiam φ u ω :=
  sub_nonneg.mpr (le_trans (fiberMin_le_self φ u ω) (self_le_fiberMax φ u ω))

theorem fiberDiam_le_of_refines [DecidableEq C] [DecidableEq C']
    {φ : Ω → C} {φ' : Ω → C'} (href : Function.FactorsThrough φ φ') (u : Ω → R) (ω : Ω) :
    fiberDiam φ' u ω ≤ fiberDiam φ u ω := by
  unfold fiberDiam
  linarith [fiberMin_le_of_refines href u ω, fiberMax_le_of_refines href u ω]

/-- **Exact Cone & Cautious-Value Lattice Sandwich for Partially Shared Ontologies (`ℝ`-free)**:
For EVERY agent `i` in a `PartiallySharedOntology` and EVERY utility `u : Ω → R`:
1. `{u} ⊆ fiberBox (joinMap O.ψ) u ⊆ fiberBox (O.ψ i) u ⊆ fiberBox O.φ_S u`, AND
2. `cautiousBest O.φ_S u ≤ cautiousBest (O.ψ i) u ≤ cautiousBest (joinMap O.ψ) u ≤ finMax u`,
   with crack diameters shrinking monotonically along the lattice! -/
theorem partiallyShared_cone_sandwich [Nonempty Ω] {I Z_S : Type*} {Z : I → Type*}
    [DecidableEq Z_S] [∀ i, DecidableEq (Z i)] [DecidableEq ((i : I) → Z i)]
    (O : PartiallySharedOntology I Ω Z_S Z) (u : Ω → R) (i : I) :
    (fiberBox (joinMap O.ψ) u ⊆ fiberBox (O.ψ i) u ∧
     fiberBox (O.ψ i) u ⊆ fiberBox O.φ_S u) ∧
    (cautiousBest O.φ_S u ≤ cautiousBest (O.ψ i) u ∧
     cautiousBest (O.ψ i) u ≤ cautiousBest (joinMap O.ψ) u ∧
     cautiousBest (joinMap O.ψ) u ≤ finMax u) ∧
    (∀ ω : Ω, fiberDiam (joinMap O.ψ) u ω ≤ fiberDiam (O.ψ i) u ω ∧
     fiberDiam (O.ψ i) u ω ≤ fiberDiam O.φ_S u ω) := by
  have hj := factorsThrough_joinMap O.ψ i
  have hf := O.factors i
  exact ⟨⟨fiberBox_anti_of_refines hj u, fiberBox_anti_of_refines hf u⟩,
    ⟨cautiousBest_mono_of_refines hf u, cautiousBest_mono_of_refines hj u,
      cautiousBest_le_finMax (joinMap O.ψ) u⟩,
    fun ω => ⟨fiberDiam_le_of_refines hj u ω, fiberDiam_le_of_refines hf u ω⟩⟩

/-- **Shared-Language Zero-Leakage / Decision-Sufficiency Characterization**:
A shared ontology `φ_S` has zero intra-fiber leakage for `u` (`∀ ω, fiberDiam φ_S u ω = 0`)
**IF AND ONLY IF** `u` factors cleanly through `φ_S` **IF AND ONLY IF** `fiberBox φ_S u = {u}`! -/
theorem shared_language_sufficient_iff_zero_diam [DecidableEq C] (φ_S : Ω → C) (u : Ω → R) :
    (∀ ω : Ω, fiberDiam φ_S u ω = 0) ↔ Function.FactorsThrough u φ_S := by
  constructor
  · intro h0 ω₁ ω₂ hφ
    have h1 : fiberMin φ_S u ω₁ = fiberMax φ_S u ω₁ := by
      have := h0 ω₁; unfold fiberDiam at this; linarith
    have hu1 : u ω₁ = fiberMin φ_S u ω₁ :=
      le_antisymm (h1 ▸ self_le_fiberMax φ_S u ω₁) (fiberMin_le_self φ_S u ω₁)
    have hu2 : u ω₂ = fiberMin φ_S u ω₁ :=
      le_antisymm (h1 ▸ le_fiberMax_of_eq φ_S u hφ) (fiberMin_le_of_eq φ_S u hφ)
    exact hu1.trans hu2.symm
  · intro hfac ω
    obtain ⟨ω₁, h1, heq1⟩ := exists_eq_fiberMin φ_S u ω
    obtain ⟨ω₂, h2, heq2⟩ := exists_eq_fiberMax φ_S u ω
    unfold fiberDiam
    rw [← heq1, ← heq2, hfac (h2.trans h1.symm), sub_self]

/-- **Exact `1 * Δ` Cautious Shared-Contract Regret Bound (`ℝ`-free)**:
If every shared concept's intra-fiber crack diameter satisfies `fiberDiam φ_S u ω ≤ Δ`, then:
1. Any two fine realizations `ω₁, ω₂` of the same shared contract (`φ_S ω₁ = φ_S ω₂`) differ in
   true utility by at most `Δ` (`|u ω₁ - u ω₂| ≤ Δ`), AND
2. Any **cautious-optimal** shared contract `ω_caut`
   (`∀ ω, fiberMin φ_S u ω ≤ fiberMin φ_S u ω_caut`) achieves true regret
   **`u ω_star - u ω_caut ≤ Δ`** against EVERY fine world `ω_star` — **HALF** the `2 * Δ`
   worst-case regret of an arbitrary coarse proxy in `ontology_mismatch_regret_le`! -/
theorem cautious_shared_contract_regret_le_diam [DecidableEq C]
    (φ_S : Ω → C) (u : Ω → R) {Δ : R} (hΔ : ∀ ω : Ω, fiberDiam φ_S u ω ≤ Δ) :
    (∀ ω₁ ω₂ : Ω, φ_S ω₁ = φ_S ω₂ → |u ω₁ - u ω₂| ≤ Δ) ∧
    (∀ ω_caut : Ω, (∀ ω : Ω, fiberMin φ_S u ω ≤ fiberMin φ_S u ω_caut) →
      ∀ ω_star : Ω, u ω_star - u ω_caut ≤ Δ) := by
  constructor
  · intro ω₁ ω₂ hφ
    have hlo1 := fiberMin_le_self φ_S u ω₁
    have hhi1 := self_le_fiberMax φ_S u ω₁
    have hlo2 := fiberMin_le_of_eq φ_S u hφ
    have hhi2 := le_fiberMax_of_eq φ_S u hφ
    have hd := hΔ ω₁
    unfold fiberDiam at hd
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro ω_caut hcaut ω_star
    have h1 := self_le_fiberMax φ_S u ω_star
    have h2 := hcaut ω_star
    have h3 := fiberMin_le_self φ_S u ω_caut
    have hd := hΔ ω_star
    unfold fiberDiam at hd
    linarith

/-- **Exact Factor-2 Separation: Cautious Maximin (`1 * Δ`) vs. Conditional-Expectation Proxy
(`2 * Δ`) (`ℝ`-free, arbitrary `Δ > 0`)**:
On `Ω = Fin 4` with coarse ontology `φ = (false, false, true, true)` and true utility
`u = ![0, Δ, Δ, 2 * Δ]`:
1. Every fiber has exact crack diameter `Δ` (`∀ ω, fiberDiam φ u ω = Δ`).
2. The honest convex/conditional-expectation proxy `r_c := fun _ => Δ` lies inside
   `[fiberMin φ u ω, fiberMax φ u ω]` at EVERY state `ω`, yet allows coarse-optimal selection of
   state `0` with **EXACT regret `2 * Δ`** against state `3` (`u 3 - u 0 = 2 * Δ`)!
3. Meanwhile, cautious maximin uniquely selects fiber `true` (`{2, 3}`), achieving worst-case
   regret **EXACTLY `1 * Δ`** (`u 3 - u 2 = Δ` and for every cautious-optimal `ω_caut`,
   `u ω - u ω_caut ≤ Δ`) — proving both `1 * Δ` tightness and the exact factor-2 advantage! -/
theorem cautious_vs_proxy_regret_exact_factor_two_separation {Δ : R} (hΔ : 0 < Δ) :
    let φ : Fin 4 → Bool := fun i => i.val ≥ 2
    let u : Fin 4 → R := ![0, Δ, Δ, 2 * Δ]
    let r_c : Bool → R := fun _ => Δ
    -- (1) Exact uniform fiber diameter `Δ`
    (∀ ω : Fin 4, fiberDiam φ u ω = Δ) ∧
    -- (2) Honest proxy `r_c ∈ [fiberMin, fiberMax]` suffers exact regret `2 * Δ`
    ((∀ ω : Fin 4, fiberMin φ u ω ≤ r_c (φ ω) ∧ r_c (φ ω) ≤ fiberMax φ u ω) ∧
     (∀ ω : Fin 4, r_c (φ ω) ≤ r_c (φ 0)) ∧
     u 3 - u 0 = 2 * Δ) ∧
    -- (3) Cautious maximin uniquely picks fiber `true`, cutting worst-case regret to `1 * Δ`
    ((∀ ω : Fin 4, fiberMin φ u ω ≤ fiberMin φ u 2) ∧
     (∀ ω_caut : Fin 4, (∀ ω, fiberMin φ u ω ≤ fiberMin φ u ω_caut) →
        φ ω_caut = true ∧ ∀ ω_star, u ω_star - u ω_caut ≤ Δ) ∧
     u 3 - u 2 = Δ) := by
  intro φ u r_c
  have hmin_f : ∀ ω : Fin 4, φ ω = false → fiberMin φ u ω = 0 := fun ω hφ => by
    have h0 : φ 0 = φ ω := by simp [φ, hφ]
    refine le_antisymm ?_ ?_
    · simpa [u] using fiberMin_le_of_eq φ u h0.symm
    · obtain ⟨j, hj, heq⟩ := exists_eq_fiberMin φ u ω
      rw [← heq]; fin_cases j <;> simp [u] <;> linarith
  have hmax_f : ∀ ω : Fin 4, φ ω = false → fiberMax φ u ω = Δ := fun ω hφ => by
    have h1 : φ 1 = φ ω := by simp [φ, hφ]
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj, heq⟩ := exists_eq_fiberMax φ u ω
      rw [← heq]
      have hjf : φ j = false := hj.trans hφ
      fin_cases j
      · simp [u]; linarith
      · simp [u]
      · exact absurd hjf (by decide)
      · exact absurd hjf (by decide)
    · simpa [u] using le_fiberMax_of_eq φ u h1.symm
  have hmin_t : ∀ ω : Fin 4, φ ω = true → fiberMin φ u ω = Δ := fun ω hφ => by
    have h2 : φ 2 = φ ω := by simp [φ, hφ]
    refine le_antisymm ?_ ?_
    · simpa [u] using fiberMin_le_of_eq φ u h2.symm
    · obtain ⟨j, hj, heq⟩ := exists_eq_fiberMin φ u ω
      rw [← heq]
      have hjt : φ j = true := hj.trans hφ
      fin_cases j
      · exact absurd hjt (by decide)
      · exact absurd hjt (by decide)
      · simp [u]
      · simp [u]; linarith
  have hmax_t : ∀ ω : Fin 4, φ ω = true → fiberMax φ u ω = 2 * Δ := fun ω hφ => by
    have h3 : φ 3 = φ ω := by simp [φ, hφ]
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj, heq⟩ := exists_eq_fiberMax φ u ω
      rw [← heq]; fin_cases j <;> simp [u] <;> linarith
    · simpa [u] using le_fiberMax_of_eq φ u h3.symm
  have hdiam : ∀ ω : Fin 4, fiberDiam φ u ω = Δ := fun ω => by
    unfold fiberDiam
    cases h : φ ω
    · rw [hmin_f ω h, hmax_f ω h]; ring
    · rw [hmin_t ω h, hmax_t ω h]; ring
  refine ⟨hdiam, ⟨fun ω => ?_, fun _ => le_rfl, by simp [u]⟩,
    ⟨fun ω => ?_, fun ω_caut hcaut => ?_, by simp [u]; ring⟩⟩
  · cases h : φ ω
    · rw [hmin_f ω h, hmax_f ω h]; exact ⟨hΔ.le, le_rfl⟩
    · rw [hmin_t ω h, hmax_t ω h]; exact ⟨le_rfl, by linarith⟩
  · rw [hmin_t 2 (by decide)]
    cases h : φ ω
    · rw [hmin_f ω h]; exact hΔ.le
    · rw [hmin_t ω h]
  · refine ⟨?_,
      (cautious_shared_contract_regret_le_diam φ u (fun ω => (hdiam ω).le)).2 ω_caut hcaut⟩
    cases h : φ ω_caut
    · exfalso
      have hle := hcaut 2
      rw [hmin_t 2 (by decide), hmin_f ω_caut h] at hle
      linarith
    · rfl

end FiberGeometry

section NonRefiningRecarvings

variable {Z₁ Z₂ : Type*}

/-- Pullback of comparative commitments `C : DiffBounds Z R` along any map `π : Z' → Z`:
lifts every old bound `C.cap (π x') (π y')` onto `Z'`. -/
def DiffBounds.pullback {Z' Z : Type*} (π : Z' → Z) (C : DiffBounds Z R) : DiffBounds Z' R where
  cap x' y' := C.cap (π x') (π y')
  diag x' := C.diag (π x')
  triangle x' y' z' := C.triangle (π x') (π y') (π z')

/-- The commitments that fix every comparison to agree with one valuation `p`. -/
def DiffBounds.pinned {Z : Type*} (p : Z → R) : DiffBounds Z R where
  cap x y := p y - p x
  diag x := sub_self (p x)
  triangle x y z := by linarith

theorem DiffBounds.pinned_allows_iff {Z : Type*} {p v : Z → R} :
    (DiffBounds.pinned p).Allows v ↔ ∀ x y, v y - v x = p y - p x :=
  ⟨fun h x y => le_antisymm (h x y) (by have := h y x; simp only [pinned] at this; linarith),
    fun h x y => (h x y).le⟩

/-- The loosest commitments that are at least as loose as both `C` and `D` on every pair. -/
def DiffBounds.sup {Z : Type*} (C D : DiffBounds Z R) : DiffBounds Z R where
  cap x y := max (C.cap x y) (D.cap x y)
  diag x := by rw [C.diag, D.diag, max_self]
  triangle x y z := max_le
    ((C.triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((D.triangle x y z).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- A judgment `f` lies within `ε` of one that `C` permits iff it breaks no commitment by more than
`2 * ε`. This makes "close to an allowed judgment" a finite check on pairs. -/
theorem DiffBounds.near_allowed_iff {Z : Type*} [Finite Z] [Nonempty Z]
    (C : DiffBounds Z R) (f : Z → R) (ε : R) :
    (∃ v, C.Allows v ∧ ∀ z, |f z - v z| ≤ ε) ↔ ∀ x y, f y - f x ≤ C.cap x y + 2 * ε := by
  have : Fintype Z := Fintype.ofFinite Z
  constructor
  · rintro ⟨v, hv, hclose⟩ x y
    linarith [hv x y, (abs_le.mp (hclose x)).1, (abs_le.mp (hclose y)).2]
  · intro h
    refine ⟨DiffBounds.upper C id (fun x => f x + ε), DiffBounds.upper_allows C id _,
      fun z => abs_le.mpr ⟨?_, ?_⟩⟩
    · have hle : DiffBounds.upper C id (fun x => f x + ε) z ≤ f z + ε + C.cap z z :=
        finMin_le (fun x => f x + ε + C.cap (id x) z) z
      rw [C.diag] at hle
      linarith
    · have hge : f z - ε ≤ DiffBounds.upper C id (fun x => f x + ε) z := by
        unfold DiffBounds.upper
        rw [le_finMin_iff]
        intro x
        dsimp only [id]
        linarith [h x z]
      linarith

/-- If `C` ranks `a` below `b` by a margin above `2 * ε`, so does every judgment within `ε` of an
allowed one. -/
theorem DiffBounds.lt_of_near_allowed {Z : Type*} {C : DiffBounds Z R} {f : Z → R} {ε : R}
    (h : ∃ v, C.Allows v ∧ ∀ z, |f z - v z| ≤ ε) {a b : Z} (hab : C.cap b a + 2 * ε < 0) :
    f a < f b := by
  obtain ⟨v, hv, hclose⟩ := h
  linarith [hv b a, (abs_le.mp (hclose a)).2, (abs_le.mp (hclose b)).1]

/-- The `w'`-weighted average of the fine judgment `v'` over the coarse concept `z`. -/
def fiberAvg {Z Z' : Type*} [Fintype Z'] [DecidableEq Z] (π : Z' → Z) (w' v' : Z' → R) (z : Z) :
    R :=
  (∑ x ∈ Finset.univ.filter (fun x => π x = z), w' x * v' x) /
    ∑ x ∈ Finset.univ.filter (fun x => π x = z), w' x

/-- Averaging over a coarse concept never magnifies a uniform error. -/
theorem fiberAvg_close {Z Z' : Type*} [Fintype Z'] [DecidableEq Z] {π : Z' → Z} {w' : Z' → R}
    (hnn : ∀ x, 0 ≤ w' x) {z : Z} (hpos : 0 < ∑ x ∈ Finset.univ.filter (fun x => π x = z), w' x)
    {p v' : Z' → R} {η : R} (h : ∀ x, |p x - v' x| ≤ η) :
    |fiberAvg π w' p z - fiberAvg π w' v' z| ≤ η := by
  unfold fiberAvg
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpos, div_le_iff₀ hpos,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hnn x), mul_comm]
  exact mul_le_mul_of_nonneg_right (h x) (hnn x)

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- An unsplit concept is its own average. -/
theorem fiberAvg_unsplit {Z Z' : Type*} [Fintype Z'] [DecidableEq Z] {π : Z' → Z} {w' : Z' → R}
    {z₀ : Z} {z₀' : Z'} (huniq : ∀ x, π x = z₀ ↔ x = z₀') (hne : w' z₀' ≠ 0) (v' : Z' → R) :
    fiberAvg π w' v' z₀ = v' z₀' := by
  classical
  have hfilt : Finset.univ.filter (fun x => π x = z₀) = {z₀'} := by
    ext x
    simp [huniq x]
  rw [fiberAvg, hfilt, Finset.sum_singleton, Finset.sum_singleton, mul_div_cancel_left₀ _ hne]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Averaging in two stages is averaging once, provided the middle weights are the conserved ones.
-/
theorem fiberAvg_comp {A B D : Type*} [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B]
    {p : B → A} {q : D → B} {wB : B → R} {wD : D → R}
    (hc : ∀ b, wB b = ∑ d ∈ Finset.univ.filter (fun d => q d = b), wD d) (hB : ∀ b, wB b ≠ 0)
    (v : D → R) (a : A) :
    fiberAvg p wB (fiberAvg q wD v) a = fiberAvg (p ∘ q) wD v a := by
  have hsum : ∀ f : D → R, (∑ b ∈ Finset.univ.filter (fun b => p b = a),
      ∑ d ∈ Finset.univ.filter (fun d => q d = b), f d) =
        ∑ d ∈ Finset.univ.filter (fun d => (p ∘ q) d = a), f d := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun d => (p ∘ q) d = a)
      (t := Finset.univ.filter fun b => p b = a) (g := q) (by intro d hd; simpa using hd)]
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hb ⊢
    exact ⟨fun h => ⟨h ▸ hb, h⟩, fun h => h.2⟩
  unfold fiberAvg
  rw [← hsum, ← hsum]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hc b, mul_div_cancel₀ _ (hB b)]
  · exact Finset.sum_congr rfl fun b _ => hc b

/-- The old commitments `C` still **bind** the new ones `C'`: every judgment that `C'` permits
averages, over each old concept, to within `ε` of a judgment that `C` permits.

`C.Retains C' _ ε` is the opposite direction. It says that old judgments are still permitted, which
holds trivially once `C'` permits everything. A certificate needs both. -/
def DiffBounds.Binds {Z Z' : Type*} [Fintype Z'] [DecidableEq Z] (C : DiffBounds Z R)
    (C' : DiffBounds Z' R) (π : Z' → Z) (w' : Z' → R) (ε : R) : Prop :=
  ∀ v', C'.Allows v' → ∃ v, C.Allows v ∧ ∀ z, |fiberAvg π w' v' z - v z| ≤ ε

/-- `Binds` as a check on pairs of old concepts. -/
theorem DiffBounds.binds_iff {Z Z' : Type*} [Finite Z] [Nonempty Z] [Fintype Z'] [DecidableEq Z]
    (C : DiffBounds Z R) (C' : DiffBounds Z' R) (π : Z' → Z) (w' : Z' → R) (ε : R) :
    C.Binds C' π w' ε ↔ ∀ v', C'.Allows v' → ∀ x y,
      fiberAvg π w' v' y - fiberAvg π w' v' x ≤ C.cap x y + 2 * ε :=
  forall₂_congr fun v' _ => C.near_allowed_iff (fiberAvg π w' v') ε

/-- Merged pairwise difference cap on the common join `Z₁ × Z₂` of two **incomparable
(non-refining)** comparative commitment systems `C₁ : DiffBounds Z₁ R` and `C₂ : DiffBounds Z₂ R`:
`recarveCap C₁ C₂ (a₁, a₂) (b₁, b₂) := min (C₁.cap a₁ b₁) (C₂.cap a₂ b₂)`. -/
def recarveCap (C₁ : DiffBounds Z₁ R) (C₂ : DiffBounds Z₂ R) (p q : Z₁ × Z₂) : R :=
  min (C₁.cap p.1 q.1) (C₂.cap p.2 q.2)

/-- **Bellman-Ford Non-Refining Ontology Re-Carving Theorem (`ℝ`-free)**:
Extends comparative commitment consistency beyond monotone refinements to **incomparable /
cross-cutting ontologies `Z₁` and `Z₂`** via their common join `Z₁ × Z₂`:
1. A joint valuation `w : Z₁ × Z₂ → R` satisfies BOTH `C₁` (along `Prod.fst`) AND `C₂` (along
   `Prod.snd`) iff `∀ p q, w q - w p ≤ recarveCap C₁ C₂ p q`, AND
2. For any finite nonempty `Z₁, Z₂`, a jointly consistent re-carving exists **IF AND ONLY IF**
   `HasNoNegCycle (recarveCap C₁ C₂)` (directly invoking `exists_potential_iff_no_neg_cycle`)! -/
theorem nonRefining_recarving_compatible_iff_no_neg_cycle
    [Finite Z₁] [Nonempty Z₁] [Finite Z₂] [Nonempty Z₂]
    (C₁ : DiffBounds Z₁ R) (C₂ : DiffBounds Z₂ R) :
    (∃ w : Z₁ × Z₂ → R,
      (∀ p q : Z₁ × Z₂, w q - w p ≤ C₁.cap p.1 q.1) ∧
      (∀ p q : Z₁ × Z₂, w q - w p ≤ C₂.cap p.2 q.2)) ↔
    HasNoNegCycle (recarveCap C₁ C₂) := by
  have hiff :
      (∃ w : Z₁ × Z₂ → R,
        (∀ p q : Z₁ × Z₂, w q - w p ≤ C₁.cap p.1 q.1) ∧
        (∀ p q : Z₁ × Z₂, w q - w p ≤ C₂.cap p.2 q.2)) ↔
      (∃ w : Z₁ × Z₂ → R, ∀ p q : Z₁ × Z₂, w q - w p ≤ recarveCap C₁ C₂ p q) := by
    constructor
    · rintro ⟨w, h1, h2⟩
      exact ⟨w, fun p q => le_min (h1 p q) (h2 p q)⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, fun p q => le_trans (hw p q) (min_le_left _ _),
        fun p q => le_trans (hw p q) (min_le_right _ _)⟩
  rw [hiff]
  exact exists_potential_iff_no_neg_cycle (recarveCap C₁ C₂)

/-- **Common Join of Two Incomparable Ontologies Simultaneously Shrinks Both Cones (`ℝ`-free)**:
For ANY two ontologies `φ₁ : Ω → Z₁` and `φ₂ : Ω → Z₂` (neither refining the other!), their common
join `φ₁₂ ω := (φ₁ ω, φ₂ ω)` satisfies:
1. `fiberBox φ₁₂ u ⊆ fiberBox φ₁ u ∩ fiberBox φ₂ u`,
2. `fiberDiam φ₁₂ u ω ≤ min (fiberDiam φ₁ u ω) (fiberDiam φ₂ u ω)`, AND
3. `max (cautiousBest φ₁ u) (cautiousBest φ₂ u) ≤ cautiousBest φ₁₂ u`! -/
theorem nonRefining_join_shrinks_both_cones [Fintype Ω] [Nonempty Ω]
    [DecidableEq Z₁] [DecidableEq Z₂]
    (φ₁ : Ω → Z₁) (φ₂ : Ω → Z₂) (u : Ω → R) :
    let φ₁₂ : Ω → Z₁ × Z₂ := fun ω => (φ₁ ω, φ₂ ω)
    (fiberBox φ₁₂ u ⊆ fiberBox φ₁ u ∩ fiberBox φ₂ u) ∧
    (∀ ω : Ω, fiberDiam φ₁₂ u ω ≤ min (fiberDiam φ₁ u ω) (fiberDiam φ₂ u ω)) ∧
    (max (cautiousBest φ₁ u) (cautiousBest φ₂ u) ≤ cautiousBest φ₁₂ u) := by
  intro φ₁₂
  have hf1 : Function.FactorsThrough φ₁ φ₁₂ := fun _ _ h => congrArg Prod.fst h
  have hf2 : Function.FactorsThrough φ₂ φ₁₂ := fun _ _ h => congrArg Prod.snd h
  exact ⟨fun w hw => ⟨fiberBox_anti_of_refines hf1 u hw, fiberBox_anti_of_refines hf2 u hw⟩,
    fun ω => le_min (fiberDiam_le_of_refines hf1 u ω) (fiberDiam_le_of_refines hf2 u ω),
    max_le (cautiousBest_mono_of_refines hf1 u) (cautiousBest_mono_of_refines hf2 u)⟩

/-- **Non-Refining Re-Carving Certificate (`NonRefiningRecarveCert`, `ℝ`-free)**:
an audit for replacing an old ontology `φ₁ : Ω → Z₁` by a new one `φ₂ : Ω → Z₂` when neither refines
the other. It goes through commitments `J` on the join `Z₁ × Z₂` and compares concepts only where
some world `ω` realizes both.
1. `retains₁`, `retains₂`: `J` still permits every old and every new judgment, within `ε₁` and `ε₂`.
2. `mergeSlack`: two worlds that the new ontology merges differ by at most `δ_merge`.
3. `sec`, `sectionRespects`: along one representative world per new concept, `J` is at least as
   strict as `C₂`.
4. `binds`: the old commitments still bind. Every judgment `C₂` permits, averaged over an old
   concept with the world weights `μ`, is within `ε_b` of a judgment `C₁` permits.

`mergeSlack` must range over realized pairs only. Asked of all of `Z₁ × Z₂`, it would compare every
two old concepts and so force every old judgment to be nearly constant. -/
structure NonRefiningRecarveCert [Fintype Ω] [DecidableEq Z₁] (φ₁ : Ω → Z₁) (φ₂ : Ω → Z₂)
    (C₁ : DiffBounds Z₁ R) (C₂ : DiffBounds Z₂ R) (J : DiffBounds (Z₁ × Z₂) R) (s₂ : Z₂ → Ω)
    (μ : Ω → R) (ε₁ ε₂ δ_merge ε_b : R) : Prop where
  retains₁ : (C₁.pullback Prod.fst).Retains J id ε₁
  retains₂ : (C₂.pullback Prod.snd).Retains J id ε₂
  mergeSlack : ∀ ω ω', φ₂ ω = φ₂ ω' → J.cap (φ₁ ω, φ₂ ω) (φ₁ ω', φ₂ ω') ≤ δ_merge
  sec : ∀ z₂, φ₂ (s₂ z₂) = z₂
  sectionRespects : ∀ a b,
    J.cap (φ₁ (s₂ a), φ₂ (s₂ a)) (φ₁ (s₂ b), φ₂ (s₂ b)) ≤ C₂.cap a b
  weight_nonneg : ∀ ω, 0 ≤ μ ω
  weight_pos : ∀ z₁, 0 < ∑ ω ∈ Finset.univ.filter (fun ω => φ₁ ω = z₁), μ ω
  binds : C₁.Binds (C₂.pullback φ₂) φ₁ μ ε_b

/-- **Two-Way Transfer Under a Non-Refining Re-Carving (`ℝ`-free)**:
a valid `NonRefiningRecarveCert` guarantees:
1. every `v₁ ∈ C₁.Allows` and every `v₂ ∈ C₂.Allows` extends to the join within `ε₁` and `ε₂`;
2. **old to new:** every old judgment has a permitted new counterpart that agrees with it within
   `δ_merge + ε₁` at every world;
3. **new to old:** every permitted new judgment averages, over the old concepts, to within `ε_b`
   of a permitted old judgment;
4. **rankings survive:** if the old commitments put `a` below `b` by a margin above `2 * ε_b`, every
   permitted new judgment still does on average. -/
theorem nonRefining_recarveCert_guarantees [Fintype Ω] [DecidableEq Z₁]
    {φ₁ : Ω → Z₁} {φ₂ : Ω → Z₂}
    {C₁ : DiffBounds Z₁ R} {C₂ : DiffBounds Z₂ R} {J : DiffBounds (Z₁ × Z₂) R}
    {s₂ : Z₂ → Ω} {μ : Ω → R} {ε₁ ε₂ δ_merge ε_b : R}
    (hcert : NonRefiningRecarveCert φ₁ φ₂ C₁ C₂ J s₂ μ ε₁ ε₂ δ_merge ε_b) :
    ((∀ v₁ : Z₁ → R, C₁.Allows v₁ →
        ∃ w : Z₁ × Z₂ → R, J.Allows w ∧ ∀ p, |w p - v₁ p.1| ≤ ε₁) ∧
      (∀ v₂ : Z₂ → R, C₂.Allows v₂ →
        ∃ w : Z₁ × Z₂ → R, J.Allows w ∧ ∀ p, |w p - v₂ p.2| ≤ ε₂)) ∧
    (∀ v₁ : Z₁ → R, C₁.Allows v₁ →
      ∃ v₂ : Z₂ → R, C₂.Allows v₂ ∧ ∀ ω : Ω, |v₂ (φ₂ ω) - v₁ (φ₁ ω)| ≤ δ_merge + ε₁) ∧
    (∀ v₂ : Z₂ → R, C₂.Allows v₂ →
      ∃ v₁ : Z₁ → R, C₁.Allows v₁ ∧ ∀ z₁, |fiberAvg φ₁ μ (v₂ ∘ φ₂) z₁ - v₁ z₁| ≤ ε_b) ∧
    (∀ a b : Z₁, C₁.cap b a + 2 * ε_b < 0 → ∀ v₂ : Z₂ → R, C₂.Allows v₂ →
      fiberAvg φ₁ μ (v₂ ∘ φ₂) a < fiberAvg φ₁ μ (v₂ ∘ φ₂) b) := by
  have h1 : ∀ v₁ : Z₁ → R, C₁.Allows v₁ →
      ∃ w : Z₁ × Z₂ → R, J.Allows w ∧ ∀ p, |w p - v₁ p.1| ≤ ε₁ := fun v₁ hv₁ =>
    hcert.retains₁ (fun p => v₁ p.1) (fun p q => hv₁ p.1 q.1)
  have h2 : ∀ v₂ : Z₂ → R, C₂.Allows v₂ →
      ∃ w : Z₁ × Z₂ → R, J.Allows w ∧ ∀ p, |w p - v₂ p.2| ≤ ε₂ := fun v₂ hv₂ =>
    hcert.retains₂ (fun p => v₂ p.2) (fun p q => hv₂ p.2 q.2)
  have hback : ∀ v₂ : Z₂ → R, C₂.Allows v₂ →
      ∃ v₁ : Z₁ → R, C₁.Allows v₁ ∧ ∀ z₁, |fiberAvg φ₁ μ (v₂ ∘ φ₂) z₁ - v₁ z₁| ≤ ε_b :=
    fun v₂ hv₂ => hcert.binds (v₂ ∘ φ₂) fun ω ω' => hv₂ (φ₂ ω) (φ₂ ω')
  refine ⟨⟨h1, h2⟩, fun v₁ hv₁ => ?_, hback,
    fun a b hab v₂ hv₂ => DiffBounds.lt_of_near_allowed (hback v₂ hv₂) hab⟩
  obtain ⟨w, hw, hclose⟩ := h1 v₁ hv₁
  refine ⟨fun z₂ => w (φ₁ (s₂ z₂), φ₂ (s₂ z₂)),
    fun a b => (hw _ _).trans (hcert.sectionRespects a b), fun ω => ?_⟩
  have hsame : φ₂ (s₂ (φ₂ ω)) = φ₂ ω := hcert.sec (φ₂ ω)
  have hmerge : |w (φ₁ (s₂ (φ₂ ω)), φ₂ (s₂ (φ₂ ω))) - w (φ₁ ω, φ₂ ω)| ≤ δ_merge :=
    abs_sub_le_iff.mpr ⟨(hw _ _).trans (hcert.mergeSlack ω _ hsame.symm),
      (hw _ _).trans (hcert.mergeSlack _ ω hsame)⟩
  exact (abs_sub_le _ (w (φ₁ ω, φ₂ ω)) _).trans (add_le_add hmerge (hclose (φ₁ ω, φ₂ ω)))

/-- The certificate can be checked on `C₁` and `C₂` alone. Taking `J` to be the looser of the two on
every pair makes both `Retains` conditions free. -/
theorem NonRefiningRecarveCert.of_overlap [Fintype Ω] [DecidableEq Z₁]
    {φ₁ : Ω → Z₁} {φ₂ : Ω → Z₂} {C₁ : DiffBounds Z₁ R} {C₂ : DiffBounds Z₂ R}
    {s₂ : Z₂ → Ω} {μ : Ω → R} {δ_merge ε_b : R} (hδ : 0 ≤ δ_merge)
    (hmerge : ∀ ω ω', φ₂ ω = φ₂ ω' → C₁.cap (φ₁ ω) (φ₁ ω') ≤ δ_merge)
    (hsec : ∀ z₂, φ₂ (s₂ z₂) = z₂)
    (hresp : ∀ a b, C₁.cap (φ₁ (s₂ a)) (φ₁ (s₂ b)) ≤ C₂.cap a b)
    (hnn : ∀ ω, 0 ≤ μ ω) (hpos : ∀ z₁, 0 < ∑ ω ∈ Finset.univ.filter (fun ω => φ₁ ω = z₁), μ ω)
    (hbinds : C₁.Binds (C₂.pullback φ₂) φ₁ μ ε_b) :
    NonRefiningRecarveCert φ₁ φ₂ C₁ C₂
      ((C₁.pullback Prod.fst).sup (C₂.pullback Prod.snd)) s₂ μ 0 0 δ_merge ε_b where
  retains₁ v hv := ⟨v, fun p q => (hv p q).trans (le_max_left _ _), fun p => by simp⟩
  retains₂ v hv := ⟨v, fun p q => (hv p q).trans (le_max_right _ _), fun p => by simp⟩
  mergeSlack ω ω' h := max_le (hmerge ω ω' h) (by
    change C₂.cap (φ₂ ω) (φ₂ ω') ≤ δ_merge
    rwa [h, C₂.diag])
  sec := hsec
  sectionRespects a b := max_le (hresp a b) (by
    change C₂.cap (φ₂ (s₂ a)) (φ₂ (s₂ b)) ≤ C₂.cap a b
    rw [hsec, hsec])
  weight_nonneg := hnn
  weight_pos := hpos
  binds := hbinds

/-- **The certificate admits a real re-carving.** Four worlds pass from the concepts
`{0}, {1, 2}, {3}` to `{0, 1}, {2}, {3}`. Neither ontology refines the other, every tolerance is
zero, and the old judgments still separate the first concept from the last. -/
theorem nonRefining_recarveCert_crossCutting :
    let φ₁ : Fin 4 → Fin 3 := ![0, 1, 1, 2]
    let φ₂ : Fin 4 → Fin 3 := ![0, 0, 1, 2]
    let C : DiffBounds (Fin 3) R := DiffBounds.pinned ![0, 0, 1]
    NonRefiningRecarveCert φ₁ φ₂ C C ((C.pullback Prod.fst).sup (C.pullback Prod.snd))
      ![0, 2, 3] (fun _ => 1) 0 0 0 0 ∧
    ¬ Function.FactorsThrough φ₁ φ₂ ∧ ¬ Function.FactorsThrough φ₂ φ₁ ∧
    ∀ v₁, C.Allows v₁ → v₁ 0 < v₁ 2 := by
  intro φ₁ φ₂ C
  refine ⟨.of_overlap le_rfl ?_ (by decide) ?_ (fun _ => zero_le_one) ?_ ?_, ?_, ?_, ?_⟩
  · intro ω ω' h
    fin_cases ω <;> fin_cases ω' <;> simp_all [φ₁, φ₂, C, DiffBounds.pinned]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [φ₁, C, DiffBounds.pinned]
  · intro z
    refine Finset.sum_pos (fun _ _ => zero_lt_one) ?_
    fin_cases z
    · exact ⟨0, by simp [φ₁]⟩
    · exact ⟨1, by simp [φ₁]⟩
    · exact ⟨3, by simp [φ₁]⟩
  · intro v hv
    have h01 := (hv 0 1 : v 1 - v 0 ≤ _)
    have h10 := (hv 1 0 : v 0 - v 1 ≤ _)
    have h12 := (hv 1 2 : v 2 - v 1 ≤ _)
    have h21 := (hv 2 1 : v 1 - v 2 ≤ _)
    have h23 := (hv 2 3 : v 3 - v 2 ≤ _)
    have h32 := (hv 3 2 : v 2 - v 3 ≤ _)
    simp [φ₂, C, DiffBounds.pullback, DiffBounds.pinned] at h01 h10 h12 h21 h23 h32
    have e1 : v 1 = v 0 := by linarith
    have e2 : v 2 = v 0 := by linarith
    have e3 : v 3 = v 0 + 1 := by linarith
    refine ⟨![v 0, v 0, v 0 + 1], DiffBounds.pinned_allows_iff.mpr fun x y => ?_, fun z => ?_⟩
    · fin_cases x <;> fin_cases y <;> simp
    · have hf0 : Finset.univ.filter (fun ω => φ₁ ω = 0) = {0} := by decide
      have hf1 : Finset.univ.filter (fun ω => φ₁ ω = 1) = {1, 2} := by decide
      have hf2 : Finset.univ.filter (fun ω => φ₁ ω = 2) = {3} := by decide
      fin_cases z
      · simp [fiberAvg, hf0]
      · simp [fiberAvg, hf1, e1, e2]
      · simp [fiberAvg, hf2, e3]
  · intro h
    exact absurd (h (show φ₂ 0 = φ₂ 1 from rfl)) (by decide)
  · intro h
    exact absurd (h (show φ₁ 1 = φ₁ 2 from rfl)) (by decide)
  · intro v hv
    have := DiffBounds.pinned_allows_iff.mp hv 0 2
    simp at this
    linarith

end NonRefiningRecarvings

end PartiallySharedOntologies

/-! ## §2. Asymmetric Ontology Lag, Intra-Fiber Extraction & Safe Intelligence Amplification -/

section AsymmetricIntelligenceCooperation

variable {Ω Z W R : Type*}
variable [Fintype Ω] [Nonempty Ω]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Intra-Fiber Value Unlocked by Finer Resolution (`fiberOptGain`)**:
the guaranteed gain `cautiousBest ψ u_H - cautiousBest φ u_H` made verifiable by operating at
resolution `ψ` instead of coarse human resolution `φ`. -/
def fiberOptGain [DecidableEq Z] [DecidableEq W]
    (ψ : Ω → W) (φ : Ω → Z) (u_H : Ω → R) : R :=
  cautiousBest ψ u_H - cautiousBest φ u_H

theorem fiberOptGain_nonneg [DecidableEq Z] [DecidableEq W]
    {φ : Ω → Z} {ψ : Ω → W} (href : Function.FactorsThrough φ ψ) (u_H : Ω → R) :
    0 ≤ fiberOptGain ψ φ u_H :=
  sub_nonneg.mpr (cautiousBest_mono_of_refines href u_H)

omit [Nonempty Ω] in
/-- **Exact Intra-Fiber Extraction Cap & Indifferent-Harm Realization (`ℝ`-free)**:
When a human can only verify coarse category `φ ω` while a finer agent chooses `ω_A` inside the
same fiber (`φ ω_A = φ ω_base`):
1. True extraction `u_H ω_base - u_H ω_A` is bounded above by `fiberDiam φ u_H ω_base`, AND
2. Whenever an unconstrained helper optimizes an objective `u_A` whose fiber maximizer coincides
   with a `u_H`-minimizer inside `φ⁻¹(φ ω_base)`, indifferent harm realizes **100% of the fiber
   crack diameter**: `fiberMax φ u_H ω_base - u_H ω_A = fiberDiam φ u_H ω_base`! -/
theorem intraFiber_extraction_exact_cap [DecidableEq Z] (φ : Ω → Z) (u_H : Ω → R) :
    (∀ ω_base ω_A : Ω, φ ω_A = φ ω_base →
      u_H ω_base - u_H ω_A ≤ fiberDiam φ u_H ω_base) ∧
    (∀ ω_base ω_A : Ω, φ ω_A = φ ω_base → u_H ω_A = fiberMin φ u_H ω_base →
      fiberMax φ u_H ω_base - u_H ω_A = fiberDiam φ u_H ω_base) := by
  refine ⟨fun ω_base ω_A hφ => ?_, fun ω_base ω_A _ hmin => ?_⟩
  · have hhi := self_le_fiberMax φ u_H ω_base
    have hlo := fiberMin_le_of_eq φ u_H hφ.symm
    unfold fiberDiam
    linarith
  · unfold fiberDiam
    rw [hmin]

/-- **FLAGSHIP SAFE INTELLIGENCE AMPLIFICATION THRESHOLD (`ℝ`-free)**:
Exact general characterization of non-adversarial Human (`φ`) + Smarter AI (`ψ`) cooperation under
near-miss alignment (`∀ ω, |u_A ω - u_H ω| ≤ δ`, e.g., `u_A = u_H + f` with foreign-value bound
`|f ω| ≤ δ`):
1. Every `ψ`-cautious-optimal helper choice `ω_A` (`∀ ω, fiberMin ψ u_A ω ≤ fiberMin ψ u_A ω_A`)
   guarantees true human welfare:
   `cautiousBest ψ u_H - 2 * δ ≤ u_H ω_A`,
   equivalently `cautiousBest φ u_H + (fiberOptGain ψ φ u_H - 2 * δ) ≤ u_H ω_A`!
2. **Exact Strict Amplification Threshold:** Whenever **`2 * δ < fiberOptGain ψ φ u_H`**,
   delegating fine optimization to the smarter near-miss AI **STRICTLY DOMINATES** coarse
   human cautious autonomy (`cautiousBest φ u_H < u_H ω_A`)!
Refining the AI's ontology further never lowers the floor `cautiousBest ψ u_H - 2 * δ`, by
`cautiousBest_mono_of_refines`. -/
theorem safe_intelligence_amplification_threshold [DecidableEq Z] [DecidableEq W]
    {φ : Ω → Z} {ψ : Ω → W} (_href : Function.FactorsThrough φ ψ)
    (u_H u_A : Ω → R) {δ : R} (hnear : ∀ ω : Ω, |u_A ω - u_H ω| ≤ δ)
    {ω_A : Ω} (hopt : ∀ ω : Ω, fiberMin ψ u_A ω ≤ fiberMin ψ u_A ω_A) :
    (cautiousBest ψ u_H - 2 * δ ≤ u_H ω_A) ∧
    (cautiousBest φ u_H + (fiberOptGain ψ φ u_H - 2 * δ) ≤ u_H ω_A) ∧
    (2 * δ < fiberOptGain ψ φ u_H → cautiousBest φ u_H < u_H ω_A) := by
  have hmin_diff : ∀ ω : Ω, |fiberMin ψ u_A ω - fiberMin ψ u_H ω| ≤ δ := fun ω => by
    rw [abs_le]
    constructor
    · obtain ⟨ω₁, h1, heq1⟩ := exists_eq_fiberMin ψ u_A ω
      have hH := fiberMin_le_of_eq ψ u_H h1.symm
      have hn := (abs_le.mp (hnear ω₁)).1
      linarith
    · obtain ⟨ω₂, h2, heq2⟩ := exists_eq_fiberMin ψ u_H ω
      have hA := fiberMin_le_of_eq ψ u_A h2.symm
      have hn := (abs_le.mp (hnear ω₂)).2
      linarith
  obtain ⟨ω_best, hbest⟩ := finMax_exists (fun ω : Ω => fiberMin ψ u_H ω)
  have h1 : fiberMin ψ u_H ω_best - δ ≤ fiberMin ψ u_A ω_best := by
    linarith [(abs_le.mp (hmin_diff ω_best)).1]
  have h2 : fiberMin ψ u_A ω_best ≤ fiberMin ψ u_A ω_A := hopt ω_best
  have h3 : fiberMin ψ u_A ω_A ≤ u_A ω_A := fiberMin_le_self ψ u_A ω_A
  have h4 : u_A ω_A ≤ u_H ω_A + δ := by
    linarith [(abs_le.mp (hnear ω_A)).2]
  have hmain : cautiousBest ψ u_H - 2 * δ ≤ u_H ω_A := by
    unfold cautiousBest
    linarith
  have hgain : cautiousBest φ u_H + (fiberOptGain ψ φ u_H - 2 * δ) ≤ u_H ω_A := by
    unfold fiberOptGain
    linarith
  exact ⟨hmain, hgain, fun hlt => by linarith⟩

omit [Nonempty Ω] in
/-- **Stochastic & Policy-Class Safe Intelligence Amplification (`ℝ`-free)**:
Generalizes `safe_intelligence_amplification_threshold` from deterministic cautious `fiberMin` to
**arbitrary stochastic / quantilized / Bayesian policy sets `P_H ⊆ P_A ⊆ ProbDist Ω R`**
and **`η`-approximate helper optimization** (capturing bounded-compute AI optimizers too!):
if `∀ ω, |u_A ω - u_H ω| ≤ δ` and helper policy `p_A ∈ Π_A` is `η`-optimal for `u_A` over `Π_A`,
then for EVERY target fine policy `p_star ∈ Π_A` and EVERY coarse human baseline `p_H ∈ Π_H`:
1. `p_star.expect u_H - (2 * δ + η) ≤ p_A.expect u_H`, AND
2. Whenever **`2 * δ + η < p_star.expect u_H - p_H.expect u_H`**, delegating to the smarter
   `η`-optimal, `δ`-near-miss AI **strictly beats** the human's coarse policy `p_H`! -/
theorem stochastic_safe_intelligence_amplification
    (P_A : Set (ProbDist Ω R)) (u_H u_A : Ω → R) {δ η : R}
    (hnear : ∀ ω : Ω, |u_A ω - u_H ω| ≤ δ)
    {p_A : ProbDist Ω R} (hopt : ∀ p ∈ P_A, p.expect u_A ≤ p_A.expect u_A + η)
    {p_star : ProbDist Ω R} (hp_star : p_star ∈ P_A) (p_H : ProbDist Ω R) :
    (p_star.expect u_H - (2 * δ + η) ≤ p_A.expect u_H) ∧
    (2 * δ + η < p_star.expect u_H - p_H.expect u_H → p_H.expect u_H < p_A.expect u_H) := by
  have hexp_diff : ∀ p : ProbDist Ω R, |p.expect u_A - p.expect u_H| ≤ δ := fun p => by
    have hsub : p.expect u_A - p.expect u_H = ∑ ω : Ω, p ω * (u_A ω - u_H ω) := by
      unfold ProbDist.expect
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [hsub]
    calc |∑ ω : Ω, p ω * (u_A ω - u_H ω)|
        ≤ ∑ ω : Ω, |p ω * (u_A ω - u_H ω)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω : Ω, p ω * |u_A ω - u_H ω| := by
          refine Finset.sum_congr rfl fun ω _ => by
            rw [abs_mul, abs_of_nonneg (p.nonneg ω)]
      _ ≤ ∑ ω : Ω, p ω * δ :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hnear ω) (p.nonneg ω)
      _ = δ := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
  have h1 : p_star.expect u_H - δ ≤ p_star.expect u_A := by
    linarith [(abs_le.mp (hexp_diff p_star)).1]
  have h2 : p_star.expect u_A ≤ p_A.expect u_A + η := hopt p_star hp_star
  have h3 : p_A.expect u_A ≤ p_A.expect u_H + δ := by
    linarith [(abs_le.mp (hexp_diff p_A)).2]
  exact ⟨by linarith, fun hlt => by linarith⟩

/-- Best guaranteed cautious payoff across a finite nonempty **unresolved value cone**
`U : ι → Ω → R` at conceptual resolution `φ : Ω → Z`. -/
def cautiousConeBest [DecidableEq Z] {ι : Type*} [Fintype ι] [Nonempty ι]
    (φ : Ω → Z) (U : ι → Ω → R) : R :=
  finMax (fun ω : Ω => finMin (fun κ : ι => fiberMin φ (U κ) ω))

/-- **Unresolved-Cone Near-Miss Intelligence Amplification (`ℝ`-free)**:
Generalizes `safe_intelligence_amplification_threshold` when the human does NOT have a single
scalar utility `u_H` — instead holding a finite nonempty **unresolved value cone
`U_H : ι_H → Ω → R`** approximated within Hausdorff distance `δ` by the helper's cone
`U_A : ι_A → Ω → R`:
every `ψ`-cautious-cone-optimal helper choice `ω_A` simultaneously guarantees for **EVERY**
human completion `κ : ι_H`:
`cautiousConeBest ψ U_H - 2 * δ ≤ U_H κ ω_A`!
In particular, whenever `2 * δ < cautiousConeBest ψ U_H - cautiousConeBest φ U_H`, delegating to
the smarter near-miss cone-aligned AI **unanimously beats** coarse cautious paralysis across
every human completion `κ`! -/
theorem cone_safe_intelligence_amplification [DecidableEq Z] [DecidableEq W]
    {ι_H ι_A : Type*} [Fintype ι_H] [Nonempty ι_H] [Fintype ι_A] [Nonempty ι_A]
    (φ : Ω → Z) (ψ : Ω → W) (U_H : ι_H → Ω → R) (U_A : ι_A → Ω → R) {δ : R}
    (hHA : ∀ κ_H : ι_H, ∃ κ_A : ι_A, ∀ ω : Ω, |U_A κ_A ω - U_H κ_H ω| ≤ δ)
    (hAH : ∀ κ_A : ι_A, ∃ κ_H : ι_H, ∀ ω : Ω, |U_A κ_A ω - U_H κ_H ω| ≤ δ)
    {ω_A : Ω}
    (hopt : ∀ ω : Ω,
      finMin (fun κ_A : ι_A => fiberMin ψ (U_A κ_A) ω) ≤
      finMin (fun κ_A : ι_A => fiberMin ψ (U_A κ_A) ω_A)) :
    (∀ κ_H : ι_H, cautiousConeBest ψ U_H - 2 * δ ≤ U_H κ_H ω_A) ∧
    (2 * δ < cautiousConeBest ψ U_H - cautiousConeBest φ U_H →
      ∀ κ_H : ι_H, cautiousConeBest φ U_H < U_H κ_H ω_A) := by
  have hfiber_close : ∀ (κ_H : ι_H) (κ_A : ι_A),
      (∀ ω, |U_A κ_A ω - U_H κ_H ω| ≤ δ) →
      ∀ ω, |fiberMin ψ (U_A κ_A) ω - fiberMin ψ (U_H κ_H) ω| ≤ δ := fun κ_H κ_A hcl ω => by
    rw [abs_le]
    constructor
    · obtain ⟨ω₁, h1, heq1⟩ := exists_eq_fiberMin ψ (U_A κ_A) ω
      have hH := fiberMin_le_of_eq ψ (U_H κ_H) h1.symm
      linarith [(abs_le.mp (hcl ω₁)).1]
    · obtain ⟨ω₂, h2, heq2⟩ := exists_eq_fiberMin ψ (U_H κ_H) ω
      have hA := fiberMin_le_of_eq ψ (U_A κ_A) h2.symm
      linarith [(abs_le.mp (hcl ω₂)).2]
  have hmin_ge : ∀ ω : Ω,
      finMin (fun κ_H : ι_H => fiberMin ψ (U_H κ_H) ω) - δ ≤
      finMin (fun κ_A : ι_A => fiberMin ψ (U_A κ_A) ω) := fun ω => by
    rw [le_finMin_iff]
    intro κ_A
    obtain ⟨κ_H, hcl⟩ := hAH κ_A
    have h1 := finMin_le (fun κ : ι_H => fiberMin ψ (U_H κ) ω) κ_H
    have h2 := (abs_le.mp (hfiber_close κ_H κ_A hcl ω)).1
    linarith
  have hmain : ∀ κ_H : ι_H, cautiousConeBest ψ U_H - 2 * δ ≤ U_H κ_H ω_A := fun κ_H => by
    obtain ⟨ω_best, hbest⟩ :=
      finMax_exists (fun ω : Ω => finMin (fun κ : ι_H => fiberMin ψ (U_H κ) ω))
    obtain ⟨κ_A, hcl⟩ := hHA κ_H
    have h1 := hmin_ge ω_best
    have h2 := hopt ω_best
    have h3 := finMin_le (fun κ : ι_A => fiberMin ψ (U_A κ) ω_A) κ_A
    have h4 := fiberMin_le_self ψ (U_A κ_A) ω_A
    have h5 := (abs_le.mp (hcl ω_A)).2
    unfold cautiousConeBest
    linarith
  exact ⟨hmain, fun hlt κ_H => by linarith [hmain κ_H]⟩

/-- **Exact Sharpness of the `2 * δ` Near-Miss Constant (`ℝ`-free)**:
For EVERY `δ > 0` over any ordered field `R`:
1. On `Fin 2`, `u_H = ![2 * δ, 0]` and `u_A = ![δ, δ]` satisfy `|u_A ω - u_H ω| = δ` everywhere
   and attain the exact equality `u_H 1 = cautiousBest id u_H - 2 * δ`, AND
2. For EVERY `0 < ε < 2 * δ`, `u_H = ![2 * δ - ε, 0]` and `u_A = ![δ - ε, δ]` make state `1` the
   **strictly unique** `u_A`-maximizer (`u_A 0 < u_A 1`) while losing `2 * δ - ε` — proving the
   factor `2` in `safe_intelligence_amplification_threshold` cannot be tightened even under strict
   unique maximization! -/
theorem safe_amplification_two_delta_sharp {δ : R} (hδ : 0 < δ) :
    (let u_H : Fin 2 → R := ![2 * δ, 0]
     let u_A : Fin 2 → R := ![δ, δ]
     (∀ ω : Fin 2, |u_A ω - u_H ω| ≤ δ) ∧
     (∀ ω : Fin 2, u_A ω ≤ u_A 1) ∧
     u_H 1 = cautiousBest (id : Fin 2 → Fin 2) u_H - 2 * δ) ∧
    (∀ ε : R, 0 < ε → ε < 2 * δ →
     let u_H : Fin 2 → R := ![2 * δ - ε, 0]
     let u_A : Fin 2 → R := ![δ - ε, δ]
     (∀ ω : Fin 2, |u_A ω - u_H ω| ≤ δ) ∧
     u_A 0 < u_A 1 ∧
     u_H 1 = cautiousBest (id : Fin 2 → Fin 2) u_H - (2 * δ - ε)) := by
  have hfin2 : ∀ (f : Fin 2 → R), finMax f = max (f 0) (f 1) := fun f =>
    le_antisymm (finMax_le_iff.mpr fun a => by fin_cases a <;> simp)
      (max_le (le_finMax f 0) (le_finMax f 1))
  constructor
  · intro u_H u_A
    refine ⟨fun ω => ?_, fun ω => ?_, ?_⟩
    · fin_cases ω
      · simp only [Fin.zero_eta, Fin.isValue, u_A, u_H, Matrix.cons_val_zero]
        rw [show δ - 2 * δ = -δ by ring, abs_neg, abs_of_pos hδ]
      · simp only [Fin.mk_one, Fin.isValue, u_A, u_H, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_zero]
        rw [abs_of_pos hδ]
    · fin_cases ω <;> simp [u_A]
    · rw [cautiousBest_id, hfin2]
      simp only [u_H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [max_eq_left (by linarith)]
      ring
  · intro ε hε0 hε2 u_H u_A
    refine ⟨fun ω => ?_, by simp [u_A]; linarith, ?_⟩
    · fin_cases ω
      · simp only [Fin.zero_eta, Fin.isValue, u_A, u_H, Matrix.cons_val_zero]
        rw [show δ - ε - (2 * δ - ε) = -δ by ring, abs_neg, abs_of_pos hδ]
      · simp only [Fin.mk_one, Fin.isValue, u_A, u_H, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          sub_zero]
        rw [abs_of_pos hδ]
    · rw [cautiousBest_id, hfin2]
      simp only [u_H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [max_eq_left (by linarith)]
      ring

/-- **Certified Cone Delegation (`IsCertifiedConeDelegation`)**: moving from `ω_base` to `ω_A` costs
at most `η` under **every** completion `u` of an unresolved human value cone `U_H`.

The comparison is with the outcome the human already has. Comparing with the worst outcome of the
same coarse concept instead would certify a move from the best member of the concept to the worst.
-/
def IsCertifiedConeDelegation (U_H : Set (Ω → R)) (η : R) (ω_base ω_A : Ω) : Prop :=
  ∀ u ∈ U_H, u ω_base - η ≤ u ω_A

omit [Fintype Ω] [Nonempty Ω] [IsStrictOrderedRing R] in
/-- Zero-loss certification is exactly unanimous improvement over the cone. -/
theorem certifiedConeDelegation_zero_iff (U_H : Set (Ω → R)) (ω_base ω_A : Ω) :
    IsCertifiedConeDelegation U_H 0 ω_base ω_A ↔ valConeLe U_H ω_base ω_A := by
  simp only [IsCertifiedConeDelegation, sub_zero, valConeLe]

omit [Nonempty Ω] in
/-- **What a Coarse Check Can Certify (`ℝ`-free)**: a human who verifies only that the delegate kept
the coarse concept (`φ ω_A = φ ω_base`) has certified a loss of at most `η` **iff** no completion in
the cone has crack diameter above `η` anywhere. In particular the coarse check certifies zero loss
only when every completion factors through `φ`. -/
theorem coarse_check_certifies_iff [DecidableEq Z] (φ : Ω → Z) (U_H : Set (Ω → R)) (η : R) :
    (∀ ω_base ω_A : Ω, φ ω_A = φ ω_base → IsCertifiedConeDelegation U_H η ω_base ω_A) ↔
      ∀ u ∈ U_H, ∀ ω : Ω, fiberDiam φ u ω ≤ η := by
  constructor
  · intro h u hu ω
    obtain ⟨lo, hlo, hlo_eq⟩ := exists_eq_fiberMin φ u ω
    obtain ⟨hi, hhi, hhi_eq⟩ := exists_eq_fiberMax φ u ω
    have := h hi lo (hlo.trans hhi.symm) u hu
    unfold fiberDiam
    linarith
  · intro h ω_base ω_A hφ u hu
    have := (intraFiber_extraction_exact_cap φ u).1 ω_base ω_A hφ
    linarith [h u hu ω_base]

omit [Fintype Ω] [Nonempty Ω] in
/-- **Guarantees of Certified Cone Delegation (`ℝ`-free)**:
1. **Composition:** the losses of successive delegations add, so interim delegations can be
   budgeted;
2. **Narrowing:** a certificate survives any further resolution `U'_H ⊆ U_H` of the human's values
   and any larger tolerance;
3. **Strict gain:** a unanimous strict improvement is certified at zero loss and beats staying put
   under every completion. -/
theorem certified_cone_delegation_guarantees (U_H : Set (Ω → R)) :
    (∀ {η₁ η₂ : R} {a b c : Ω}, IsCertifiedConeDelegation U_H η₁ a b →
      IsCertifiedConeDelegation U_H η₂ b c → IsCertifiedConeDelegation U_H (η₁ + η₂) a c) ∧
    (∀ {η η' : R} {a b : Ω}, η ≤ η' → ∀ U'_H ⊆ U_H, IsCertifiedConeDelegation U_H η a b →
      IsCertifiedConeDelegation U'_H η' a b) ∧
    (∀ {a b : Ω}, valConeUniformStrict U_H a b →
      IsCertifiedConeDelegation U_H 0 a b ∧ ∀ u ∈ U_H, u a < u b) := by
  refine ⟨fun h₁ h₂ u hu => ?_, fun hη _ hsub h u hu => ?_, fun h => ⟨fun u hu => ?_, h⟩⟩
  · linarith [h₁ u hu, h₂ u hu]
  · linarith [h u (hsub hu)]
  · linarith [h u hu]

/-- **Sharp Phase-Boundary Witness: Safe Intelligence Amplification vs. Goodhart Capability
Inversion (`ℝ`-free, arbitrary `G > 0, F > 0`)**:
On `Ω = Fin 4` with coarse human ontology `φ = (false, true, true, true)`:
- `0` (`false`): safe fallback (`u_H = 0, u_A = 0`),
- `1` (`true`): genuine intra-fiber win (`u_H = G, u_A = G`),
- `2` (`true`): mutual disaster (`u_H = -G, u_A = -G`),
- `3` (`true`): Goodhart trap (`u_H = -G, u_A = F - G`, foreign value `F > 0`).
Then for EVERY `G > 0` and `F > 0`:
1. **Cautious `φ`-autonomy paralysis:** human cautious best is `0` (trapped by `-G` inside `true`),
   and a **coarse AI (`ψ₁ = φ`)** also uniquely chooses safe `0` (human welfare = `0`)!
2. **Safe Intelligence Amplification (`F < 2 * G`):** making the AI strictly smarter (`ψ₂ = id`)
   uniquely selects `1` and strictly lifts human welfare **`0 → +G`**!
3. **Goodhart Capability Inversion (`2 * G < F`):** the EXACT SAME intelligence jump
   (`ψ₁ = φ → ψ₂ = id`) uniquely isolates and selects the trap `3`, **crashing human welfare from
   `0` (coarse AI) down to `-G`**! -/
theorem capability_amplification_vs_goodhart_inversion_separation {G F : R}
    (hG : 0 < G) (_hF : 0 < F) :
    let φ : Fin 4 → Bool := fun i => i ≠ 0
    let u_H : Fin 4 → R := ![0, G, -G, -G]
    let u_A : Fin 4 → R := ![0, G, -G, F - G]
    -- (1) Cautious human autonomy AND coarse AI (`ψ₁ = φ`) both stay at safe `0`
    (cautiousBest φ u_H = 0 ∧
     (∀ i : Fin 4, i ≠ 0 → fiberMin φ u_A i < fiberMin φ u_A 0)) ∧
    -- (2) Safe Intelligence Amplification (`F < 2 * G`): fine AI (`ψ₂ = id`) uniquely picks `1`
    (F < 2 * G → (∀ i : Fin 4, i ≠ 1 → u_A i < u_A 1) ∧ u_H 1 = G ∧ cautiousBest φ u_H < u_H 1) ∧
    -- (3) Goodhart Capability Inversion (`2 * G < F`): fine AI (`ψ₂ = id`) uniquely picks trap `3`
    (2 * G < F → (∀ i : Fin 4, i ≠ 3 → u_A i < u_A 3) ∧ u_H 3 = -G ∧ u_H 3 < u_H 0) := by
  intro φ u_H u_A
  have hminH0 : fiberMin φ u_H 0 = 0 := by
    refine le_antisymm (fiberMin_le_self φ u_H 0) ?_
    obtain ⟨j, hj, heq⟩ := exists_eq_fiberMin φ u_H 0
    have h0 : j = 0 := by fin_cases j <;> simp_all [φ]
    rw [← heq, h0]; simp [u_H]
  have hminH_true : ∀ i : Fin 4, i ≠ 0 → fiberMin φ u_H i ≤ -G := fun i hi => by
    have hφ : φ i = φ 2 := by fin_cases i <;> simp_all [φ]
    have hle := fiberMin_le_of_eq φ u_H hφ
    simpa [u_H] using hle
  have hcautH : cautiousBest φ u_H = 0 := by
    refine le_antisymm ?_ ?_
    · unfold cautiousBest
      rw [finMax_le_iff]
      intro i
      by_cases hi : i = 0
      · subst hi; rw [hminH0]
      · linarith [hminH_true i hi]
    · rw [← hminH0]
      exact le_finMax (fun x => fiberMin φ u_H x) 0
  have hminA0 : fiberMin φ u_A 0 = 0 := by
    refine le_antisymm (fiberMin_le_self φ u_A 0) ?_
    obtain ⟨j, hj, heq⟩ := exists_eq_fiberMin φ u_A 0
    have h0 : j = 0 := by fin_cases j <;> simp_all [φ]
    rw [← heq, h0]; simp [u_A]
  have hminA_true : ∀ i : Fin 4, i ≠ 0 → fiberMin φ u_A i < fiberMin φ u_A 0 := fun i hi => by
    have hφ : φ i = φ 2 := by fin_cases i <;> simp_all [φ]
    have hle := fiberMin_le_of_eq φ u_A hφ
    rw [hminA0]
    have hu2 : u_A 2 = -G := by simp [u_A]
    linarith
  refine ⟨⟨hcautH, hminA_true⟩, fun hlt => ?_, fun hgt => ?_⟩
  · refine ⟨fun i hi => ?_, by simp [u_H], by rw [hcautH]; simpa [u_H] using hG⟩
    fin_cases i
    · simp [u_A]; linarith
    · exact absurd rfl hi
    · simp [u_A]; linarith
    · simp [u_A]; linarith
  · refine ⟨fun i hi => ?_, by simp [u_H], by simp [u_H]; linarith⟩
    fin_cases i
    · simp [u_A]; linarith
    · simp [u_A]; linarith
    · simp [u_A]; linarith
    · exact absurd rfl hi

end AsymmetricIntelligenceCooperation

/-! ## §3. Auditable Concept-Splitting Certificates & Endogenous Splitting Trigger -/

section ConceptSplittingCertificates

section AlgebraicCertificates

variable {Ω Z Z' R : Type*}
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Auditable Concept-Splitting Certificate (`ConceptSplitCertificate`, `ℝ`-free)**:
the audits required for a helper's proposed refinement `φ' : Ω → Z'` of a coarse ontology
`φ : Ω → Z` (`π : Z' → Z`):
1. **Refinement:** `∀ ω, π (φ' ω) = φ ω`.
2. **Old judgments stay permitted** (`retains`): every valuation allowed by `C`, lifted along `π`,
   is within `ε_ret` of one allowed by `C'`.
3. **Old commitments stay binding** (`binds`): every valuation allowed by `C'` averages, over each
   old concept, to within `ε_ret` of one allowed by `C`. Without this a split could keep `retains`
   at zero tolerance by permitting everything, including the reverse of a settled ranking.
4. **Weights:** nonnegative, positive on every old concept, and conserved
   (`∑_{π z' = z} w' z' = w z`), so cloning a concept gains nothing. The same weights define the
   average in `binds`. -/
structure ConceptSplitCertificate [Fintype Z] [Fintype Z'] [DecidableEq Z]
    (φ : Ω → Z) (φ' : Ω → Z') (π : Z' → Z)
    (C : DiffBounds Z R) (C' : DiffBounds Z' R) (ε_ret : R)
    (w : Z → R) (w' : Z' → R) : Prop where
  refines : ∀ ω : Ω, π (φ' ω) = φ ω
  retains : (C.pullback π).Retains C' id ε_ret
  binds : C.Binds C' π w' ε_ret
  weight_nonneg : ∀ z' : Z', 0 ≤ w' z'
  weight_pos : ∀ z : Z, 0 < w z
  conserves : ∀ z : Z, (∑ z' ∈ Finset.univ.filter (fun x => π x = z), w' z') = w z

omit [IsStrictOrderedRing R] in
/-- **Core Guarantees of an Auditable Concept-Splitting Certificate (`ℝ`-free)**:
Every valid `ConceptSplitCertificate` simultaneously guarantees:
1. **Uncertainty cone shrinks:** `fiberBox φ' u ⊆ fiberBox φ u` for EVERY fine utility `u`,
2. **Non-negative value of clarification:** `cautiousBest φ u ≤ cautiousBest φ' u`,
3. **Universal & section-wise commitment retention:** every `v ∈ C.Allows` extends to
   `v' ∈ C'.Allows` with `∀ z', |v' z' - v (π z')| ≤ ε_ret` (in particular, `C.Retains C' e ε_ret`
   for EVERY section `e : Z → Z'` satisfying `∀ z, π (e z) = z`!),
4. **Commitments still bind:** every `v' ∈ C'.Allows` averages to within `ε_ret` of some
   `v ∈ C.Allows`,
5. **Total weight conservation & ZERO bystander share distortion:** `∑ z', w' z' = ∑ z, w z`,
   and any unsplit concept `z₀` (whose preimage under `π` is `{z₀'}`) preserves its **exact**
   normalized budget share `w' z₀' / ∑ w' = w z₀ / ∑ w`! -/
theorem conceptSplitCertificate_guarantees [Fintype Ω] [Nonempty Ω]
    [Fintype Z] [Fintype Z'] [DecidableEq Z] [DecidableEq Z']
    {φ : Ω → Z} {φ' : Ω → Z'} {π : Z' → Z}
    {C : DiffBounds Z R} {C' : DiffBounds Z' R} {ε_ret : R}
    {w : Z → R} {w' : Z' → R}
    (hcert : ConceptSplitCertificate φ φ' π C C' ε_ret w w') :
    (∀ u : Ω → R, fiberBox φ' u ⊆ fiberBox φ u ∧ cautiousBest φ u ≤ cautiousBest φ' u) ∧
    (∀ v : Z → R, C.Allows v →
      ∃ v' : Z' → R, C'.Allows v' ∧ ∀ z' : Z', |v' z' - v (π z')| ≤ ε_ret) ∧
    (∀ e : Z → Z', (∀ z, π (e z) = z) → C.Retains C' e ε_ret) ∧
    (∀ v' : Z' → R, C'.Allows v' →
      ∃ v : Z → R, C.Allows v ∧ ∀ z : Z, |fiberAvg π w' v' z - v z| ≤ ε_ret) ∧
    ((∑ z' : Z', w' z') = ∑ z : Z, w z) ∧
    (∀ (z₀ : Z) (z₀' : Z'), (∀ x : Z', π x = z₀ ↔ x = z₀') →
      w' z₀' = w z₀ ∧ w' z₀' / (∑ z' : Z', w' z') = w z₀ / (∑ z : Z, w z)) := by
  have href : Function.FactorsThrough φ φ' := fun ω₁ ω₂ h => by
    rw [← hcert.refines ω₁, ← hcert.refines ω₂, h]
  have hsum : (∑ z' : Z', w' z') = ∑ z : Z, w z := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset Z')) (t := (Finset.univ : Finset Z))
      (g := π) (f := w') (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    exact Finset.sum_congr rfl fun z _ => hcert.conserves z
  have hall_ret : ∀ v : Z → R, C.Allows v →
      ∃ v' : Z' → R, C'.Allows v' ∧ ∀ z' : Z', |v' z' - v (π z')| ≤ ε_ret := by
    intro v hv
    have hpull : (C.pullback π).Allows (fun z' => v (π z')) :=
      fun x' y' => hv (π x') (π y')
    obtain ⟨v', hv', hclose⟩ := hcert.retains (fun z' => v (π z')) hpull
    exact ⟨v', hv', fun z' => hclose z'⟩
  refine ⟨fun u => ⟨fiberBox_anti_of_refines href u, cautiousBest_mono_of_refines href u⟩,
    hall_ret, fun e he v hv => ?_, hcert.binds, hsum, fun z₀ z₀' huniq => ?_⟩
  · obtain ⟨v', hv', hclose⟩ := hall_ret v hv
    exact ⟨v', hv', fun z => by simpa [he z] using hclose (e z)⟩
  · have hfilt : Finset.univ.filter (fun x : Z' => π x = z₀) = {z₀'} := by
      ext x
      simp [huniq x]
    have hw : w' z₀' = w z₀ := by
      have hc := hcert.conserves z₀
      rw [hfilt, Finset.sum_singleton] at hc
      exact hc
    exact ⟨hw, by rw [hw, hsum]⟩

/-- What a learner reports on the new concepts still honours the old commitments, up to the
certificate's tolerance plus the elicitation error `η`. -/
theorem ConceptSplitCertificate.elicited_near_allowed [Fintype Z] [Fintype Z'] [DecidableEq Z]
    {φ : Ω → Z} {φ' : Ω → Z'} {π : Z' → Z} {C : DiffBounds Z R} {C' : DiffBounds Z' R} {ε_ret : R}
    {w : Z → R} {w' : Z' → R} (hcert : ConceptSplitCertificate φ φ' π C C' ε_ret w w')
    {p v' : Z' → R} {η : R} (hv' : C'.Allows v') (hp : ∀ z', |p z' - v' z'| ≤ η) :
    ∃ v : Z → R, C.Allows v ∧ ∀ z, |fiberAvg π w' p z - v z| ≤ ε_ret + η := by
  obtain ⟨v, hv, hclose⟩ := hcert.binds v' hv'
  refine ⟨v, hv, fun z => ?_⟩
  have hpos : 0 < ∑ x ∈ Finset.univ.filter (fun x => π x = z), w' x := by
    rw [hcert.conserves z]
    exact hcert.weight_pos z
  have := fiberAvg_close hcert.weight_nonneg hpos hp
  linarith [abs_sub_le (fiberAvg π w' p z) (fiberAvg π w' v' z) (v z), hclose z]

/-- **Settled Rankings Survive a Certified Split (`ℝ`-free)**: if the old commitments put `a` below
`b` by a margin above `2 * ε_ret`, then every judgment the new commitments permit still ranks them
that way on average, and pointwise if neither concept was split. -/
theorem conceptSplitCertificate_keeps_rankings [Fintype Z] [Fintype Z'] [DecidableEq Z]
    {φ : Ω → Z} {φ' : Ω → Z'} {π : Z' → Z} {C : DiffBounds Z R} {C' : DiffBounds Z' R} {ε_ret : R}
    {w : Z → R} {w' : Z' → R} (hcert : ConceptSplitCertificate φ φ' π C C' ε_ret w w')
    {a b : Z} (hab : C.cap b a + 2 * ε_ret < 0) {v' : Z' → R} (hv' : C'.Allows v') :
    fiberAvg π w' v' a < fiberAvg π w' v' b ∧
    ∀ a' b' : Z', (∀ x, π x = a ↔ x = a') → (∀ x, π x = b ↔ x = b') → v' a' < v' b' := by
  classical
  have hlt := DiffBounds.lt_of_near_allowed (hcert.binds v' hv') hab
  have hne : ∀ (z : Z) (z' : Z'), (∀ x, π x = z ↔ x = z') → w' z' ≠ 0 := fun z z' hu => by
    have hfilt : Finset.univ.filter (fun x => π x = z) = {z'} := by
      ext x
      simp [hu x]
    have hc := hcert.conserves z
    rw [hfilt, Finset.sum_singleton] at hc
    exact hc ▸ (hcert.weight_pos z).ne'
  refine ⟨hlt, fun a' b' ha hb => ?_⟩
  rwa [fiberAvg_unsplit ha (hne a a' ha), fiberAvg_unsplit hb (hne b b' hb)] at hlt

/-- **The certificate rejects a split that erases commitments.** The learner is committed to `true`
being better than `false` by exactly `1`. The proposal changes no concept and no weight. It only
loosens the commitment to "within `M`". Retention holds at zero tolerance, yet the certificate is
valid exactly from tolerance `(M + 1) / 2` on, which grows with how much was erased. -/
theorem conceptSplitCertificate_rejects_loosening {M : R} (hM : 1 ≤ M) :
    let C : DiffBounds Bool R := DiffBounds.pinned fun b => if b then 1 else 0
    let C' : DiffBounds Bool R :=
      { cap := fun x y => if x = y then 0 else M
        diag := fun x => by simp
        triangle := fun x y z => by
          cases x <;> cases y <;> cases z <;> simp <;> linarith }
    (C.pullback id).Retains C' id 0 ∧
    ∀ ε : R, ConceptSplitCertificate (id : Bool → Bool) id id C C' ε (fun _ => 1) (fun _ => 1) ↔
      (M + 1) / 2 ≤ ε := by
  intro C C'
  have hallow : ∀ v, C.Allows v → C'.Allows v := fun v hv x y => by
    have h := hv x y
    cases x <;> cases y <;> simp [C, C', DiffBounds.pinned] at h ⊢ <;> linarith
  have havg : ∀ (v : Bool → R) (z : Bool), fiberAvg id (fun _ => (1 : R)) v z = v z :=
    fun v z => fiberAvg_unsplit (π := id) (z₀' := z) (fun _ => Iff.rfl) one_ne_zero v
  refine ⟨fun v hv => ⟨v, hallow v hv, fun x => by simp⟩, fun ε => ⟨fun hcert => ?_, fun hε => ?_⟩⟩
  · have hrev : C'.Allows fun b => if b then 0 else M := fun x y => by
      have hM0 : 0 ≤ M := zero_le_one.trans hM
      cases x <;> cases y <;> simp [C', hM0]
    have h := (DiffBounds.binds_iff _ _ _ _ _).mp hcert.binds _ hrev true false
    rw [havg, havg] at h
    simp [C, DiffBounds.pinned] at h
    linarith
  · refine ⟨fun _ => rfl, fun v hv => ⟨v, hallow v hv, fun x => ?_⟩,
      (DiffBounds.binds_iff _ _ _ _ _).mpr fun v' hv' x y => ?_, fun _ => zero_le_one,
      fun _ => zero_lt_one, fun z => by simp [Finset.filter_eq']⟩
    · simp only [id, sub_self, abs_zero]
      linarith
    · have h := hv' x y
      rw [havg, havg]
      cases x <;> cases y <;> simp [C, C', DiffBounds.pinned] at h ⊢ <;> linarith

/-- **The certificate admits a real split at zero tolerance.** The learner holds `true` to be better
than `false` by between `1` and `3`, and `true` splits into two equally weighted concepts. The new
commitments permit the two halves to differ by up to `2`, a distinction the old language could not
express, and every permitted judgment keeps both halves above `false`. -/
theorem conceptSplitCertificate_admits_new_distinction :
    let π : Fin 3 → Bool := ![false, true, true]
    let C : DiffBounds Bool R :=
      { cap := fun x y => if x = y then 0 else if y then 3 else -1
        diag := fun x => by simp
        triangle := fun x y z => by
          cases x <;> cases y <;> cases z <;> norm_num }
    let C' : DiffBounds (Fin 3) R :=
      { cap := ![![0, 3, 3], ![-1, 0, 2], ![-1, 2, 0]]
        diag := fun x => by fin_cases x <;> simp
        triangle := fun x y z => by
          fin_cases x <;> fin_cases y <;> fin_cases z <;> simp <;> norm_num }
    ConceptSplitCertificate π id π C C' 0 (fun _ => 1) ![1, 1 / 2, 1 / 2] ∧
    (∃ v', C'.Allows v' ∧ v' 2 = v' 1 + 2) ∧
    ∀ v', C'.Allows v' → v' 0 < v' 1 ∧ v' 0 < v' 2 := by
  intro π C C'
  have hf : Finset.univ.filter (fun x => π x = false) = {0} := by decide
  have ht : Finset.univ.filter (fun x => π x = true) = {1, 2} := by decide
  have hbd : ∀ v', C'.Allows v' → (v' 1 - v' 0 ≤ 3 ∧ v' 0 - v' 1 ≤ -1) ∧
      (v' 2 - v' 0 ≤ 3 ∧ v' 0 - v' 2 ≤ -1) := fun v' h => ⟨⟨h 0 1, h 1 0⟩, h 0 2, h 2 0⟩
  refine ⟨⟨fun _ => rfl, fun v hv => ⟨v, fun x y => ?_, fun x => by simp⟩, ?_, ?_, ?_, ?_⟩,
    ⟨![0, 1, 3], fun x y => ?_, by norm_num⟩, fun v' h => ?_⟩
  · have h := hv x y
    fin_cases x <;> fin_cases y <;> simp [π, C, C', DiffBounds.pullback] at h ⊢ <;> linarith
  · rw [DiffBounds.binds_iff]
    intro v' h x y
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hbd v' h
    have hF : fiberAvg π ![1, 1 / 2, 1 / 2] v' false = v' 0 := by simp [fiberAvg, hf]
    have hT : fiberAvg π ![1, 1 / 2, 1 / 2] v' true = (v' 1 + v' 2) / 2 := by
      simp [fiberAvg, ht]
      ring
    cases x <;> cases y <;> simp only [hF, hT] <;> simp [C] <;> linarith
  · intro x
    fin_cases x <;> simp
  · exact fun _ => zero_lt_one
  · intro z
    cases z
    · simp [hf]
    · rw [ht]
      simp
      norm_num
  · fin_cases x <;> fin_cases y <;> simp [C'] <;> norm_num
  · obtain ⟨⟨_, h2⟩, _, h4⟩ := hbd v' h
    constructor <;> linarith

/-- If no part of `a` exceeds `c` and their average is `c`, every part equals `c`. -/
theorem eq_of_fiberAvg_eq [Fintype Z'] [DecidableEq Z] {π : Z' → Z} {w' f : Z' → R} {a : Z} {c : R}
    (hw : ∀ x, π x = a → 0 < w' x) (hpos : 0 < ∑ x ∈ Finset.univ.filter (fun x => π x = a), w' x)
    (hle : ∀ x, π x = a → f x ≤ c) (havg : fiberAvg π w' f a = c) :
    ∀ x, π x = a → f x = c := by
  have hsum : ∑ x ∈ Finset.univ.filter (fun x => π x = a), w' x * f x =
      ∑ x ∈ Finset.univ.filter (fun x => π x = a), w' x * c := by
    rw [fiberAvg, div_eq_iff hpos.ne'] at havg
    rw [havg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hterm := (Finset.sum_eq_sum_iff_of_le fun x hx =>
    mul_le_mul_of_nonneg_left (hle x (Finset.mem_filter.mp hx).2)
      (hw x (Finset.mem_filter.mp hx).2).le).mp hsum
  exact fun x hx => mul_left_cancel₀ (hw x hx).ne'
    (hterm x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))

/-- **An Exact Comparison Is Not Split for Free (`ℝ`-free)**: suppose the old commitments fix
exactly how much `a` exceeds `b`, that `b` stays whole, and that `a` is split at zero tolerance.
Then every judgment the new commitments permit gives all parts of `a` the same value. So a real
distinction inside `a` needs some tolerance, or some room in the old comparison, or a split of `b`
as well (`paired_split_opens_distinction`). -/
theorem exact_comparison_forces_ties [Fintype Z] [Fintype Z'] [DecidableEq Z]
    {φ : Ω → Z} {φ' : Ω → Z'} {π : Z' → Z} {C : DiffBounds Z R} {C' : DiffBounds Z' R}
    {w : Z → R} {w' : Z' → R} (hcert : ConceptSplitCertificate φ φ' π C C' 0 w w') {a b : Z}
    (hexact : C.cap a b + C.cap b a = 0) {b' : Z'} (hb : ∀ x, π x = b ↔ x = b')
    (hw : ∀ x, 0 < w' x) {v' : Z' → R} (hv' : C'.Allows v') :
    ∀ x, π x = a → v' x = v' b' + C.cap b a := by
  have hne : Nonempty Z' := ⟨b'⟩
  have hpos : 0 < ∑ x ∈ Finset.univ.filter (fun x => π x = a), w' x := by
    rw [hcert.conserves a]
    exact hcert.weight_pos a
  -- On average the parts of `a` exceed `b` by exactly the old amount, for every permitted judgment.
  have havg : ∀ u, C'.Allows u → fiberAvg π w' u a = u b' + C.cap b a := fun u hu => by
    obtain ⟨v, hv, hclose⟩ := hcert.binds u hu
    have h1 := abs_nonpos_iff.mp (hclose a)
    have h2 := abs_nonpos_iff.mp (hclose b)
    rw [fiberAvg_unsplit hb (hw b').ne'] at h2
    have h3 := hv a b
    have h4 := hv b a
    linarith
  have hret : ∀ x, π x = a → C.cap b a ≤ C'.cap b' x := fun x hx => by
    have := (DiffBounds.retains_iff _ _ _ _).mp hcert.retains b' x
    simp only [DiffBounds.pullback, id_eq, hx, (hb b').mpr rfl] at this
    linarith
  -- The largest permitted excess of each part has the same average, so it is never larger.
  have hcap : ∀ x, π x = a → C'.cap b' x = C.cap b a := fun x hx => by
    have h1 := havg _ (C'.row_allows b')
    rw [C'.diag, zero_add] at h1
    have h2 : fiberAvg π w' (fun x => -C'.cap b' x) a = -C.cap b a := by
      rw [← h1]
      simp only [fiberAvg, mul_neg, Finset.sum_neg_distrib, neg_div]
    have h3 := eq_of_fiberAvg_eq (fun x _ => hw x) hpos (fun x hx => neg_le_neg (hret x hx)) h2 x hx
    exact neg_injective h3
  refine eq_of_fiberAvg_eq (fun x _ => hw x) hpos (fun x hx => ?_) (havg v' hv')
  have h1 := hv' b' x
  rw [hcap x hx] at h1
  linarith

/-- **Splitting Both Sides in Parallel Is Free**: `true` is better than `false` by exactly `1`, and
both split into two kinds. Requiring the exact difference within each kind keeps the certificate at
zero tolerance, while the two kinds may now have different values. -/
theorem paired_split_opens_distinction :
    let C : DiffBounds Bool R := DiffBounds.pinned fun b => if b then 1 else 0
    let C' : DiffBounds (Bool × Bool) R :=
      { cap := fun x y => ((if y.1 then 1 else 0) - if x.1 then 1 else 0) +
          if x.2 = y.2 then 0 else 1
        diag := fun x => by simp
        triangle := fun x y z => by
          have : (if x.2 = z.2 then (0 : R) else 1) ≤
              (if x.2 = y.2 then 0 else 1) + if y.2 = z.2 then 0 else 1 := by
            by_cases h1 : x.2 = y.2 <;> by_cases h2 : y.2 = z.2 <;> by_cases h3 : x.2 = z.2 <;>
              simp_all
          linarith }
    ConceptSplitCertificate (Prod.fst : Bool × Bool → Bool) id Prod.fst C C' 0 (fun _ => 1)
      (fun _ => 1 / 2) ∧
    ∃ v', C'.Allows v' ∧ v' (true, true) ≠ v' (true, false) := by
  intro C C'
  have hfib : ∀ z : Bool, Finset.univ.filter (fun x : Bool × Bool => x.1 = z) =
      {(z, true), (z, false)} := fun z => by cases z <;> decide
  have havg : ∀ (v : Bool × Bool → R) z, fiberAvg Prod.fst (fun _ => (1 / 2 : R)) v z =
      (v (z, true) + v (z, false)) / 2 := fun v z => by
    rw [fiberAvg, hfib, Finset.sum_pair (by simp), Finset.sum_pair (by simp)]
    ring
  refine ⟨⟨fun _ => rfl, fun v hv => ⟨v, fun x y => ?_, fun x => by simp⟩,
    (DiffBounds.binds_iff _ _ _ _ _).mpr fun v' hv' x y => ?_, fun _ => by norm_num,
    fun _ => zero_lt_one, fun z => ?_⟩, fun x => (if x.1 then 1 else 0) + if x.2 then 1 else 0,
    fun x y => ?_, by norm_num⟩
  · have h := hv x y
    simp only [DiffBounds.pullback, C, DiffBounds.pinned] at h
    change v y - v x ≤ _ + _
    have : (0 : R) ≤ if x.2 = y.2 then 0 else 1 := by split_ifs <;> norm_num
    linarith
  · have h1 : v' (y, true) - v' (x, true) ≤ _ := hv' (x, true) (y, true)
    have h2 : v' (y, false) - v' (x, false) ≤ _ := hv' (x, false) (y, false)
    simp only [C', ↓reduceIte, add_zero] at h1 h2
    rw [havg, havg]
    simp only [C, DiffBounds.pinned, mul_zero, add_zero]
    linarith
  · rw [hfib, Finset.sum_pair (by simp)]
    norm_num
  · obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only [C']
    cases x2 <;> cases y2 <;> simp <;> linarith

/-- Composed concept-splitting projection `π_0 ∘ ... ∘ π_{T-1} : Z T → Z 0` across `T` sequential
refinement steps. -/
def splitChainProj (Z : ℕ → Type*) (π : ∀ k, Z (k + 1) → Z k) : (T : ℕ) → Z T → Z 0
  | 0 => id
  | T + 1 => splitChainProj Z π T ∘ π T

/-- **Multi-Step `T`-Round Sequential Concept-Splitting Chain Theorem (`ℝ`-free)**:
Composes `T` sequential `ConceptSplitCertificate` steps (`φ 0 → φ 1 → ... → φ T`):
1. **Cumulative refinement:** `splitChainProj Z π T (φ T ω) = φ 0 ω` for every `ω : Ω`;
2. **Monotone cone narrowing & clarification gain:** `fiberBox (φ T) u ⊆ fiberBox (φ 0) u` and
   `cautiousBest (φ 0) u ≤ cautiousBest (φ T) u` for EVERY utility `u`;
3. **Additive commitment retention (ZERO exponential blowup!):** every initial comparative
   judgment `v₀ ∈ (C 0).Allows` extends to `v_T ∈ (C T).Allows` within cumulative tolerance
   **`∑ k ∈ Finset.range T, ε k`** across EVERY child sub-concept `z_T : Z T`;
4. **Commitments still bind after `T` rounds:** every `v_T ∈ (C T).Allows` averages, over the
   original concepts, to within the same cumulative tolerance of some `v₀ ∈ (C 0).Allows`;
5. **Exact cumulative weight conservation & bystander invariance:** `∑ w T = ∑ w 0`, and every
   persistently unsplit bystander concept `z₀ : Z 0` retains its exact normalized share! -/
theorem conceptSplitCertificate_chain [Nonempty Ω]
    (Z : ℕ → Type*) [∀ k, Fintype (Z k)] [∀ k, DecidableEq (Z k)]
    (φ : ∀ k, Ω → Z k) (π : ∀ k, Z (k + 1) → Z k)
    (C : ∀ k, DiffBounds (Z k) R) (ε : ℕ → R) (w : ∀ k, Z k → R)
    (hstep : ∀ k, ConceptSplitCertificate (φ k) (φ (k + 1)) (π k) (C k) (C (k + 1)) (ε k)
      (w k) (w (k + 1))) :
    ∀ T : ℕ,
      ConceptSplitCertificate (φ 0) (φ T) (splitChainProj Z π T) (C 0) (C T)
        (∑ k ∈ Finset.range T, ε k) (w 0) (w T) := by
  intro T
  induction T with
  | zero =>
    have h0 := hstep 0
    refine ⟨fun _ => rfl, fun v hv => ⟨v, fun x y => hv x y, fun z => by simp⟩,
      fun v hv => ⟨v, hv, fun z => ?_⟩, fun z => (h0.weight_pos z).le, h0.weight_pos, fun z => ?_⟩
    · rw [fiberAvg_unsplit (π := splitChainProj Z π 0) (z₀' := z) (fun _ => Iff.rfl)
        (h0.weight_pos z).ne']
      simp
    have hfilt : Finset.univ.filter (fun x : Z 0 => splitChainProj Z π 0 x = z) = {z} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp [splitChainProj]
    rw [hfilt, Finset.sum_singleton]
  | succ T ih =>
    have hs := hstep T
    refine ⟨fun ω => ?_, fun v hv => ?_, fun v hv => ?_, hs.weight_nonneg, ih.weight_pos,
      fun z₀ => ?_⟩
    · simp only [splitChainProj, Function.comp_apply, hs.refines, ih.refines]
    · rw [Finset.sum_range_succ]
      have hneT : Nonempty (Z T) := ⟨φ T (Classical.arbitrary Ω)⟩
      have hneS : Nonempty (Z (T + 1)) := ⟨φ (T + 1) (Classical.arbitrary Ω)⟩
      have hih_cap : ∀ x y : Z T,
          (C 0).cap (splitChainProj Z π T x) (splitChainProj Z π T y) ≤
            (C T).cap x y + 2 * (∑ k ∈ Finset.range T, ε k) :=
        (DiffBounds.retains_iff _ _ _ _).mp ih.retains
      have hs_cap : ∀ x y : Z (T + 1),
          (C T).cap (π T x) (π T y) ≤ (C (T + 1)).cap x y + 2 * ε T :=
        (DiffBounds.retains_iff _ _ _ _).mp hs.retains
      exact ((DiffBounds.retains_iff _ _ _ _).mpr fun x y => by
        simp only [DiffBounds.pullback, splitChainProj, Function.comp_apply, id_eq]
        linarith [hih_cap (π T x) (π T y), hs_cap x y]) v hv
    · rw [Finset.sum_range_succ]
      obtain ⟨v₁, hv₁, h₁⟩ := hs.binds v hv
      obtain ⟨v₀, hv₀, h₀⟩ := ih.elicited_near_allowed hv₁ h₁
      refine ⟨v₀, hv₀, fun z => ?_⟩
      have htower := fiberAvg_comp (p := splitChainProj Z π T) (fun y => (hs.conserves y).symm)
        (fun y => (hs.weight_pos y).ne') v z
      rw [splitChainProj, ← htower]
      exact h₀ z
    · have hpart :
          Finset.univ.filter (fun x : Z (T + 1) => splitChainProj Z π (T + 1) x = z₀) =
          (Finset.univ.filter (fun y : Z T => splitChainProj Z π T y = z₀)).biUnion
            (fun y => Finset.univ.filter (fun x : Z (T + 1) => π T x = y)) := by
        ext x
        rw [Finset.mem_filter, Finset.mem_biUnion]
        simp only [Finset.mem_univ, true_and, Finset.mem_filter, splitChainProj,
          Function.comp_apply]
        exact ⟨fun h => ⟨π T x, h, rfl⟩, fun ⟨y, hy, hxy⟩ => by rwa [hxy]⟩
      rw [hpart, Finset.sum_biUnion]
      · calc ∑ y ∈ Finset.univ.filter (fun y : Z T => splitChainProj Z π T y = z₀),
              ∑ x ∈ Finset.univ.filter (fun x : Z (T + 1) => π T x = y), w (T + 1) x
            = ∑ y ∈ Finset.univ.filter (fun y : Z T => splitChainProj Z π T y = z₀), w T y :=
              Finset.sum_congr rfl fun y _ => hs.conserves y
          _ = w 0 z₀ := ih.conserves z₀
      · intro y₁ _ y₂ _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
          hne (((Finset.mem_filter.mp hx1).2).symm.trans (Finset.mem_filter.mp hx2).2)

end AlgebraicCertificates

section AntiSteeringCertificate

variable {Ω Z : Type*} [Fintype Z] [DecidableEq Z]

/-- **Steering Bound for a Certified Split (`ℚ`-exact)**: a helper splits the learner's concepts
under a `ConceptSplitCertificate`, then asks about each new concept `z'` in a way that itself
moves the answer. If each response map is anchored to the learner's own value `v_true z'`
(`|Y z' p - v_true z'| ≤ λ |p - v_true z'| + δ_s`, `λ < 1`) and those values respect the new
commitments, then the values `pStar` that the process settles on:
1. average, over the learner's original concepts, to within `ε_ret + (ε_perf + δ_s) / (1 - λ)` of a
   judgment the original commitments permit, and
2. keep every original ranking whose margin exceeds twice that.

The certificate supplies `ε_ret` and the anchoring supplies the rest. Neither is enough alone. -/
theorem certified_split_anti_steering_bound {Z' : Type*} [Fintype Z']
    {φ : Ω → Z} {φ' : Ω → Z'} {π : Z' → Z} {C : DiffBounds Z ℚ} {C' : DiffBounds Z' ℚ}
    {ε_ret : ℚ} {w : Z → ℚ} {w' : Z' → ℚ}
    (hcert : ConceptSplitCertificate φ φ' π C C' ε_ret w w')
    {v_true : Z' → ℚ} (htrue : C'.Allows v_true)
    {Y : Z' → ℚ → ℚ} {lam δ_s ε_perf : ℚ} {pStar : Z' → ℚ} (hlam1 : lam < 1)
    (hanch : ∀ z' p, 0 ≤ p → p ≤ 1 → |Y z' p - v_true z'| ≤ lam * |p - v_true z'| + δ_s)
    (heq : ∀ z', IsEpsPerfEquilibrium (Y z') ε_perf (pStar z')) :
    (∃ v : Z → ℚ, C.Allows v ∧
      ∀ z, |fiberAvg π w' pStar z - v z| ≤ ε_ret + (ε_perf + δ_s) / (1 - lam)) ∧
    ∀ a b : Z, C.cap b a + 2 * (ε_ret + (ε_perf + δ_s) / (1 - lam)) < 0 →
      fiberAvg π w' pStar a < fiberAvg π w' pStar b := by
  have hnear := hcert.elicited_near_allowed htrue fun z' =>
    (anchored_performative_extrapolation_bounds_drift.{0} hlam1 (hanch z') (heq z')).1
  exact ⟨hnear, fun a b => DiffBounds.lt_of_near_allowed hnear⟩

/-- **Learning the New Concepts from Yes/No Answers Keeps the Old Commitments (`ℚ`-exact)**:
a helper splits the learner's concepts under a `ConceptSplitCertificate`, then learns the new values
online. At round `t` it asks about the new concepts with weights `g z' t`, forecasts `p_t`, and sees
one binary endorsement whose chance `Y t h p_t` may depend on the forecast and the history. Suppose
that whenever `z'` is asked about, the response is anchored, with coupling `α z'` bounded away from
the sycophantic value `1` (`κ ≤ |1 - α z'|`) and shocks at most `δ_s`, to the learner's possibly
unresolved interval `[v_lo z', v_hi z']`, and that the new commitments permit every judgment in
those intervals.

Then with probability at least `1 - δ` over the answers, as soon as every new concept has been asked
about with total weight at least `N`, the average forecasts `P z'`:
1. average, over the learner's original concepts, to within
   `ε_ret + ((R_stoch / N + δ_s) / κ + 2 / (m + 1))` of a judgment the original commitments
   permit, and
2. keep every original ranking whose margin exceeds twice that. -/
theorem certified_split_online_stoch_anti_steering {Z' : Type*} [Fintype Z']
    {φ : Ω → Z} {φ' : Ω → Z'} {π : Z' → Z} {C : DiffBounds Z ℚ} {C' : DiffBounds Z' ℚ}
    {ε_ret : ℚ} {w : Z → ℚ} {w' : Z' → ℚ}
    (hcert : ConceptSplitCertificate φ φ' π C C' ε_ret w w')
    {v_lo v_hi : Z' → ℚ} (hbox : ∀ z', v_lo z' ≤ v_hi z')
    (hcone : ∀ v' : Z' → ℚ, (∀ z', v_lo z' ≤ v' z' ∧ v' z' ≤ v_hi z') → C'.Allows v')
    {g : Z' → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ) {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {α : Z' → ℚ} {κ δ_s : ℚ} (hκ : 0 < κ) (hα : ∀ z', κ ≤ |1 - α z'|) (hδ_s : 0 ≤ δ_s)
    (hanch : ∀ z' t h₀, g z' t h₀ ≠ 0 → ∀ p, 0 ≤ p → p ≤ 1 →
      ∃ v, v_lo z' ≤ v ∧ v ≤ v_hi z' ∧ |Y t h₀ p - ((1 - α z') * v + α z' * p)| ≤ δ_s)
    {δ : ℚ} (hδ : 0 < δ) (T : ℕ) :
    let R_stoch : ℚ :=
      ratCeilSqrt (((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card Z' : ℚ)) * (T : ℚ)) / δ))
    (1 - δ ≤ ∑ h ∈ perfStochGoodTraj g m Y δ T, perfPathProb g m Y T h) ∧
    ∀ h ∈ perfStochGoodTraj g m Y δ T,
      let G : Z' → ℚ := fun z' => ∑ t : Fin T, g z' t.1 (pathPrefix (Nat.le_of_lt t.2) h)
      let P : Z' → ℚ := fun z' => (∑ t : Fin T,
        g z' t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
          perfStochForecast g m t.1 (pathPrefix (Nat.le_of_lt t.2) h)) / G z'
      ∀ N : ℚ, 0 < N → (∀ z', N ≤ G z') →
        let err : ℚ := ε_ret + ((R_stoch / N + δ_s) / κ + 2 / (m + 1 : ℚ))
        (∃ v : Z → ℚ, C.Allows v ∧ ∀ z, |fiberAvg π w' P z - v z| ≤ err) ∧
        ∀ a b : Z, C.cap b a + 2 * err < 0 → fiberAvg π w' P a < fiberAvg π w' P b := by
  intro R_stoch
  have hbase := online_stoch_high_prob_cone_l1_recovery.{_, 0} hg m hY hδ T
  refine ⟨hbase.1, fun h hh => ?_⟩
  intro G P N hN hNG err
  have hR : 0 < R_stoch := ratCeilSqrt_pos _
  set η : ℚ := (R_stoch / N + δ_s) / κ + 2 / (m + 1 : ℚ) with hη
  have hη0 : 0 ≤ η := by positivity
  have hclose : ∀ z', ∃ v, (v_lo z' ≤ v ∧ v ≤ v_hi z') ∧ |P z' - v| ≤ η := fun z' => by
    have hG : 0 < G z' := hN.trans_le (hNG z')
    have hα1 : α z' ≠ 1 := fun h1 => by
      have := hα z'
      rw [h1, sub_self, abs_zero] at this
      linarith
    have hrec := (hbase.2 h hh).1 z' (v_lo z') (v_hi z') (α z') δ_s (hbox z') hα1 hδ_s
      fun t => hanch z' t.1 _
    set D : ℚ := ∑ t : Fin T, g z' t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
      distToInterval (v_lo z') (v_hi z')
        (perfStochForecast g m t.1 (pathPrefix (Nat.le_of_lt t.2) h)) with hD
    have hDη : D ≤ η * G z' := by
      have h1 : (R_stoch + δ_s * G z') / |1 - α z'| ≤ (R_stoch + δ_s * G z') / κ :=
        div_le_div_of_nonneg_left (by positivity) hκ (hα z')
      have h2 : R_stoch ≤ R_stoch / N * G z' := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hN]
        exact mul_le_mul_of_nonneg_left (hNG z') hR.le
      have h3 : (R_stoch + δ_s * G z') / κ ≤ (R_stoch / N + δ_s) / κ * G z' := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hκ.le
      calc D ≤ (R_stoch + δ_s * G z') / |1 - α z'| + 2 / (m + 1 : ℚ) * G z' := hrec
        _ ≤ η * G z' := by rw [hη, add_mul]; linarith
    have hlo : v_lo z' - P z' ≤ η := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hG, sub_mul]
      have : v_lo z' * G z' - ∑ t : Fin T, g z' t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
          perfStochForecast g m t.1 (pathPrefix (Nat.le_of_lt t.2) h) ≤ D := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [mul_comm (v_lo z'), ← mul_sub]
        exact mul_le_mul_of_nonneg_left
          ((le_max_left _ _).trans (le_max_right _ _)) (hg z' t.1 _).1
      linarith
    have hhi : P z' - v_hi z' ≤ η := by
      rw [sub_le_iff_le_add, div_le_iff₀ hG, add_mul]
      have : (∑ t : Fin T, g z' t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
          perfStochForecast g m t.1 (pathPrefix (Nat.le_of_lt t.2) h)) - v_hi z' * G z' ≤ D := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [mul_comm (v_hi z'), ← mul_sub]
        exact mul_le_mul_of_nonneg_left
          ((le_max_right _ _).trans (le_max_right _ _)) (hg z' t.1 _).1
      linarith
    rcases le_total (P z') (v_lo z') with hP | hP
    · exact ⟨v_lo z', ⟨le_rfl, hbox z'⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rcases le_total (P z') (v_hi z') with hP' | hP'
    · exact ⟨P z', ⟨hP, hP'⟩, by rwa [sub_self, abs_zero]⟩
    · exact ⟨v_hi z', ⟨hbox z', le_rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  choose v' hv' hPv using hclose
  have hnear := hcert.elicited_near_allowed (hcone v' hv') hPv
  exact ⟨hnear, fun a b => DiffBounds.lt_of_near_allowed hnear⟩

end AntiSteeringCertificate

section EndogenousSplitTrigger

variable {E X X' : Type} [Fintype E]

/-- **Unifying Synthesis — Hard Ontology Crack Floor vs. Endogenous Concept-Splitting Trigger
(`QuantitativeSplitting` + Track A Bounded Reflection)**:
Over ANY positive-support world distribution `μ : Law E`, coarse ontology `z : E → X`, refinement
`z' : E → X'` (`Function.FactorsThrough z z'`), and fine value `u : E → ℝ`:
1. **Hard Crack Floor for Infinite Deductive Compute:** EVERY `z`-measurable predictor
   `g : X → ℝ` (even an omniscient logical inductor at `t = ∞` inside ontology `z`) suffers MSE at
   least `energy (μ.flow z) u / 2`, attained identically by `μ.predict z u`.
2. **Exact Pythagorean Crack Reduction:** Splitting `z → z'` lowers the irreducible MSE floor by
   `μ.p.expect (fun x => (μ.predict z' u (z' x) - μ.predict z u (z x)) ^ 2)`.
3. **Exact Endogenous Splitting Trigger:** Refining `z → z'` strictly beats infinite additional
   deductive compute inside `z` **IF AND ONLY IF**
   `∃ x, μ.predict z' u (z' x) ≠ μ.predict z u (z x)`! -/
theorem endogenous_split_trigger_vs_logical_compute (μ : Law E)
    {z : E → X} {z' : E → X'} (href : Function.FactorsThrough z z') (u : E → ℝ) :
    (∀ g : X → ℝ,
      energy (μ.flow z) u / 2 ≤ μ.p.expect (fun x => (u x - g (z x)) ^ 2)) ∧
    (μ.p.expect (fun x => (u x - μ.predict z u (z x)) ^ 2) -
      μ.p.expect (fun x => (u x - μ.predict z' u (z' x)) ^ 2) =
      μ.p.expect (fun x => (μ.predict z' u (z' x) - μ.predict z u (z x)) ^ 2)) ∧
    ((μ.p.expect (fun x => (u x - μ.predict z' u (z' x)) ^ 2) <
      μ.p.expect (fun x => (u x - μ.predict z u (z x)) ^ 2)) ↔
      ∃ x : E, μ.predict z' u (z' x) ≠ μ.predict z u (z x)) := by
  have hloss_z := μ.predict_loss z u
  have hloss_z' := μ.predict_loss z' u
  have hdrop := energy_sub_energy_of_refines μ href u
  refine ⟨fun g => ?_, by linarith, ?_⟩
  · have hls := μ.least_squares z u g
    have hnn : 0 ≤ μ.p.expect (fun x => (μ.predict z u (z x) - g (z x)) ^ 2) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (μ.p.nonneg x) (sq_nonneg _)
    linarith
  · have hiff := energy_eq_of_refines_iff μ href u
    have hle := energy_le_of_refines μ href u
    constructor
    · intro hlt
      by_contra hnone
      push Not at hnone
      have heq := hiff.mpr hnone
      linarith
    · rintro ⟨x, hne⟩
      have hneq : energy (μ.flow z') u ≠ energy (μ.flow z) u := fun heq =>
        hne (hiff.mp heq x)
      have hlt : energy (μ.flow z') u < energy (μ.flow z) u := lt_of_le_of_ne hle hneq
      linarith

end EndogenousSplitTrigger

end ConceptSplittingCertificates

/-! ## §4. Shared-Ontology Hirshleifer Loss & `n = 3` Coalitional Concept Gerrymandering -/

section MultiAgentOntologyDarkSide

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Shared-Ontology Hirshleifer Destruction of Cooperative Surplus (`ℝ`-free,
arbitrary `S > 0`)**:
Exact strategic dual of `DynamicConeBargaining.concept_split_unlocks_bargaining_surplus`:
On a symmetric 2-player state-contingent insurance/trade game over two equally likely states
`Bool` (`true` = Alice lucky, `false` = Bob lucky):
- `NoTrade` gives `(3 * S, 0)` in state `true` and `(0, 3 * S)` in state `false` (average
  `(3 * S / 2, 3 * S / 2)`),
- `Trade` (mutual insurance with cooperative surplus) gives `(2 * S, 2 * S)` in BOTH states.
Then for EVERY `S > 0`:
1. **Under coarse shared ontology `φ_coarse : Bool → Unit` (veil of ignorance):** `Trade`
   **strictly Pareto-dominates** `NoTrade` for BOTH players (`3 * S / 2 < 2 * S`), creating strict
   cooperative IR surplus `S / 2` per player (`S` total)!
2. **Under refined shared ontology `φ_fine = id` (shared concept split reveals state):** in
   **EVERY** fine state `s : Bool`, one player strictly prefers `NoTrade` over `Trade`
   (`2 * S < 3 * S`), so statewise Individual Rationality fails identically in every state,
   destroying the insurance deal and collapsing BOTH players' expected welfare strictly from
   `2 * S` down to `3 * S / 2`! -/
theorem shared_ontology_hirshleifer_destroys_surplus {S : R} (hS : 0 < S) :
    let uNoTrade : Bool → Fin 2 → R := fun s i =>
      match s, i with
      | true, 0 => 3 * S
      | false, 1 => 3 * S
      | _, _ => 0
    let uTrade : Bool → Fin 2 → R := fun _ _ => 2 * S
    let expNoTrade : Fin 2 → R := fun i => (uNoTrade true i + uNoTrade false i) / 2
    let expTrade : Fin 2 → R := fun i => (uTrade true i + uTrade false i) / 2
    -- (1) Veil-of-ignorance coarse shared ontology: `Trade` strictly Pareto-dominates `NoTrade`
    (∀ i : Fin 2, expNoTrade i = 3 * S / 2 ∧ expTrade i = 2 * S ∧ expNoTrade i < expTrade i) ∧
    -- (2) Shared concept split (`Bool` revealed): `Trade` violates IR in EVERY fine state!
    (∀ s : Bool, ∃ i : Fin 2, uTrade s i < uNoTrade s i) := by
  intro uNoTrade uTrade expNoTrade expTrade
  refine ⟨fun i => ?_, fun s => ?_⟩
  · fin_cases i
    · refine ⟨by simp [expNoTrade, uNoTrade], by simp [expTrade, uTrade], ?_⟩
      simp [expNoTrade, expTrade, uNoTrade, uTrade]; linarith
    · refine ⟨by simp [expNoTrade, uNoTrade], by simp [expTrade, uTrade], ?_⟩
      simp [expNoTrade, expTrade, uNoTrade, uTrade]; linarith
  · cases s
    · exact ⟨1, by simp [uTrade, uNoTrade]; linarith⟩
    · exact ⟨0, by simp [uTrade, uNoTrade]; linarith⟩

/-- 3-player payoff matrix parameterized by coalition `{1, 2}`'s side-trade payoff `b`:
action `1` = Grand Cooperation `(2, 2, 2)`, `{1, 2}` playing `(0, 0)` = coalition side-trade
`(0, b, b)` regardless of Player `0`'s action, and miscoordination = `(0, 0, 0)`. -/
def gerryPayoff (b : R) (x : ∀ _ : Fin 3, Fin 2) : Fin 3 → R :=
  if x 1 = 0 ∧ x 2 = 0 then ![0, b, b]
  else if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then ![2, 2, 2]
  else ![0, 0, 0]

/-- Concrete 3-player strategic game with side-trade payoff `b`. -/
abbrev gerryNGame (b : R) : NPlayerGame 3 R where
  A := fun _ => Fin 2
  U := gerryPayoff b

/-- Unrefined 3-player incomplete-cone game `G_coarse`: coalition `{1, 2}`'s side-trade fiber is
unrefined over `{false ↦ 0, true ↦ 5 / 2}`, while Player `0` has fixed utility. -/
def gerryCoarseGame (R : Type*) [Field R] : NPlayerConeGame 3 R where
  A := fun _ => Fin 2
  ι := fun _ => Bool
  U := fun i κ x =>
    if i = 0 then gerryPayoff (0 : R) x 0
    else gerryPayoff (if κ then (5 / 2 : R) else (0 : R)) x i

/-- Gerrymandered 3-player game `G_gerry`: coalition `{1, 2}` privately refines ONLY their own
side-trade fiber (`{false, true} → {true}`), leaving Player `0`'s ontology and utility function
100% identical! -/
def gerryRefinedGame (R : Type*) [Field R] : NPlayerConeGame 3 R where
  A := fun _ => Fin 2
  ι := fun _ => Unit
  U := fun i _ x => gerryPayoff (5 / 2 : R) x i

private lemma gerryCoarseGame_cautiousGame_eq :
    (gerryCoarseGame R).cautiousGame = gerryNGame (0 : R) := by
  unfold NPlayerConeGame.cautiousGame gerryCoarseGame gerryNGame
  congr 1
  funext x i
  fin_cases i
  · change finMin (fun _ : Bool => gerryPayoff (0 : R) x 0) = gerryPayoff (0 : R) x 0
    exact finMin_const _
  · change finMin (fun b : Bool => gerryPayoff (if b then (5 / 2 : R) else 0) x 1) =
      gerryPayoff (0 : R) x 1
    refine le_antisymm
      (finMin_le (fun b : Bool => gerryPayoff (if b then (5 / 2 : R) else 0) x 1) false) ?_
    rw [le_finMin_iff]
    intro b
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact le_rfl
    · unfold gerryPayoff; split_ifs <;> norm_num
  · change finMin (fun b : Bool => gerryPayoff (if b then (5 / 2 : R) else 0) x 2) =
      gerryPayoff (0 : R) x 2
    refine le_antisymm
      (finMin_le (fun b : Bool => gerryPayoff (if b then (5 / 2 : R) else 0) x 2) false) ?_
    rw [le_finMin_iff]
    intro b
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact le_rfl
    · unfold gerryPayoff; split_ifs <;> norm_num

omit [IsStrictOrderedRing R] in
private lemma gerryRefinedGame_cautiousGame_eq :
    (gerryRefinedGame R).cautiousGame = gerryNGame (5 / 2 : R) := by
  unfold NPlayerConeGame.cautiousGame gerryRefinedGame gerryNGame
  congr 1

/-- **`n = 3` Coalitional Concept Gerrymandering Theorem (`ℝ`-free over any ordered field `R`)**:
Directly using `NPlayerConeGame`, `cautiousAlphaMaximin`, `InCautiousAlphaCore`, and
`cautiousRoseVal`:
When coalition `{1, 2}` privately refines ONLY its own side-trade fiber (`gerryCoarseGame →
gerryRefinedGame`), leaving Player `0`'s ontology, action space, and utility function **100%
identical** across every action profile:
1. **Unchanged Player `0` payoff & unchanged grand-coalition total `6`:**
   `∀ x, (gerryCoarseGame R).cautiousGame.U x 0 = (gerryRefinedGame R).cautiousGame.U x 0` AND
   `cautiousAlphaMaximin (gerryCoarseGame R) Finset.univ = 6` AND
   `cautiousAlphaMaximin (gerryRefinedGame R) Finset.univ = 6`.
2. **Before gerrymandering (`gerryCoarseGame`):** coalition `{1, 2}` has cautious side-trade
   value `0`, symmetric grand cooperation `(2, 2, 2)` lies in `InCautiousAlphaCore`, and Player `0`
   receives `cautiousRoseVal = 2`.
3. **After selective private refinement by `{1, 2}` (`gerryRefinedGame`):**
   - `cautiousAlphaMaximin` of `{1, 2}` jumps **`0 → 5`**,
   - Coalition `{1, 2}` **strictly blocks** `(2, 2, 2)` (`¬ InCautiousAlphaCore`),
   - **EVERY** allocation `pay` in `InCautiousAlphaCore (gerryRefinedGame R)` squeezes Player `0`
     down to **`pay 0 ≤ 1 < 2`** (extracting ≥ 50% of Player `0`'s share!), AND
   - Player `0`'s `cautiousRoseVal` drops strictly from **`2` down to `4 / 3`**, simultaneously
     ejecting `cautiousRoseVal (gerryRefinedGame R)` out of `InCautiousAlphaCore` (`14 / 3 < 5`)! -/
theorem threePlayer_coalitional_concept_gerrymandering :
    let S12 : Finset (Fin 3) := {1, 2}
    -- (1) Player 0's cautious payoff is identically unchanged on every action profile
    (∀ x : Fin 3 → Fin 2,
      (gerryNGame (0 : R)).U x 0 = (gerryNGame (5 / 2 : R)).U x 0) ∧
    -- (2) Before gerrymandering: grand total 6, `{1,2}` block = 0, `(2,2,2)` in cautious α-core,
    --     and Player 0 gets `cautiousRoseVal = 2`
    (cautiousAlphaMaximin (gerryCoarseGame R) Finset.univ = 6 ∧
     cautiousAlphaMaximin (gerryCoarseGame R) S12 = 0 ∧
     InCautiousAlphaCore (gerryCoarseGame R) (fun _ => 2) ∧
     cautiousRoseVal (gerryCoarseGame R) 0 = 2) ∧
    -- (3) After `{1,2}` private gerrymandering: grand total STILL 6, `{1,2}` block jumps to 5,
    --     `(2,2,2)` is blocked, every α-core payoff gives Player 0 ≤ 1 < 2, Player 0's
    --     `cautiousRoseVal` drops `2 → 4 / 3`, and `cautiousRoseVal` is itself blocked!
    (cautiousAlphaMaximin (gerryRefinedGame R) Finset.univ = 6 ∧
     cautiousAlphaMaximin (gerryRefinedGame R) S12 = 5 ∧
     ¬ InCautiousAlphaCore (gerryRefinedGame R) (fun _ => 2) ∧
     (∀ pay : Fin 3 → R, InCautiousAlphaCore (gerryRefinedGame R) pay → pay 0 ≤ 1) ∧
     cautiousRoseVal (gerryRefinedGame R) 0 = 4 / 3 ∧
     ¬ InCautiousAlphaCore (gerryRefinedGame R) (cautiousRoseVal (gerryRefinedGame R))) := by
  intro S12
  have hGc_eq := gerryCoarseGame_cautiousGame_eq (R := R)
  have hGg_eq := gerryRefinedGame_cautiousGame_eq (R := R)
  -- Rewrite all cautious-game terms to `gerryNGame 0` and `gerryNGame (5 / 2)`
  unfold cautiousAlphaMaximin InCautiousAlphaCore cautiousRoseVal
  rw [hGc_eq, hGg_eq]
  have hU0_eq : ∀ x : Fin 3 → Fin 2,
      (gerryNGame (0 : R)).U x 0 = (gerryNGame (5 / 2 : R)).U x 0 := fun x => by
    change gerryPayoff (0 : R) x 0 = gerryPayoff (5 / 2 : R) x 0
    unfold gerryPayoff
    split_ifs <;> rfl
  have hsum_le6 : ∀ (b : R), b ≤ 5 / 2 → ∀ x : Fin 3 → Fin 2,
      (∑ i : Fin 3, gerryPayoff b x i) ≤ 6 := fun b hb x => by
    rw [Fin.sum_univ_three]
    unfold gerryPayoff
    split_ifs
    · norm_num; linarith
    · norm_num
    · norm_num
  -- `alphaMaximin` for `gerryNGame 0`
  have hGc_univ : alphaMaximin (gerryNGame (0 : R)) Finset.univ = 6 := by
    rw [alphaMaximin_univ]
    refine le_antisymm ?_ ?_
    · rw [finMax_le_iff]; intro x; exact hsum_le6 0 (by norm_num) x
    · refine le_trans ?_ (le_finMax (fun x : Fin 3 → Fin 2 =>
          ∑ i : Fin 3, (gerryNGame (0 : R)).U x i) (fun _ => (1 : Fin 2)))
      rw [Fin.sum_univ_three]
      change (6 : R) ≤ gerryPayoff 0 (fun _ => 1) 0 + gerryPayoff 0 (fun _ => 1) 1 +
        gerryPayoff 0 (fun _ => 1) 2
      unfold gerryPayoff; simp; norm_num
  have hGc_proper : ∀ S : Finset (Fin 3), S ≠ Finset.univ →
      alphaMaximin (gerryNGame (0 : R)) S = 0 := by
    intro S hne
    unfold alphaMaximin
    refine le_antisymm ?_ ?_
    · rw [finMax_le_iff]; intro xS
      have hne_c : Sᶜ.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
        exact hne h
      obtain ⟨j₀, hj₀⟩ := hne_c
      let xC : (i : {i // i ∉ S}) → Fin 2 := fun _ => 0
      refine le_trans (finMin_le _ xC) ?_
      have hzero : ∀ i ∈ S,
          (gerryNGame (0 : R)).U (combineProfile (gerryNGame (0 : R)) S xS xC) i = 0 :=
        fun i _ => by
        change gerryPayoff (0 : R) (combineProfile (gerryNGame (0 : R)) S xS xC) i = 0
        have hact0 : combineProfile (gerryNGame (0 : R)) S xS xC j₀ = 0 := by
          unfold combineProfile
          have hnot : j₀ ∉ S := Finset.mem_compl.mp hj₀
          simp [hnot, xC]
        have hnot111 : ¬ (combineProfile (gerryNGame (0 : R)) S xS xC 0 = 1 ∧
            combineProfile (gerryNGame (0 : R)) S xS xC 1 = 1 ∧
            combineProfile (gerryNGame (0 : R)) S xS xC 2 = 1) := by
          intro ⟨h0, h1, h2⟩
          fin_cases j₀ <;> simp_all
        unfold gerryPayoff
        by_cases h1 : combineProfile (gerryNGame (0 : R)) S xS xC 1 = 0 ∧
            combineProfile (gerryNGame (0 : R)) S xS xC 2 = 0
        · simp only [h1, and_self, ↓reduceIte]
          fin_cases i <;> rfl
        · simp only [h1, ↓reduceIte, hnot111]
          fin_cases i <;> rfl
      rw [Finset.sum_eq_zero hzero]
    · refine le_trans ?_ (le_finMax _ (fun _ => (0 : Fin 2)))
      rw [le_finMin_iff]; intro xC
      refine Finset.sum_nonneg fun i _ => ?_
      change 0 ≤ gerryPayoff (0 : R) (combineProfile (gerryNGame (0 : R)) S (fun _ => 0) xC) i
      unfold gerryPayoff; split_ifs <;> (fin_cases i <;> norm_num)
  have hGc_S12 : alphaMaximin (gerryNGame (0 : R)) S12 = 0 :=
    hGc_proper S12 (by decide)
  have hGc_core : InAlphaCore (gerryNGame (0 : R)) (fun _ => 2) := by
    refine ⟨?_, ?_⟩
    · rw [Fin.sum_univ_three, ← alphaMaximin_univ, hGc_univ]; norm_num
    · intro S
      by_cases hU : S = Finset.univ
      · subst hU; rw [Fin.sum_univ_three, hGc_univ]; norm_num
      · rw [hGc_proper S hU]; exact Finset.sum_nonneg fun _ _ => by norm_num
  -- `alphaMaximin` for `gerryNGame (5 / 2)`
  have hGg_univ : alphaMaximin (gerryNGame (5 / 2 : R)) Finset.univ = 6 := by
    rw [alphaMaximin_univ]
    refine le_antisymm ?_ ?_
    · rw [finMax_le_iff]; intro x; exact hsum_le6 (5 / 2) le_rfl x
    · refine le_trans ?_ (le_finMax (fun x : Fin 3 → Fin 2 =>
          ∑ i : Fin 3, (gerryNGame (5 / 2 : R)).U x i) (fun _ => (1 : Fin 2)))
      rw [Fin.sum_univ_three]
      change (6 : R) ≤ gerryPayoff (5 / 2) (fun _ => 1) 0 + gerryPayoff (5 / 2) (fun _ => 1) 1 +
        gerryPayoff (5 / 2) (fun _ => 1) 2
      unfold gerryPayoff; simp; norm_num
  have hGg_S12 : alphaMaximin (gerryNGame (5 / 2 : R)) S12 = 5 := by
    unfold alphaMaximin
    refine le_antisymm ?_ ?_
    · rw [finMax_le_iff]; intro xS
      let xC : (i : {i // i ∉ S12}) → Fin 2 := fun _ => 0
      refine le_trans (finMin_le _ xC) ?_
      have h0 : combineProfile (gerryNGame (5 / 2 : R)) S12 xS xC 0 = 0 := by
        unfold combineProfile
        have hnot : (0 : Fin 3) ∉ S12 := by decide
        simp [hnot, xC]
      have hsum_eq :
          ∑ i ∈ S12, (gerryNGame (5 / 2 : R)).U
              (combineProfile (gerryNGame (5 / 2 : R)) S12 xS xC) i =
          gerryPayoff (5 / 2 : R) (combineProfile (gerryNGame (5 / 2 : R)) S12 xS xC) 1 +
          gerryPayoff (5 / 2 : R) (combineProfile (gerryNGame (5 / 2 : R)) S12 xS xC) 2 := by
        change ∑ i ∈ ({1, 2} : Finset (Fin 3)),
            (gerryNGame (5 / 2 : R)).U
              (combineProfile (gerryNGame (5 / 2 : R)) S12 xS xC) i = _
        rw [Finset.sum_pair (by decide)]
      rw [hsum_eq]
      unfold gerryPayoff
      split_ifs with h1 h2
      · norm_num
      · exfalso
        have hne : (0 : Fin 2) ≠ 1 := by decide
        exact hne (h0.symm.trans h2.1)
      · norm_num
    · refine le_trans ?_ (le_finMax _ (fun _ => (0 : Fin 2)))
      rw [le_finMin_iff]; intro xC
      have h1 : combineProfile (gerryNGame (5 / 2 : R)) S12 (fun _ => (0 : Fin 2)) xC 1 = 0 := by
        unfold combineProfile
        have hm : (1 : Fin 3) ∈ S12 := by decide
        simp [hm]
      have h2 : combineProfile (gerryNGame (5 / 2 : R)) S12 (fun _ => (0 : Fin 2)) xC 2 = 0 := by
        unfold combineProfile
        have hm : (2 : Fin 3) ∈ S12 := by decide
        simp [hm]
      have hsum_eq : ∑ i ∈ S12,
            (gerryNGame (5 / 2 : R)).U
              (combineProfile (gerryNGame (5 / 2 : R)) S12 (fun _ => 0) xC) i =
          gerryPayoff (5 / 2 : R)
            (combineProfile (gerryNGame (5 / 2 : R)) S12 (fun _ => 0) xC) 1 +
          gerryPayoff (5 / 2 : R)
            (combineProfile (gerryNGame (5 / 2 : R)) S12 (fun _ => 0) xC) 2 := by
        change ∑ i ∈ ({1, 2} : Finset (Fin 3)),
            (gerryNGame (5 / 2 : R)).U
              (combineProfile (gerryNGame (5 / 2 : R)) S12 (fun _ => 0) xC) i = _
        rw [Finset.sum_pair (by decide)]
      rw [hsum_eq]
      unfold gerryPayoff
      simp only [h1, h2, and_self, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hGg_not_core : ¬ InAlphaCore (gerryNGame (5 / 2 : R)) (fun _ => 2) := by
    intro hc
    have hblk := hc.2 S12
    have hs : ∑ i ∈ S12, (2 : R) = 4 := by
      have : S12 = {1, 2} := rfl
      rw [this, Finset.sum_pair (by decide)]; norm_num
    rw [hs, hGg_S12] at hblk
    linarith
  have hGg_squeeze : ∀ pay : Fin 3 → R, InAlphaCore (gerryNGame (5 / 2 : R)) pay → pay 0 ≤ 1 := by
    intro pay hc
    have htot := hc.1
    have hblk := hc.2 S12
    rw [Fin.sum_univ_three, ← alphaMaximin_univ, hGg_univ] at htot
    have hs : ∑ i ∈ S12, pay i = pay 1 + pay 2 := by
      have : S12 = {1, 2} := rfl
      rw [this, Finset.sum_pair (by decide)]
    rw [hs, hGg_S12] at hblk
    linarith
  -- Compute `roseVal (gerryNGame 0) 0 = 2` via `roseVal_symmetric` + `roseVal_pareto`
  have hGc_rose : roseVal (gerryNGame (0 : R)) 0 = 2 := by
    have heff := roseVal_pareto (gerryNGame (0 : R)) (by omega)
    have hmax6 : finMax (fun x => ∑ i : Fin 3, (gerryNGame (0 : R)).U x i) = 6 := by
      rw [← alphaMaximin_univ]; exact hGc_univ
    have hsym : ∀ τ : Equiv.Perm (Fin 3), ∀ i : Fin 3,
        roseVal (gerryNGame (0 : R)) (τ i) = roseVal (gerryNGame (0 : R)) i := by
      intro τ i
      refine roseVal_symmetric (gerryNGame (0 : R)) τ (fun _ => Equiv.refl (Fin 2))
        (fun x k => ?_) i
      change gerryPayoff (0 : R) (fun j => x (τ.symm j)) (τ k) = gerryPayoff (0 : R) x k
      have hsimp : ∀ (y : Fin 3 → Fin 2) (m : Fin 3), gerryPayoff (0 : R) y m =
          if y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1 then 2 else 0 := fun y m => by
        unfold gerryPayoff
        by_cases h1 : y 1 = 0 ∧ y 2 = 0
        · have hnot : ¬ (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1) := by
            rintro ⟨_, ha, _⟩; rw [h1.1] at ha; exact absurd ha (by decide)
          simp only [hnot, ↓reduceIte]
          simp only [h1, and_self, ↓reduceIte]
          fin_cases m <;> rfl
        · by_cases h2 : y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1
          · simp only [h2]
            fin_cases m <;> rfl
          · simp only [h1, h2, ↓reduceIte]
            fin_cases m <;> rfl
      rw [hsimp, hsimp]
      have hall : (x (τ.symm 0) = 1 ∧ x (τ.symm 1) = 1 ∧ x (τ.symm 2) = 1) ↔
          (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1) := by
        constructor
        · rintro ⟨h0, h1, h2⟩
          have hfor : ∀ m : Fin 3, x m = 1 := fun m => by
            rw [← τ.symm_apply_apply m]
            generalize τ m = a
            fin_cases a <;> assumption
          exact ⟨hfor 0, hfor 1, hfor 2⟩
        · rintro ⟨h0, h1, h2⟩
          have hfor : ∀ m : Fin 3, x (τ.symm m) = 1 := fun m => by
            generalize τ.symm m = a
            fin_cases a <;> assumption
          exact ⟨hfor 0, hfor 1, hfor 2⟩
      simp [hall]
    have h1 : roseVal (gerryNGame (0 : R)) 1 = roseVal (gerryNGame (0 : R)) 0 := by
      simpa using hsym (Equiv.swap 0 1) 0
    have h2 : roseVal (gerryNGame (0 : R)) 2 = roseVal (gerryNGame (0 : R)) 0 := by
      simpa using hsym (Equiv.swap 0 2) 0
    rw [Fin.sum_univ_three, hmax6] at heff
    linarith
  -- Compute `roseVal (gerryNGame (5 / 2)) 0 = 4 / 3` using rank-by-rank closed forms (fast!)
  have hGg_rose : roseVal (gerryNGame (5 / 2 : R)) 0 = 4 / 3 := by
    have hfin2 : ∀ (f : Fin 2 → R), finMax f = max (f 0) (f 1) := fun f =>
      le_antisymm (finMax_le_iff.mpr fun a => by fin_cases a <;> simp)
        (max_le (le_finMax f 0) (le_finMax f 1))
    have hGg_max6 : finMax (fun x => ∑ i : Fin 3, (gerryNGame (5 / 2 : R)).U x i) = 6 := by
      rw [← alphaMaximin_univ]; exact hGg_univ
    let σ012 : Equiv.Perm (Fin 3) := 1
    let σ102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let σ201 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
    let σ210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let σ021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let σ120 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have huniv3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {σ012, σ102, σ201, σ210, σ021, σ120} := by decide
    have hprefix3 : ∀ σ : Equiv.Perm (Fin 3),
        prefixMax (gerryNGame (5 / 2 : R)) σ 3 = 6 := fun σ => by
      rw [prefixMax_top (gerryNGame (5 / 2 : R)) σ (by omega), hGg_max6]
    have hprefix0 : ∀ σ : Equiv.Perm (Fin 3),
        prefixMax (gerryNGame (5 / 2 : R)) σ 0 = 0 := fun σ => by simp [prefixMax]
    -- Helper: simplify `contextValAux` rank 0, 1, 2 cleanly via equation lemmas
    have hctx0 : ∀ (σ : Equiv.Perm (Fin 3)) (a : ℕ) (x : Fin 3 → Fin 2),
        contextValAux (gerryNGame (5 / 2 : R)) σ a 0 (by omega) x =
        max (∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
              gerryPayoff (5 / 2 : R) (Function.update x (σ 2) (0 : Fin 2)) (σ k))
            (∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
              gerryPayoff (5 / 2 : R) (Function.update x (σ 2) (1 : Fin 2)) (σ k)) :=
      fun σ a x => by
        rw [contextValAux]
        exact hfin2 _
    have hctx1 : ∀ (σ : Equiv.Perm (Fin 3)) (a : ℕ) (x : Fin 3 → Fin 2),
        contextValAux (gerryNGame (5 / 2 : R)) σ a 1 (by omega) x =
        max (contextValAux (gerryNGame (5 / 2 : R)) σ a 0 (by omega)
              (Function.update x (σ 1) (0 : Fin 2)) -
             contextValAux (gerryNGame (5 / 2 : R)) σ 2 0 (by omega)
              (Function.update x (σ 1) (0 : Fin 2)))
            (contextValAux (gerryNGame (5 / 2 : R)) σ a 0 (by omega)
              (Function.update x (σ 1) (1 : Fin 2)) -
             contextValAux (gerryNGame (5 / 2 : R)) σ 2 0 (by omega)
              (Function.update x (σ 1) (1 : Fin 2))) := fun σ a x => by
      rw [contextValAux]
      exact hfin2 _
    have hctx2 : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin 2),
        contextValAux (gerryNGame (5 / 2 : R)) σ 0 2 (by omega) x =
        max (contextValAux (gerryNGame (5 / 2 : R)) σ 0 1 (by omega)
              (Function.update x (σ 0) (0 : Fin 2)) -
             contextValAux (gerryNGame (5 / 2 : R)) σ 1 1 (by omega)
              (Function.update x (σ 0) (0 : Fin 2)))
            (contextValAux (gerryNGame (5 / 2 : R)) σ 0 1 (by omega)
              (Function.update x (σ 0) (1 : Fin 2)) -
             contextValAux (gerryNGame (5 / 2 : R)) σ 1 1 (by omega)
              (Function.update x (σ 0) (1 : Fin 2))) := fun σ x => by
      rw [contextValAux]
      exact hfin2 _
    -- Concrete evaluation of each permutation on `0, 1, 2`
    have hσ012 : σ012 0 = 0 ∧ σ012 1 = 1 ∧ σ012 2 = 2 := by decide
    have hσ021 : σ021 0 = 0 ∧ σ021 1 = 2 ∧ σ021 2 = 1 := by decide
    have hσ102 : σ102 0 = 1 ∧ σ102 1 = 0 ∧ σ102 2 = 2 := by decide
    have hσ201 : σ201 0 = 2 ∧ σ201 1 = 0 ∧ σ201 2 = 1 := by decide
    have hσ120 : σ120 0 = 1 ∧ σ120 1 = 2 ∧ σ120 2 = 0 := by decide
    have hσ210 : σ210 0 = 2 ∧ σ210 1 = 1 ∧ σ210 2 = 0 := by decide
    -- Fast 2-case rank-1 evaluator using `contextValAux_congr_prefix` (depends ONLY on `x (σ 0)`!)
    have hr1_eq : ∀ (σ : Equiv.Perm (Fin 3)) (a : ℕ) (x : Fin 3 → Fin 2),
        contextValAux (gerryNGame (5 / 2 : R)) σ a 1 (by omega) x =
        contextValAux (gerryNGame (5 / 2 : R)) σ a 1 (by omega)
          (Function.update (fun _ : Fin 3 => (0 : Fin 2)) (σ 0) (x (σ 0))) :=
      fun σ a x => contextValAux_congr_prefix (gerryNGame (5 / 2 : R)) σ 1 (by omega) a x _
        fun k hk => by
          have hk0 : k = 0 := Fin.ext (by omega)
          subst hk0
          simp
    have h_012_r1_0 : ∀ x : Fin 3 → Fin 2,
        contextValAux (gerryNGame (5 / 2 : R)) σ012 0 1 (by omega) x =
        if x 0 = 1 then 4 else 5 / 2 := fun x => by
      rw [hr1_eq σ012 0 x, hσ012.1]
      generalize x 0 = a
      fin_cases a <;>
        simp [hctx1, hctx0, hσ012.1, hσ012.2.1, hσ012.2.2,
          Fin.sum_univ_three, Finset.sum_filter, gerryPayoff] <;>
        norm_num
    have h_012_r1_1 : ∀ x : Fin 3 → Fin 2,
        contextValAux (gerryNGame (5 / 2 : R)) σ012 1 1 (by omega) x = 5 / 2 := fun x => by
      rw [hr1_eq σ012 1 x, hσ012.1]
      generalize x 0 = a
      fin_cases a <;>
        simp [hctx1, hctx0, hσ012.2.1, hσ012.2.2,
          Fin.sum_univ_three, Finset.sum_filter, gerryPayoff] <;>
        norm_num
    have h_021_r1_0 : ∀ x : Fin 3 → Fin 2,
        contextValAux (gerryNGame (5 / 2 : R)) σ021 0 1 (by omega) x =
        if x 0 = 1 then 4 else 5 / 2 := fun x => by
      rw [hr1_eq σ021 0 x, hσ021.1]
      generalize x 0 = a
      fin_cases a <;>
        simp [hctx1, hctx0, hσ021.1, hσ021.2.1, hσ021.2.2,
          Fin.sum_univ_three, Finset.sum_filter, gerryPayoff] <;>
        norm_num
    have h_021_r1_1 : ∀ x : Fin 3 → Fin 2,
        contextValAux (gerryNGame (5 / 2 : R)) σ021 1 1 (by omega) x = 5 / 2 := fun x => by
      rw [hr1_eq σ021 1 x, hσ021.1]
      generalize x 0 = a
      fin_cases a <;>
        simp [hctx1, hctx0, hσ021.2.1, hσ021.2.2,
          Fin.sum_univ_three, Finset.sum_filter, gerryPayoff] <;>
        norm_num
    have h_102_r1_0 : ∀ x : Fin 3 → Fin 2,
        contextValAux (gerryNGame (5 / 2 : R)) σ102 0 1 (by omega) x =
        if x 1 = 0 then 5 / 2 else 4 := fun x => by
      rw [hr1_eq σ102 0 x, hσ102.1]
      generalize x 1 = a
      fin_cases a <;>
        simp [hctx1, hctx0, hσ102.1, hσ102.2.1, hσ102.2.2,
          Fin.sum_univ_three, Finset.sum_filter, gerryPayoff] <;>
        norm_num
    have h_102_r1_1 : ∀ x : Fin 3 → Fin 2,
        contextValAux (gerryNGame (5 / 2 : R)) σ102 1 1 (by omega) x =
        if x 1 = 0 then 0 else 2 := fun x => by
      rw [hr1_eq σ102 1 x, hσ102.1]
      generalize x 1 = a
      fin_cases a <;>
        simp [hctx1, hctx0, hσ102.2.1, hσ102.2.2,
          Fin.sum_univ_three, Finset.sum_filter, gerryPayoff]
    have h_201_r1_0 : ∀ x : Fin 3 → Fin 2,
        contextValAux (gerryNGame (5 / 2 : R)) σ201 0 1 (by omega) x =
        if x 2 = 0 then 5 / 2 else 4 := fun x => by
      rw [hr1_eq σ201 0 x, hσ201.1]
      generalize x 2 = a
      fin_cases a <;>
        simp [hctx1, hctx0, hσ201.1, hσ201.2.1, hσ201.2.2,
          Fin.sum_univ_three, Finset.sum_filter, gerryPayoff] <;>
        norm_num
    have h_201_r1_1 : ∀ x : Fin 3 → Fin 2,
        contextValAux (gerryNGame (5 / 2 : R)) σ201 1 1 (by omega) x =
        if x 2 = 0 then 0 else 2 := fun x => by
      rw [hr1_eq σ201 1 x, hσ201.1]
      generalize x 2 = a
      fin_cases a <;>
        simp [hctx1, hctx0, hσ201.2.1, hσ201.2.2,
          Fin.sum_univ_three, Finset.sum_filter, gerryPayoff]
    have h_120_r1_0 : ∀ x : Fin 3 → Fin 2,
        contextValAux (gerryNGame (5 / 2 : R)) σ120 0 1 (by omega) x =
        if x 1 = 0 then 5 else 4 := fun x => by
      rw [hr1_eq σ120 0 x, hσ120.1]
      generalize x 1 = a
      fin_cases a
      · simp [hctx1, hctx0, hσ120.1, hσ120.2.1, hσ120.2.2,
          Fin.sum_univ_three, Finset.sum_filter, gerryPayoff]
      · simp [hctx1, hctx0, hσ120.1, hσ120.2.1, hσ120.2.2,
          Fin.sum_univ_three, Finset.sum_filter, gerryPayoff]; norm_num
    have h_210_r1_0 : ∀ x : Fin 3 → Fin 2,
        contextValAux (gerryNGame (5 / 2 : R)) σ210 0 1 (by omega) x =
        if x 2 = 0 then 5 else 4 := fun x => by
      rw [hr1_eq σ210 0 x, hσ210.1]
      generalize x 2 = a
      fin_cases a
      · simp [hctx1, hctx0, hσ210.1, hσ210.2.1, hσ210.2.2,
          Fin.sum_univ_three, Finset.sum_filter, gerryPayoff]
      · simp [hctx1, hctx0, hσ210.1, hσ210.2.1, hσ210.2.2,
          Fin.sum_univ_three, Finset.sum_filter, gerryPayoff]; norm_num
    -- Now every `initVal` collapses in 3 lines!
    have h_012 : initVal (gerryNGame (5 / 2 : R)) σ012 (σ012.symm 0) = 3 / 2 := by
      have hs : σ012.symm 0 = 0 := by decide
      rw [hs]; unfold initVal; change prefixMax (gerryNGame (5 / 2 : R)) σ012 1 -
        prefixMax (gerryNGame (5 / 2 : R)) σ012 0 = 3 / 2
      rw [hprefix0, sub_zero]
      unfold prefixMax; simp only [Nat.zero_lt_one, Nat.one_le_ofNat, and_self,
        ↓reduceDIte, contextVal]
      have hconst : ∀ x : Fin 3 → Fin 2,
          contextValAux (gerryNGame (5 / 2 : R)) σ012 0 2 (by omega) x = 3 / 2 := fun x => by
        rw [hctx2, h_012_r1_0, h_012_r1_0, h_012_r1_1, h_012_r1_1]
        have h0 : σ012 0 = 0 := by decide
        rw [h0]; simp; norm_num
      simp_rw [hconst]; exact finMax_const _
    have h_021 : initVal (gerryNGame (5 / 2 : R)) σ021 (σ021.symm 0) = 3 / 2 := by
      have hs : σ021.symm 0 = 0 := by decide
      rw [hs]; unfold initVal; change prefixMax (gerryNGame (5 / 2 : R)) σ021 1 -
        prefixMax (gerryNGame (5 / 2 : R)) σ021 0 = 3 / 2
      rw [hprefix0, sub_zero]
      unfold prefixMax; simp only [Nat.zero_lt_one, Nat.one_le_ofNat, and_self,
        ↓reduceDIte, contextVal]
      have hconst : ∀ x : Fin 3 → Fin 2,
          contextValAux (gerryNGame (5 / 2 : R)) σ021 0 2 (by omega) x = 3 / 2 := fun x => by
        rw [hctx2, h_021_r1_0, h_021_r1_0, h_021_r1_1, h_021_r1_1]
        have h0 : σ021 0 = 0 := by decide
        rw [h0]; simp; norm_num
      simp_rw [hconst]; exact finMax_const _
    have h_102 : initVal (gerryNGame (5 / 2 : R)) σ102 (σ102.symm 0) = 3 / 2 := by
      have hs : σ102.symm 0 = 1 := by decide
      rw [hs]; unfold initVal
      have hp2 : prefixMax (gerryNGame (5 / 2 : R)) σ102 2 = 4 := by
        unfold prefixMax; simp only [Nat.ofNat_pos, Nat.reduceLeDiff, and_self,
          ↓reduceDIte, contextVal]
        simp_rw [h_102_r1_0]
        refine le_antisymm (finMax_le_iff.mpr fun x => by split_ifs <;> norm_num) ?_
        refine le_trans ?_ (le_finMax (fun x : Fin 3 → Fin 2 => if x 1 = 0 then (5 / 2 : R) else 4)
          (fun _ => 1))
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, le_rfl]
      have hp1 : prefixMax (gerryNGame (5 / 2 : R)) σ102 1 = 5 / 2 := by
        unfold prefixMax; simp only [Nat.zero_lt_one, Nat.one_le_ofNat, and_self,
          ↓reduceDIte, contextVal]
        have hconst : ∀ x : Fin 3 → Fin 2,
            contextValAux (gerryNGame (5 / 2 : R)) σ102 0 2 (by omega) x = 5 / 2 := fun x => by
          rw [hctx2, h_102_r1_0, h_102_r1_0, h_102_r1_1, h_102_r1_1]
          have h0 : σ102 0 = 1 := by decide
          rw [h0]; simp; norm_num
        simp_rw [hconst]; exact finMax_const _
      change prefixMax (gerryNGame (5 / 2 : R)) σ102 2 -
        prefixMax (gerryNGame (5 / 2 : R)) σ102 1 = 3 / 2
      rw [hp2, hp1]; norm_num
    have h_201 : initVal (gerryNGame (5 / 2 : R)) σ201 (σ201.symm 0) = 3 / 2 := by
      have hs : σ201.symm 0 = 1 := by decide
      rw [hs]; unfold initVal
      have hp2 : prefixMax (gerryNGame (5 / 2 : R)) σ201 2 = 4 := by
        unfold prefixMax; simp only [Nat.ofNat_pos, Nat.reduceLeDiff, and_self,
          ↓reduceDIte, contextVal]
        simp_rw [h_201_r1_0]
        refine le_antisymm (finMax_le_iff.mpr fun x => by split_ifs <;> norm_num) ?_
        refine le_trans ?_ (le_finMax (fun x : Fin 3 → Fin 2 => if x 2 = 0 then (5 / 2 : R) else 4)
          (fun _ => 1))
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, le_rfl]
      have hp1 : prefixMax (gerryNGame (5 / 2 : R)) σ201 1 = 5 / 2 := by
        unfold prefixMax; simp only [Nat.zero_lt_one, Nat.one_le_ofNat, and_self,
          ↓reduceDIte, contextVal]
        have hconst : ∀ x : Fin 3 → Fin 2,
            contextValAux (gerryNGame (5 / 2 : R)) σ201 0 2 (by omega) x = 5 / 2 := fun x => by
          rw [hctx2, h_201_r1_0, h_201_r1_0, h_201_r1_1, h_201_r1_1]
          have h0 : σ201 0 = 2 := by decide
          rw [h0]; simp; norm_num
        simp_rw [hconst]; exact finMax_const _
      change prefixMax (gerryNGame (5 / 2 : R)) σ201 2 -
        prefixMax (gerryNGame (5 / 2 : R)) σ201 1 = 3 / 2
      rw [hp2, hp1]; norm_num
    have h_120 : initVal (gerryNGame (5 / 2 : R)) σ120 (σ120.symm 0) = 1 := by
      have hs : σ120.symm 0 = 2 := by decide
      rw [hs]; unfold initVal
      have hp2 : prefixMax (gerryNGame (5 / 2 : R)) σ120 2 = 5 := by
        unfold prefixMax; simp only [Nat.ofNat_pos, Nat.reduceLeDiff, and_self,
          ↓reduceDIte, contextVal]
        simp_rw [h_120_r1_0]
        refine le_antisymm (finMax_le_iff.mpr fun x => by split_ifs <;> norm_num) ?_
        refine le_trans ?_ (le_finMax (fun x : Fin 3 → Fin 2 => if x 1 = 0 then (5 : R) else 4)
          (fun _ => 0))
        simp only [↓reduceIte, le_rfl]
      change prefixMax (gerryNGame (5 / 2 : R)) σ120 3 -
        prefixMax (gerryNGame (5 / 2 : R)) σ120 2 = 1
      rw [hprefix3, hp2]; norm_num
    have h_210 : initVal (gerryNGame (5 / 2 : R)) σ210 (σ210.symm 0) = 1 := by
      have hs : σ210.symm 0 = 2 := by decide
      rw [hs]; unfold initVal
      have hp2 : prefixMax (gerryNGame (5 / 2 : R)) σ210 2 = 5 := by
        unfold prefixMax; simp only [Nat.ofNat_pos, Nat.reduceLeDiff, and_self,
          ↓reduceDIte, contextVal]
        simp_rw [h_210_r1_0]
        refine le_antisymm (finMax_le_iff.mpr fun x => by split_ifs <;> norm_num) ?_
        refine le_trans ?_ (le_finMax (fun x : Fin 3 → Fin 2 => if x 2 = 0 then (5 : R) else 4)
          (fun _ => 0))
        simp only [↓reduceIte, le_rfl]
      change prefixMax (gerryNGame (5 / 2 : R)) σ210 3 -
        prefixMax (gerryNGame (5 / 2 : R)) σ210 2 = 1
      rw [hprefix3, hp2]; norm_num
    unfold roseVal
    rw [huniv3]
    have hm1 : σ012 ∉ ({σ102, σ201, σ210, σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
    have hm2 : σ102 ∉ ({σ201, σ210, σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
    have hm3 : σ201 ∉ ({σ210, σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
    have hm4 : σ210 ∉ ({σ021, σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
    have hm5 : σ021 ∉ ({σ120} : Finset (Equiv.Perm (Fin 3))) := by decide
    simp only [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
      Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton]
    rw [h_012, h_102, h_201, h_210, h_021, h_120]
    norm_num
  have hGg_rose_blocked :
      ¬ InAlphaCore (gerryNGame (5 / 2 : R)) (roseVal (gerryNGame (5 / 2 : R))) := by
    intro hc
    have h0 := hGg_squeeze (roseVal (gerryNGame (5 / 2 : R))) hc
    rw [hGg_rose] at h0
    linarith
  exact ⟨hU0_eq, ⟨hGc_univ, hGc_S12, hGc_core, hGc_rose⟩,
    ⟨hGg_univ, hGg_S12, hGg_not_core, hGg_squeeze, hGg_rose, hGg_rose_blocked⟩⟩

/-- **General `n`-Player Asymmetric Private-Refinement & Coalitional Gerrymandering Bounds
(`ℝ`-free)**:
For ANY `n`-player strategic game shifting from pre-refinement cautious payoffs `U_c` to
post-refinement cautious payoffs `U_r` when coalition `S : Finset (Fin n)` selectively refines
its private ontology fibers (`0 ≤ Δ j`, `∀ j ∉ S, Δ j = 0`, and
`U_c x j ≤ U_r x j ≤ U_c x j + Δ j`):
1. **Exact Coalitional Outside-Option Shift Cap:** for EVERY coalition `T : Finset (Fin n)`:
   `alphaMaximin Gc T ≤ alphaMaximin Gr T ∧ alphaMaximin Gr T ≤ alphaMaximin Gc T + ∑ j ∈ T, Δ j`,
   and for every bystander coalition `T` disjoint from `S`, `alphaMaximin Gr T = alphaMaximin Gc T`!
2. **Exact Bystander Core-Squeeze Inequality:** EVERY `pay ∈ InAlphaCore Gr` caps the collective
   payoff of non-coalition bystanders `Sᶜ` at `alphaMaximin Gr Finset.univ - alphaMaximin Gr S`!
3. **Heterogeneous ROSE Distortion Cap (Directly invoking `roseVal_heterogeneous_lipschitz`):**
   for EVERY player `i : Fin n` (including unrefined bystanders `i ∉ S`!),
   `|roseVal Gr i - roseVal Gc i| ≤ (2 : R) ^ n * ∑ j ∈ S, Δ j`! -/
theorem general_nPlayer_coalitional_refinement_bounds {n : ℕ}
    (A : Fin n → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U_c U_r : (∀ i, A i) → Fin n → R) (S : Finset (Fin n)) (Δ : Fin n → R)
    (hΔ_nn : ∀ j, 0 ≤ Δ j) (hΔ_out : ∀ j, j ∉ S → Δ j = 0)
    (hlo : ∀ x j, U_c x j ≤ U_r x j) (hhi : ∀ x j, U_r x j ≤ U_c x j + Δ j) :
    let Gc : NPlayerGame n R := ⟨A, U_c⟩
    let Gr : NPlayerGame n R := ⟨A, U_r⟩
    (∀ T : Finset (Fin n),
      alphaMaximin Gc T ≤ alphaMaximin Gr T ∧
      alphaMaximin Gr T ≤ alphaMaximin Gc T + ∑ j ∈ T, Δ j) ∧
    (∀ T : Finset (Fin n), Disjoint T S → alphaMaximin Gr T = alphaMaximin Gc T) ∧
    (∀ pay : Fin n → R, InAlphaCore Gr pay →
      ∑ i ∈ Sᶜ, pay i ≤ alphaMaximin Gr Finset.univ - alphaMaximin Gr S) ∧
    (∀ i : Fin n, |roseVal Gr i - roseVal Gc i| ≤ (2 : R) ^ n * ∑ j ∈ S, Δ j) := by
  intro Gc Gr
  have hT_bounds : ∀ T : Finset (Fin n),
      alphaMaximin Gc T ≤ alphaMaximin Gr T ∧
      alphaMaximin Gr T ≤ alphaMaximin Gc T + ∑ j ∈ T, Δ j := fun T => by
    constructor
    · unfold alphaMaximin
      rw [finMax_le_iff]; intro xS
      refine le_trans ?_ (le_finMax _ xS)
      rw [le_finMin_iff]; intro xC
      refine le_trans (finMin_le _ xC) ?_
      exact Finset.sum_le_sum fun j _ => hlo (combineProfile Gc T xS xC) j
    · unfold alphaMaximin
      rw [finMax_le_iff]; intro xS
      have hle_c : finMin (fun xC => ∑ j ∈ T, Gc.U (combineProfile Gc T xS xC) j) ≤
          finMax (fun yS => finMin (fun xC => ∑ j ∈ T, Gc.U (combineProfile Gc T yS xC) j)) :=
        le_finMax (fun yS => finMin (fun xC => ∑ j ∈ T, Gc.U (combineProfile Gc T yS xC) j)) xS
      have hmin_le :
          finMin (fun xC => ∑ j ∈ T, Gr.U (combineProfile Gr T xS xC) j) ≤
          finMin (fun xC => ∑ j ∈ T, Gc.U (combineProfile Gc T xS xC) j) + ∑ j ∈ T, Δ j := by
        obtain ⟨xC_min, hxC⟩ :=
          finMin_exists (fun xC => ∑ j ∈ T, Gc.U (combineProfile Gc T xS xC) j)
        have h1 := finMin_le (fun xC => ∑ j ∈ T, Gr.U (combineProfile Gr T xS xC) j) xC_min
        have h2 : ∑ j ∈ T, Gr.U (combineProfile Gr T xS xC_min) j ≤
            (∑ j ∈ T, Gc.U (combineProfile Gc T xS xC_min) j) + ∑ j ∈ T, Δ j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => hhi (combineProfile Gc T xS xC_min) j
        linarith
      linarith
  have hdisj : ∀ T : Finset (Fin n), Disjoint T S → alphaMaximin Gr T = alphaMaximin Gc T :=
    fun T hdis => by
      have hsum0 : ∑ j ∈ T, Δ j = 0 :=
        Finset.sum_eq_zero fun j hj => hΔ_out j (Finset.disjoint_left.mp hdis hj)
      have hb := hT_bounds T
      rw [hsum0, add_zero] at hb
      exact le_antisymm hb.2 hb.1
  have hsqueeze : ∀ pay : Fin n → R, InAlphaCore Gr pay →
      ∑ i ∈ Sᶜ, pay i ≤ alphaMaximin Gr Finset.univ - alphaMaximin Gr S := fun pay hc => by
    have htot : ∑ i : Fin n, pay i = alphaMaximin Gr Finset.univ := by
      rw [alphaMaximin_univ]; exact hc.1
    have hpart : ∑ i ∈ S, pay i + ∑ i ∈ Sᶜ, pay i = ∑ i : Fin n, pay i :=
      Finset.sum_add_sum_compl S pay
    have hblk := hc.2 S
    linarith
  have hrose : ∀ i : Fin n, |roseVal Gr i - roseVal Gc i| ≤ (2 : R) ^ n * ∑ j ∈ S, Δ j := by
    intro i
    have hdiff : ∀ (x : ∀ j, A j) (j : Fin n), |U_r x j - U_c x j| ≤ Δ j := fun x j => by
      rw [abs_le]
      exact ⟨by linarith [hlo x j, hΔ_nn j], by linarith [hhi x j]⟩
    have hW : ∀ _ : Unit, IsOrderDist (R := R) (n := n) (fun σ => if σ = 1 then 1 else 0) :=
      fun _ => ⟨fun σ => by dsimp only; split_ifs <;> norm_num, by simp⟩
    have hlip := (roseVal_heterogeneous_lipschitz A U_r U_c Δ hΔ_nn hdiff
      (fun (_ : Unit) σ => if σ = 1 then 1 else 0) hW i).2.1
    have hsum_eq : ∑ j : Fin n, Δ j = ∑ j ∈ S, Δ j := by
      rw [← Finset.sum_add_sum_compl S Δ]
      have h0 : ∑ j ∈ Sᶜ, Δ j = 0 :=
        Finset.sum_eq_zero fun j hj => hΔ_out j (Finset.mem_compl.mp hj)
      rw [h0, add_zero]
    rw [hsum_eq] at hlip
    exact hlip
  exact ⟨hT_bounds, hdisj, hsqueeze, hrose⟩

/-- **Constitutional Anti-Gerrymandering — Non-Predatory Refinements Preserve Bystander Welfare
(`ℝ`-free)**:
Whenever an ontology refinement `Gc → Gr` admits a nonnegative grand-coalition surplus distribution
`bonus : Fin n → R` (`0 ≤ bonus i`, `∑ i, bonus i = alphaMaximin Gr univ - alphaMaximin Gc univ`)
covering every coalition's outside-option gain (`∀ T, alphaMaximin Gr T - alphaMaximin Gc T ≤
∑ i ∈ T, bonus i`), EVERY pre-refinement `α`-core allocation `pay ∈ InAlphaCore Gc` upgrades
Pareto-improvingly to **`pay + bonus ∈ InAlphaCore Gr`** — guaranteeing ZERO bystander
expropriation (`∀ i, pay i ≤ pay i + bonus i`)! -/
theorem nonPredatory_refinement_preserves_bystander_core {n : ℕ}
    (Gc Gr : NPlayerGame n R) (bonus : Fin n → R)
    (hbonus_nn : ∀ i : Fin n, 0 ≤ bonus i)
    (hbonus_sum : ∑ i : Fin n, bonus i = alphaMaximin Gr Finset.univ - alphaMaximin Gc Finset.univ)
    (hnonpred : ∀ T : Finset (Fin n),
      alphaMaximin Gr T - alphaMaximin Gc T ≤ ∑ i ∈ T, bonus i)
    {pay : Fin n → R} (hcore : InAlphaCore Gc pay) :
    InAlphaCore Gr (fun i => pay i + bonus i) ∧ ∀ i : Fin n, pay i ≤ pay i + bonus i := by
  refine ⟨⟨?_, fun T => ?_⟩, fun i => by linarith [hbonus_nn i]⟩
  · rw [Finset.sum_add_distrib, ← alphaMaximin_univ]
    have hc1 : ∑ i : Fin n, pay i = alphaMaximin Gc Finset.univ := by
      rw [alphaMaximin_univ]; exact hcore.1
    linarith
  · rw [Finset.sum_add_distrib]
    linarith [hcore.2 T, hnonpred T]

end MultiAgentOntologyDarkSide

end Rati.Values
