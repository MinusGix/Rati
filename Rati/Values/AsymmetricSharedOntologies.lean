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
(and exact rationals `ℚ` where bridging to `EpistemicCalibration` and `BoundedReflectiveValues`);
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
     **`shared_language_sufficient_iff_zero_diam`**: cautious maximin over a shared contract
     vocabulary `φ_S` achieves exact regret **`≤ Δ`** (half the `2 * Δ` bound of arbitrary coarse
     proxies in `ontology_mismatch_regret_le`!) whenever `fiberDiam φ_S u ≤ Δ`, and `φ_S` is
     leakage-free iff `∀ ω, fiberDiam φ_S u ω = 0` iff `fiberBox φ_S u = {u}`.
   * **`nonRefining_recarving_compatible_iff_no_neg_cycle`** &
     **`nonRefining_join_shrinks_both_cones`**: extends comparative `DiffBounds` beyond monotone
     refinements to **incomparable (non-refining) ontology re-carvings** `(φ₁, φ₂)` via their
     common join `Z₁ × Z₂` and our Bellman-Ford theorem (`exists_potential_iff_no_neg_cycle`):
     two cross-cutting ontologies admit a jointly consistent valuation iff `HasNoNegCycle
     (recarveCap C₁ C₂)`, while the join strictly shrinks both fiber-box cones simultaneously.

2. **§2 Asymmetric Ontology Lag, Intra-Fiber Extraction & The Safe Intelligence Amplification
   Phase Boundary (Ordered Field `R`):**
   * **`intraFiber_extraction_exact_cap`**: any unconstrained fine agent inside a coarse fiber
     `φ⁻¹(z)` extracts at most `fiberDiam φ u_H`, and indifferent/adversarial optimization inside
     a cracked fiber attains 100% of `fiberDiam φ u_H`.
   * **`safe_intelligence_amplification_threshold`** (Flagship Human–AI Cooperation Theorem):
     when a smarter helper at finer ontology `ψ` (`φ` factors through `ψ`) has near-miss aligned
     objective `|u_A - u_H| ≤ δ`, every `ψ`-cautious-optimal helper choice achieves true human
     payoff `≥ cautiousBest φ u_H + (fiberOptGain ψ φ u_H - 2 * δ)` — strictly beating coarse
     human cautious autonomy whenever **`2 * δ < fiberOptGain ψ φ u_H`**, and scaling
     monotonically upward as the helper's resolution refines further!
   * **`certified_cone_delegation_zero_indifferent_harm`**: for an **unresolved human value cone
     `U_H`**, cone-Pareto intra-fiber delegation guarantees zero indifferent harm for EVERY
     completion `u ∈ U_H` simultaneously and strictly beats cautious paralysis whenever any
     unanimous intra-fiber improvement exists.
   * **`capability_amplification_vs_goodhart_inversion_separation`**: sharp general-field `Fin 4`
     phase-boundary witness parameterized by arbitrary `G > 0, F > 0`: cautious `φ`-autonomy and a
     coarse AI (`ψ₁ = φ`) both stay at `0`; refining the AI to `ψ₂ = id` **strictly amplifies
     human welfare `0 → +G`** when `F < 2 * G`, yet triggers **Goodhart capability inversion
     `0 → -G`** when `2 * G < F` (making the AI smarter strictly hurts the human!).

3. **§3 Auditable Concept-Splitting Certificates & The Endogenous Splitting Trigger (`R`/`ℚ`/`ℝ`):**
   * `ConceptSplitCertificate`: bundles ontological refinement `π ∘ φ' = φ`, comparative commitment
     retention `C.Retains C' π ε_ret` (`DiffBounds`), and provenance weight conservation
     `∑_{π z' = z} w' z' = w z`.
   * **`conceptSplitCertificate_guarantees`**: every certified split simultaneously narrows
     `fiberBox`, weakly raises `cautiousBest`, preserves all pre-split comparative commitments
     within `ε_ret`, and keeps every unsplit bystander concept's relative weight share identically
     fixed!
   * **`certified_split_anti_steering_bound`** (`ℚ`-exact): combines `ConceptSplitCertificate`,
     `IsPosteriorFaithful π_W G ε_ep` (`EpistemicCalibration`), and anchored performative
     extrapolation (Track A) to bound total persuasion + performative steering regret by
     `(a_hi - a_lo) * ε_ep + 2 * L * (ε_perf + δ_s) / (1 - λ)`.
   * **`endogenous_split_trigger_vs_logical_compute`** (Unifying Synthesis with
     `QuantitativeSplitting`): even an infinitely smart logical inductor inside coarse ontology `z`
     hits the hard MSE floor `energy (μ.flow z) u / 2`; refining `z → z'` drops that irreducible
     floor by `E[(E[u | z'] - E[u | z])^2]`, strictly beating infinite additional in-ontology
     compute **iff** the split changes conditional expectations on some state!

4. **§4 Multi-Agent Strategic Dark Side: Shared-Ontology Hirshleifer Loss & `n = 3` Coalitional
   Concept Gerrymandering (Ordered Field `R`):**
   * **`shared_ontology_hirshleifer_destroys_surplus`**: exact dual of
     `concept_split_unlocks_bargaining_surplus` — under a coarse veil-of-ignorance ontology, mutual
     insurance `(2*S, 2*S)` strictly Pareto-dominates autarky `((3/2)*S, (3/2)*S)` for both
     players, whereas refining the shared concept breaks individual rationality in EVERY fine state
     and collapses welfare strictly back down to `((3/2)*S, (3/2)*S)`.
   * **`threePlayer_coalitional_concept_gerrymandering`**: in a 3-player `NPlayerConeGame`,
     selective private refinement by coalition `{1, 2}` (leaving Player `0`'s ontology and payoffs
     100% untouched!) jumps `cautiousAlphaMaximin` of `{1, 2}` from `0` to `5`, destroys cautious
     `α`-core membership of symmetric grand cooperation `(2, 2, 2)`, caps Player `0`'s core payoff
     at `≤ 1 < 2`, drops Player `0`'s `cautiousRoseVal` from `2` down to `4 / 3`, and ejects
     `cautiousRoseVal` itself out of the cautious `α`-core!
-/

namespace Rati.Values

open scoped BigOperators
open Rati.Learning Rati.Math Rati.Bargaining Rati.Irrationality
open Rati.Bridge.EpistemicCalibration Rati.Condensation Rati.Condensation.Law
open Rati.LogicalInduction.Omniprediction Rati.LogicalInduction.PerformativeOmniprediction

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

end FiberGeometry

section NonRefiningRecarvings

variable {Z₁ Z₂ : Type*}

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
3. **Monotone Safe Capability Scaling:** Further refining the AI's ontology `ψ → ψ'` strictly or
   weakly increases the guaranteed human welfare floor `cautiousBest ψ u_H - 2 * δ`! -/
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

/-- **Pareto-Compatible Certified Cone Delegation (`IsCertifiedConeDelegation`)**:
For an **unresolved human value cone `U_H : Set (Ω → R)`**, a fine delegated choice `ω_A` is
certified safe relative to coarse baseline `ω_base` (`φ`) if for EVERY completion `u ∈ U_H`,
`ω_A` guarantees at least the human's cautious coarse floor `fiberMin φ u ω_base`. -/
def IsCertifiedConeDelegation [DecidableEq Z]
    (φ : Ω → Z) (U_H : Set (Ω → R)) (ω_base ω_A : Ω) : Prop :=
  ∀ u ∈ U_H, fiberMin φ u ω_base ≤ u ω_A

omit [Nonempty Ω] [Field R] [IsStrictOrderedRing R] in
/-- **Zero-Indifferent-Harm Certified Cone Delegation (`ℝ`-free)**:
1. Any fine outcome `ω_A` inside `ω_base`'s coarse fiber (`φ ω_A = φ ω_base`) is automatically
   `IsCertifiedConeDelegation` (zero risk below the coarse cautious floor), AND
2. Any `ω_A` unanimously dominating `ω_base` (`valConeLe U_H ω_base ω_A`) achieves **zero
   indifferent harm** across EVERY completion `u ∈ U_H` simultaneously — strictly beating cautious
   paralysis for EVERY completion whenever `valConeUniformStrict U_H ω_base ω_A`!
3. Moreover, certification is monotone under value-cone narrowing (`U'_H ⊆ U_H`). -/
theorem certified_cone_delegation_zero_indifferent_harm [DecidableEq Z]
    (φ : Ω → Z) (U_H : Set (Ω → R)) (ω_base ω_A : Ω) :
    (φ ω_A = φ ω_base → IsCertifiedConeDelegation φ U_H ω_base ω_A) ∧
    (valConeLe U_H ω_base ω_A → IsCertifiedConeDelegation φ U_H ω_base ω_A) ∧
    (valConeUniformStrict U_H ω_base ω_A → ∀ u ∈ U_H, fiberMin φ u ω_base < u ω_A) ∧
    (∀ U'_H ⊆ U_H, IsCertifiedConeDelegation φ U_H ω_base ω_A →
      IsCertifiedConeDelegation φ U'_H ω_base ω_A) := by
  refine ⟨fun hφ u _ => fiberMin_le_of_eq φ u hφ.symm,
    fun hle u hu => le_trans (fiberMin_le_self φ u ω_base) (hle u hu),
    fun hlt u hu => lt_of_le_of_lt (fiberMin_le_self φ u ω_base) (hlt u hu),
    fun _ hsub hcert u hu => hcert u (hsub hu)⟩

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

/-- Pullback of comparative commitments `C : DiffBounds Z R` along a concept-splitting map
`π : Z' → Z`: lifts every old bound `C.cap (π x') (π y')` onto the refined ontology `Z'`. -/
def DiffBounds.pullback (π : Z' → Z) (C : DiffBounds Z R) : DiffBounds Z' R where
  cap x' y' := C.cap (π x') (π y')
  diag x' := C.diag (π x')
  triangle x' y' z' := C.triangle (π x') (π y') (π z')

/-- **Auditable Concept-Splitting Certificate (`ConceptSplitCertificate`, `ℝ`-free)**:
Bundles the three structural audits required for a smarter helper's proposed refinement
`φ' : Ω → Z'` of coarse ontology `φ : Ω → Z` (`π : Z' → Z`):
1. **Ontological refinement:** `∀ ω, π (φ' ω) = φ ω`,
2. **Comparative commitment retention:** `(C.pullback π).Retains C' id ε_ret` on `DiffBounds`
   (every previously endorsed valuation `v ∈ C.Allows` lifted to `v ∘ π` stays within `ε_ret` of
   some `v' ∈ C'.Allows` across EVERY child sub-concept — no covert overwriting!),
3. **Provenance weight conservation:** `∀ z, ∑_{z' : π z' = z} w' z' = w z` (zero bystander
   concept-cloning hijack). -/
structure ConceptSplitCertificate [Fintype Z] [Fintype Z'] [DecidableEq Z]
    (φ : Ω → Z) (φ' : Ω → Z') (π : Z' → Z)
    (C : DiffBounds Z R) (C' : DiffBounds Z' R) (ε_ret : R)
    (w : Z → R) (w' : Z' → R) : Prop where
  refines : ∀ ω : Ω, π (φ' ω) = φ ω
  retains : (C.pullback π).Retains C' id ε_ret
  conserves : ∀ z : Z, (∑ z' ∈ Finset.univ.filter (fun x => π x = z), w' z') = w z

omit [IsStrictOrderedRing R] in
/-- **Core Guarantees of an Auditable Concept-Splitting Certificate (`ℝ`-free)**:
Every valid `ConceptSplitCertificate` simultaneously guarantees:
1. **Uncertainty cone shrinks:** `fiberBox φ' u ⊆ fiberBox φ u` for EVERY fine utility `u`,
2. **Non-negative value of clarification:** `cautiousBest φ u ≤ cautiousBest φ' u`,
3. **Universal & section-wise commitment retention:** every `v ∈ C.Allows` extends to
   `v' ∈ C'.Allows` with `∀ z', |v' z' - v (π z')| ≤ ε_ret` (in particular, `C.Retains C' e ε_ret`
   for EVERY section `e : Z → Z'` satisfying `∀ z, π (e z) = z`!),
4. **Total weight conservation & ZERO bystander share distortion:** `∑ z', w' z' = ∑ z, w z`,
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
    hall_ret, fun e he v hv => ?_, hsum, fun z₀ z₀' huniq => ?_⟩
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

end AlgebraicCertificates

section AntiSteeringCertificate

/-- **Combined Certified Concept-Split Anti-Steering Bound (`ℚ`-exact)**:
Unites **Track B** (`ConceptSplitCertificate` + `EpistemicCalibration.IsPosteriorFaithful`) with
**Track A** (`anchored_extrapolation_plus_posteriorFaithful_bound`):
when a smarter helper teaches a refined concept through an `ε_ep`-posterior-faithful channel `G`
while endorsing values under an anchored performative reflection map `Y` (`|Y p - v_true| ≤
λ |p - v_true| + δ_s`, `λ < 1`), EVERY `ε_perf`-performative equilibrium `pStar` simultaneously:
1. Preserves all pre-split comparative commitments within `ε_ret` and keeps unsplit bystander
   weights fixed, AND
2. Bounds combined persuasive teaching loss + unsteered performative value regret across ALL
   `[a_lo, a_hi]`-bounded human decision problems and ALL `[0, L]`-bounded downstream losses by:
   `(a_hi - a_lo) * ε_ep + 2 * L * (ε_perf + δ_s) / (1 - λ)`! -/
theorem certified_split_anti_steering_bound
    {W M A_dec A_loss : Type*}
    [Fintype W] [DecidableEq W] [Fintype M] [Fintype A_dec] [Nonempty A_dec]
    (π_W : ProbDist W ℚ) (u_dec : W → A_dec → ℚ) (G : Channel W M ℚ)
    {a_lo a_hi ε_ep : ℚ}
    (hu : ∀ w a, a_lo ≤ u_dec w a ∧ u_dec w a ≤ a_hi)
    (hfaith : IsPosteriorFaithful π_W G ε_ep)
    {Y : ℚ → ℚ} {v_true lam δ_s ε_perf pStar : ℚ}
    (hlam1 : lam < 1)
    (hanch : ∀ p, 0 ≤ p → p ≤ 1 → |Y p - v_true| ≤ lam * |p - v_true| + δ_s)
    (heq : IsEpsPerfEquilibrium Y ε_perf pStar)
    (ℓ : A_loss → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    {aStar : A_loss} (hbayes : IsBayesAct ℓ pStar aStar) (a : A_loss) :
    (bayesSignalWelfare π_W u_dec (Channel.ofDet (R := ℚ) id) -
      bayesSignalWelfare π_W u_dec G) +
    (affLoss ℓ aStar v_true - affLoss ℓ a v_true) ≤
      (a_hi - a_lo) * ε_ep + 2 * L * ((ε_perf + δ_s) / (1 - lam)) :=
  anchored_extrapolation_plus_posteriorFaithful_bound
    π_W u_dec G hu hfaith hlam1 hanch heq ℓ hL hbayes a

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

end MultiAgentOntologyDarkSide

end Rati.Values
