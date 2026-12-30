# Human Values, Representation & Alignment (`human-values`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P1` · **Status:** `active` · **Core:** 65 files (37,244 L, avg 573 L/file) · **Sprawl:** 0 files

**Summary:** Abstract representation of human values, partial-alignment robustness against near misses & extra ("foreign") values, incomplete preferences, reflection & endorsement, bounded/irrational planners (6-slot Bellman algebra), quantilization, Kosoy anchoring, persuasion/compartmentalization, corrigibility, normative uncertainty, bounded-pull sharing, internal Fisher markets, original-judge invariance, and reason setoids.

**Main gaps:** General partial-alignment theorems beyond 1-step/log-scalar models (indifferent harm, multi-step drift, non-scalar/incomplete preferences); general incomplete-preference decision & bargaining theory; open-ended reflective processes without fixed target utilities; value-concept splitting under condensation/SLT.

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Human Values, Representation & Alignment"]
    A0["● solid: Bounded-pull & geometric sharing"]
    P --> A0
    A1["● solid: Bounded / irrational planners & mild optimization"]
    P --> A1
    A2["◐ thin: Partial alignment, near-miss tolerance & extra ('foreign') values"]
    P --> A2
    A3["● solid: Incomplete & incommensurable preferences"]
    P --> A3
    A4["◐ thin: Open-ended reflection & legitimate value change"]
    P --> A4
    A5["● solid: Value ontology & concept splitting"]
    P --> A5
    A6["◐ thin: Multi-person aggregation & asymmetric agency"]
    P --> A6
    B0["Bargaining, Game Theory & Mechanism Design (partial)"]
    P --> B0
    B1["Condensation & Shared Concepts (partial)"]
    P --> B1
    B2["Singular Learning Theory (none)"]
    P -.-> B2
    B3["Logical Induction, Online Calibration & Infra-RL (partial)"]
    P --> B3
    B4["Pattern Physics, Spatial Worlds & Embodied Control (stub)"]
    P -.-> B4
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Partial alignment, near-miss tolerance & extra ("foreign") values** (`partial-alignment`) | `◐ thin` | **P1** | 1-step hybrid soft-edge loss bounds, log-product containment of multiplicative Goodhart & wrong weights, distaste ceilings, leaky-conversation bounds, ownership commutation drift, correction basins (SoftEdges, WrongValues, Distaste, TwoLayers, Ownership, Objections, CorrectionBasin). | Lacks general conditions making near misses and extra/unshared values safe beyond log-product scalar utility — especially unmodeled indifferent harm ("careless"), multi-step compounding leaks across successors, foreign-value coalitions trading behind our back, and partial alignment over incomplete preferences. |
| **Open-ended reflection & legitimate value change** (`reflection-endorsement`) | `◐ thin` | **P1** | Contractive reflective hierarchies, Kosoy pre-interaction anchoring, natural-grounding restoring drift, reason-respecting setoids, original-judge coinduction (Reflection, ReflectiveHierarchy, EndorsedChange, Reasons, RestoringDrift, OriginalJudge). | Reflection models still assume either contraction to a fixed point or a preset anchor; lacks a clean theory of open-ended reflection, concept/ontology revision during reflection, and physical-record persistence of endorsement rules. |
| **Multi-person aggregation & asymmetric agency** (`multi-person`) | `◐ thin` | **P1** | Scale-invariant meta-aggregation (rangeNorm, minimax-regret, Nash/ROSE), 2-principal asymmetric-irrationality exploitation & biased majority cycles (NormativeUncertainty, NormativeBargaining, AsymmetricAgency, Objections). | Mostly 2-player scalar utilities; lacks general crowd aggregation for incomplete, changing, or partially aligned values. |
| **Bounded-pull & geometric sharing** (`bounded-pull-sharing`) | `● solid` | **P1** | Concave elasticity pull, soft-log geometric choice, Fisher internal markets, KL weight-loss bounds (Pull, GeometricChoice, InternalMarket, WrongValues). | Still assumes scalar differentiable goods and fixed party weights; needs extension to incomplete/non-scalar values and dynamic ontology splits. |
| **Incomplete & incommensurable preferences** (`incomplete-preferences`) | `● solid` | **P1** | Non-scalar choice/preorder/interval-order/cone foundations over arbitrary ordered fields (Values/PreferenceFoundations & Values/DynamicCommitment: Sen alpha+beta, acyclicity, Plott path-independence for interval/semiorders, unresolved cones over mixtures & sweetening-resistant incomparability, exact belief-value rotation boundary, DecTree Bellman dynamic consistency & exact VOI, resolute vs sophisticated separations, arbitrary-length cycle pumps, menu-level GARP, epsilon-slack/budgeted commitment solving the pump-vs-lock-in tradeoff, future-menu disagreement diameter regret), full threat-resistant & dynamic incomplete-preference bargaining (Values/IncompleteBargaining, Values/ConeROSE, Values/DynamicConeBargaining: carving-invariant joint cone Pareto, Cautious vs Undominated IR, mixing-unlocked deals, three-way Cone-KS vs Cone-Nash vs Cone-ROSE separation under cone proliferation & k-amplified shark extortion, Cautious Random-Dictator Dominance, Cone NTU pre-contact & foreign-coalition floors, Schelling commitment-to-incompleteness separation, ontology-split bargaining unlock, and Round-1 elicitation traps vs epsilon-slack), plus finite preference extension & world utility (ValueExtension, WorldUtility, HumanCare, HistoryOrder). | Needs extension to N-player recursive incomplete-cone ROSE, agent-relative/self-referential cones referencing other agents' values, and open-ended reflective bargaining without fixed outcome spaces. |
| **Value ontology & concept splitting** (`value-ontology`) | `● solid` | **P1** | Order-theoretic ontology cracks, fiber-section & fiberBox cone coarsening/refinement, premature scalarization vs cone splitting, Efron-style coarsening cycles vs faithful splitting, concept-cloning share collapse vs provenance-conserving weight splitting, exact Pythagorean Dirichlet energy drop under splitting, universal cone transfer under distribution shift (Condensation CommonPart, noisy LearnablePart, Transfer & Coupling), unique minimax-KL uniform splitting, substitutes-vs-complements & dissolution asymmetries, and recursive SplitTree conservation (Values/OntologySplitting, Values/QuantitativeSplitting, OntologyAndDrift). | Needs dynamical concept splitting driven by SLT competing-singularity phase transitions and continuous / Gaussian Natural Abstractions. |
| **Bounded / irrational planners & mild optimization** (`irrational-planners`) | `● solid` | **P2** | 6-slot composable Bellman algebra, Chan-Critch-Dragan biases, R-free quantilization & Best-of-N caps, PBRS/STARC identifiability, (beta, delta) time inconsistency, corrigibility off-switch phase transition. | Mostly single-step or fixed-horizon MDPs; dynamic multi-step stealth-then-coup games and two-player biased-human CIRL remain unbuilt. |

## 3. Cross-Pillar Bridges

- **↔ [`bargaining`](bargaining.md)** (`P1` · `partial`) — Anchors: [IncompleteBargaining.lean](../../../Rati/Values/IncompleteBargaining.lean), [ConeROSE.lean](../../../Rati/Values/ConeROSE.lean), [DynamicConeBargaining.lean](../../../Rati/Values/DynamicConeBargaining.lean), [NormativeBargaining.lean](../../../Rati/Bridge/NormativeBargaining.lean), [AsymmetricAgency.lean](../../../Rati/Irrationality/AsymmetricAgency.lean), [Objections.lean](../../../Rati/Irrationality/Objections.lean), [SelfChange.lean](../../../Rati/Irrationality/SelfChange.lean)
  - *Question:* How do incomplete, reflective, and partially aligned human values combine across people or sub-values via bargaining — and how do extra ("foreign") values behave in a bargain?
  - *Next:* Extend the 2-player incomplete-cone bargaining suite (Cone-Nash / Cone-ROSE / NTU pre-contact / dynamic clarification & concept splitting) to N-player recursive incomplete ROSE, multi-agent foreign coalitions with side trades, and agent-relative / self-referential valuation.
- **↔ [`condensation`](condensation.md)** (`P1` · `partial`) — Anchors: [OntologySplitting.lean](../../../Rati/Values/OntologySplitting.lean), [QuantitativeSplitting.lean](../../../Rati/Values/QuantitativeSplitting.lean)
  - *Question:* Which learned concepts preserve what humans actually value, and how do ontology cracks or concept splits distort partial alignment?
  - *Next:* Extend exact and quantitative Condensation bridges (CommonPart, LearnablePart, Transfer, Coupling, Pythagorean Dirichlet energy drop) to continuous/Gaussian Natural Abstractions and dynamical concept splits driven by SLT phase transitions.
- **↔ [`slt`](slt.md)** (`P1` · `none`) — Anchors: *(none)*
  - *Question:* How do singular geometries and phase transitions affect reward identifiability, near-miss value generalization, and benign-vs-misaligned basin switches?
  - *Next:* Build genuine singular parameter spaces of (theta, psi) value/bias models using vendor/slt (FreeEnergy & BayesGibbs), analyzing phase transitions between benign, partially aligned, and deceptive value basins.
- **↔ [`logical-induction`](logical-induction.md)** (`P1` · `partial`) — Anchors: [EpistemicCalibration.lean](../../../Rati/Bridge/EpistemicCalibration.lean), [IrrationalityInfra.lean](../../../Rati/Bridge/IrrationalityInfra.lean)
  - *Question:* How should an embedded agent reason under logical and normative uncertainty about incomplete, reflective human values and near-miss alignment?
  - *Next:* Connect ValueExtension, Reflection, OriginalJudge, and SoftEdges with LogicalInduction (InfraLI, PerformativeOmniprediction, GapThreshold) to analyze persistent normative disagreement and value-reflective markets.
- **↔ [`patterns-physics`](patterns-physics.md)** (`P1` · `stub`) — Anchors: [Ownership.lean](../../../Rati/Irrationality/Ownership.lean), [WorldUtility.lean](../../../Rati/Bridge/WorldUtility.lean)
  - *Question:* How do human values, boundaries of ownership, and records of past endorsement attach to physical patterns and mutable hardware?
  - *Next:* Connect Patterns (World / Tickets / Record / Hidden) and Ownership.Settles with PastValues, OriginalJudge, and ValueExtension so value attachment and partial-alignment safeguards survive physical embedding.

## 4. Verified Headline Theorems

- [`share_guaranteed_iff`](../../../Rati/Irrationality/Pull.lean#L257) (`reach: model`, `scope: general`) — Concave sharing guarantees a positive share at every scale iff its elasticity pull is bounded.
- [`OriginalJudge.keeps_iff`](../../../Rati/Irrationality/OriginalJudge.lean#L134) (`reach: broad`, `scope: general`) — Coinductive characterization of when an original judge stays in charge across arbitrary successor chains.
- [`Reasons.safe_iff`](../../../Rati/Irrationality/Reasons.lean#L124) (`reach: broad`, `scope: general`) — Mistakes about what counts as a reason are safe iff no unendorsed lever is treated as a reason.
- [`budget_loss`](../../../Rati/Irrationality/WrongValues.lean#L81) (`reach: model`, `scope: general`) — Wrong log-weights incur an exact KL-divergence budget loss.
- [`ontology_mismatch_regret_le`](../../../Rati/Irrationality/OntologyAndDrift.lean#L91) (`reach: broad`, `scope: finite`) — Regret from optimizing a coarse abstraction is bounded by intra-fiber value variation.
- [`quantilizePolicy_event_le`](../../../Rati/Irrationality/QuantilizerBounds.lean#L54) (`reach: model`, `scope: finite`) — Quantilization caps every bad-event amplification factor at 1/q regardless of proxy distortion.
- [`cycle_certifies_irrationality`](../../../Rati/Irrationality/Noticing.lean#L141) (`reach: broad`, `scope: general`) — Revealed-preference cycles certify irrationality without knowing the utility function.
- [`nashMetaObj_scale_shift_inv`](../../../Rati/Irrationality/NormativeUncertainty.lean#L371) (`reach: model`, `scope: general`) — Nash/log meta-aggregation over moral theories is invariant to positive affine rescaling.
- [`bma_closedLoopRegret_le`](../../../Rati/Irrationality/ClosedLoop.lean#L559) (`reach: model`, `scope: finite`) — Uncertainty over human planning biases translates directly into closed-loop Bayes regret bounds.
- [`offSwitch_boltz_phase_transition`](../../../Rati/Irrationality/Corrigibility.lean#L399) (`reach: model`, `scope: finite`) — Unique sharp Boltzmann rationality threshold for deferring to a human off-switch.
- [`CorrectionBasin.basin`](../../../Rati/Bridge/CorrectionBasin.lean#L198) (`reach: model`, `scope: general`) — Local disputed-error and incentive bounds yield a geometric correction basin across successors.
- [`HumanCare.commitment_gap`](../../../Rati/Bridge/HumanCare.lean#L367) (`reach: example`, `scope: finite`) — Caring about a person's outcomes does not automatically make leaving them authority optimal.
- [`PreferenceFoundations.sen_alpha_beta_fin_iff_completePreorder`](../../../Rati/Values/PreferenceFoundations.lean#L223) (`reach: broad`, `scope: general`) — Exact Sen alpha + beta characterization of complete-preorder choice on finite menus (arbitrary Type*).
- [`PreferenceFoundations.undominatedChoice_nonempty_iff_acyclic`](../../../Rati/Values/PreferenceFoundations.lean#L379) (`reach: broad`, `scope: general`) — Sen acyclicity theorem: undominated choice is nonempty on all finite menus iff strict preference is acyclic.
- [`PreferenceFoundations.cone_sweetening_stays_incomp`](../../../Rati/Values/PreferenceFoundations.lean#L623) (`reach: broad`, `scope: general`) — Epistemic/reflective uncertainty over scalar consequentialist utilities automatically produces sweetening-resistant incomparability over mixtures.
- [`PreferenceFoundations.credal_belief_eq_value_cone_cond`](../../../Rati/Values/PreferenceFoundations.lean#L759) (`reach: broad`, `scope: general`) — Exact belief-value rotation duality survives Bayesian conditioning for unanimity cones (contrasting with intervention and conditioned-maximin breaks).
- [`PreferenceFoundations.sophisticated_never_pumped_chain`](../../../Rati/Values/PreferenceFoundations.lean#L1123) (`reach: broad`, `scope: general`) — Sophisticated backward induction is unconditionally immune to every finite offer-chain pump even with cycles.
- [`PreferenceFoundations.monotone_cone_never_strictly_dominated`](../../../Rati/Values/PreferenceFoundations.lean#L1252) (`reach: broad`, `scope: general`) — Path-dependent revealed-cone commitment blocks every strictly U0-dominated sequential pump without premature scalarization or Bewley paralysis.
- [`PreferenceFoundations.foreign_tiebreak_early_lockin`](../../../Rati/Values/PreferenceFoundations.lean#L1410) (`reach: model`, `scope: finite`) — A foreign value steering a single unit-stakes incomparable tie-break under monotone commitment permanently prunes U_H and forces arbitrarily large regret M later.
- [`DynamicCommitment.exists_completion_iff_menuRevealedCone_nonempty`](../../../Rati/Values/DynamicCommitment.lean#L106) (`reach: broad`, `scope: general`) — Exact rationalizability of a sound menu history by a completion u in U0 iff menuRevealedCone U0 h is nonempty.
- [`DynamicCommitment.blindTree_optVal_eq_informedTree_optVal_iff`](../../../Rati/Values/DynamicCommitment.lean#L245) (`reach: broad`, `scope: general`) — Exact DecTree VOI criterion: free information has zero value iff one constant action maximizes every positive-probability branch.
- [`DynamicCommitment.slack_cone_bounded_pump_total`](../../../Rati/Values/DynamicCommitment.lean#L835) (`reach: broad`, `scope: general`) — Epsilon-slack revealed-cone commitment caps worst-case U0-dominated sequential loss at m*eps while disarming low-stakes foreign tie-break lock-in.
- [`DynamicCommitment.exists_myopic_money_pump_iff_not_acyclic`](../../../Rati/Values/DynamicCommitment.lean#L1151) (`reach: broad`, `scope: general`) — Pure Type* equivalence: arbitrary-length myopic strict-swap money pumps exist iff strict preference is cyclic.
- [`OntologySplitting.valConeLe_sectionCone_iff_coarseLe`](../../../Rati/Values/OntologySplitting.lean#L191) (`reach: broad`, `scope: general`) — Coarsening a sharp scalar utility along a surjective ontology map canonically equals the unresolved fiber-section cone.
- [`OntologySplitting.fiberBox_eq_singleton_iff_faithful`](../../../Rati/Values/OntologySplitting.lean#L253) (`reach: broad`, `scope: general`) — Coarse fiber-box uncertainty cone collapses to the singleton {u} iff u factors faithfully through the ontology (zero cracks).
- [`OntologySplitting.premature_scalarization_vs_cone_split`](../../../Rati/Values/OntologySplitting.lean#L337) (`reach: broad`, `scope: general`) — Keeping the unresolved fiber-box cone flags ontology cracks as incomparable where premature scalarization fails, and concept splitting resolves them cleanly.
- [`OntologySplitting.coarsening_induces_apparent_cycle`](../../../Rati/Values/OntologySplitting.lean#L402) (`reach: example`, `scope: finite`) — A 100% transitive scalar fine utility projects to a strict 3-cycle under pairwise fiber-majority comparison, eliminated once concepts split faithfully.
- [`OntologySplitting.budget_share_clone_collapse`](../../../Rati/Values/OntologySplitting.lean#L618) (`reach: model`, `scope: general`) — Even with logarithmic pull 1, cloning a foreign concept into k equal-weight copies drives human budget share below arbitrary eps > 0 unless split weights are conserved.
- [`OntologySplitting.commonPart_valueFaithful_iff`](../../../Rati/Values/OntologySplitting.lean#L706) (`reach: broad`, `scope: general`) — Gacs-Korner common part has zero value cracks for u iff every observer separately determines u (bridging human-values and Condensation).
- [`OntologySplitting.learnablePart_valueFaithful_iff`](../../../Rati/Values/OntologySplitting.lean#L804) (`reach: broad`, `scope: finite`) — Every noisy time-varying observer asymptotically learns u iff Condensation.learnablePart is value-faithful for u.
- [`QuantitativeSplitting.energy_sub_energy_of_refines`](../../../Rati/Values/QuantitativeSplitting.lean#L175) (`reach: broad`, `scope: finite`) — Exact Pythagorean energy drop under concept splitting: Dirichlet crack energy drops by 2*E[(E[u|z'] - E[u|z])^2].
- [`QuantitativeSplitting.transfers_uniform_cone_regret`](../../../Rati/Values/QuantitativeSplitting.lean#L234) (`reach: broad`, `scope: finite`) — A single condensation dictionary simultaneously bounds deployment regret <= c*R*delta across every unresolved completion u in U under c-bounded shift.
- [`QuantitativeSplitting.uniform_split_minimax_kl_optimal`](../../../Rati/Values/QuantitativeSplitting.lean#L337) (`reach: broad`, `scope: general`) — Provenance-conserving uniform split w0/k is the unique minimax-KL optimal weight allocation across k unresolved sub-concepts, with exact loss w0*log k.
- [`QuantitativeSplitting.geometric_split_bounded_loss_on_substitutes`](../../../Rati/Values/QuantitativeSplitting.lean#L424) (`reach: model`, `scope: general`) — Uniform geometric split (w0/2, w0/2) loses strictly less than w0*log 2 across all productivity ratios M > 0 on both perfect substitutes and perfect complements, while assuming substitutes collapses on complements.
- [`QuantitativeSplitting.splitTree_leafSum_eq_rootWeight`](../../../Rati/Values/QuantitativeSplitting.lean#L578) (`reach: broad`, `scope: general`) — Arbitrarily deep provenance-conserving recursive SplitTrees conserve root weight exactly, eliminating bystander drift.
- [`IncompleteBargaining.jointConeLe_carving_invariant`](../../../Rati/Values/IncompleteBargaining.lean#L130) (`reach: broad`, `scope: general`) — Joint Pareto preorder across incomplete-cone players equals the single-agent union cone and is invariant to carving or merging player cones.
- [`IncompleteBargaining.mixing_unlocks_cautious_ir`](../../../Rati/Values/IncompleteBargaining.lean#L174) (`reach: example`, `scope: general`) — Lottery mixing creates strictly Cautious-IR mutual gains even when no deterministic outcome satisfies Cautious IR.
- [`IncompleteBargaining.weak_ir_exploitation_by_sharp_agent`](../../../Rati/Values/IncompleteBargaining.lean#L225) (`reach: model`, `scope: general`) — Against an incomplete agent using Undominated IR, a sharp opponent can extract arbitrary M while inflicting -M on an unresolved completion; Cautious IR blocks it.
- [`IncompleteBargaining.coneNash_iff_nashSolution_of_singletons`](../../../Rati/Values/IncompleteBargaining.lean#L440) (`reach: broad`, `scope: general`) — Per-completion scale-invariant Robust Cone-Nash reduces identically to classical Nash bargaining on singleton cones while staying invariant to independent per-completion rescaling and cloning.
- [`IncompleteBargaining.coneNash_immune_to_cone_proliferation`](../../../Rati/Values/IncompleteBargaining.lean#L675) (`reach: model`, `scope: general`) — On the (k+1)-outcome cake game, Cone-Nash uniquely awards Alice 1/2 for every k >= 1 while Bob absorbs his hedging cost 1/(2k), strictly rewarding value clarification.
- [`IncompleteBargaining.coneKS_hijacked_by_cone_proliferation`](../../../Rati/Values/IncompleteBargaining.lean#L815) (`reach: model`, `scope: general`) — On the exact same (k+1)-outcome game, Cone-KS uniquely awards Alice 1/(k+1) and Bob k/(k+1), exposing an incompleteness-extortion exploit.
- [`IncompleteBargaining.cautious_random_dictator_bound`](../../../Rati/Values/IncompleteBargaining.lean#L1031) (`reach: broad`, `scope: general`) — Mixing two players' cautious-dictator lotteries 50/50 guarantees each half their cautious surplus and floors any Cone-Nash product at one-quarter of the dictator product.
- [`ConeROSE.coneROSE_iff_roseMeta_of_singletons`](../../../Rati/Values/ConeROSE.lean#L138) (`reach: broad`, `scope: general`) — Disagreement-invariant Robust Cone-ROSE reduces identically to NormativeBargaining.IsROSEMetaPoint on singletons while staying per-completion affine- and clone-invariant.
- [`ConeROSE.coneROSE_dominates_cautious_randomDictator`](../../../Rati/Values/ConeROSE.lean#L257) (`reach: broad`, `scope: general`) — Every Cone-ROSE solution weakly Pareto-dominates the 50/50 cautious random-dictator attainment midpoint and floors any human cone against arbitrary foreign coalitions.
- [`ConeROSE.coneROSE_immune_to_sharks_and_proliferation`](../../../Rati/Values/ConeROSE.lean#L443) (`reach: model`, `scope: general`) — On the shark-threatened (k+1)-outcome game, Cone-ROSE uniquely awards Alice 1/2 and Bob 1/(2k) for every k >= 1 and every shark penalty S >= 0.
- [`ConeROSE.coneNash_amplified_shark_extortion`](../../../Rati/Values/ConeROSE.lean#L628) (`reach: model`, `scope: general`) — Under Cone-Nash, Bob's k-way incompleteness amplifies shark extortion by factor k: once k*S >= 1, Alice captures 100% of the cake (unique once k*S > 1).
- [`ConeROSE.conePreContact_supports_iff`](../../../Rati/Values/ConeROSE.lean#L788) (`reach: broad`, `scope: general`) — Exact NTU supportability characterization for incomplete-cone pre-contact stages via derived go-it-alone floors (with costly destructive weapons earning zero).
- [`DynamicConeBargaining.coneNash_punishes_clarification_vs_coneROSE`](../../../Rati/Values/DynamicConeBargaining.lean#L679) (`reach: model`, `scope: general`) — For any conciliatory 0 < alpha < 1, Cone-Nash strictly punishes Bob for clarifying away a hardliner completion ((1+alpha)/2 -> max(1/2, alpha)), whereas Cone-ROSE stays uniquely invariant.
- [`DynamicConeBargaining.fiberBoxCone_cautiousIR_preserved_under_split`](../../../Rati/Values/DynamicConeBargaining.lean#L731) (`reach: broad`, `scope: general`) — Concept splitting and reflective cone narrowing monotonically preserve all previously Cautious-IR bargains and unanimous Pareto rankings.
- [`DynamicConeBargaining.concept_split_unlocks_bargaining_surplus`](../../../Rati/Values/DynamicConeBargaining.lean#L785) (`reach: example`, `scope: general`) — An ontology crack paralyzes Cautious-IR bargaining at disagreement (while premature scalarization falls into a -1 trap), and splitting the concept unlocks the unique optimal deal.
- [`DynamicConeBargaining.round1_elicitation_trap_coneNash_vs_coneROSE`](../../../Rati/Values/DynamicConeBargaining.lean#L954) (`reach: model`, `scope: general`) — A low-stakes Round-1 bait prunes Bob's hardliner completion under rigid commitment and exploits him in Round-2 Cone-Nash; both Cone-ROSE and epsilon-slack commitment disarm the trap.
- [`DynamicConeBargaining.foreign_tiebreak_bargaining_catastrophe_vs_slack`](../../../Rati/Values/DynamicConeBargaining.lean#L1016) (`reach: model`, `scope: general`) — A foreign-steered Round-1 tie-break pruning Bob's true completion crashes even Round-2 Cone-ROSE to 0, while epsilon-slack commitment keeps the true completion alive at 1/4.

## 5. Relevant Frontiers

- **`p1-human-values`** (`P1` · `open` · owner: unassigned) — Human values: partial alignment, incomplete preferences & reflection
  - *Done when:* General polymorphic Lean theorems (scope: general/finite, reach: broad/model) across three tracks: (1) partial-alignment robustness against near misses, indifferent harm, multi-step leaks, and extra foreign values beyond log-scalar utilities; (2) incomplete/partial-preorder decision & bargaining theory without forced scalarization; (3) open-ended reflection & ontology-splitting value stability bridged into at least two other pillars.
  - *Anti-goals:* Do not reduce human values to 2-state numerical toys or assume fixed scalar utilities everywhere without studying where scalarization fails.
- **`p1-slt-for-theory`** (`P1` · `open` · owner: unassigned) — Dramatic SLT for theory: phase transitions & structural/non-asymptotic SLT
  - *Done when:* General theorems directly engaging vendor/slt (SLT.FreeEnergy / SLT.VolumeScaling / SLT.BayesGibbs): (A) competing-singularity phase-transition framework applied to dynamical concept condensation or value-basin switches + first genuine singular witness discharging SLT.free_energy_formula; (B) non-asymptotic multiplier-ideal / sublevel-filtration / tropicalization complexity geometry bridged into LogicalInduction (UniversalPrior / InfraLI).
  - *Anti-goals:* Zero 1D binary tanh/DiscountProbe micro-files; do not model contemporary neural architectures purely for their own sake unless required to unlock a theoretical bridge.
- **`p1-when-game-theory-applies`** (`P1` · `open` · owner: unassigned) — Endogenous boundaries & the validity limits of game theory
  - *Done when:* General theorems deriving player boundaries/lineages from Patterns/Physics dynamics into Bargaining (Splitting / CarvingInvariance / HierarchicalROSE / NTUContact), unifying the validity/failure regimes, and extending bargaining to bounded logical-inductor and incomplete-value agents.
  - *Anti-goals:* Do not assume fixed player sets Fin n when the core question is how parties emerge or split.
- **`p2-lesswrong-frontiers`** (`P2` · `open` · owner: unassigned) — Broader LessWrong / alignment formalizations
  - *Done when:* General polymorphic formulations cleanly wired into existing pillars rather than isolated standalone toys.
  - *Anti-goals:* Avoid shallow transcriptions of informal posts without surfacing hidden assumptions and sharp counterexamples.
- **`p2-empirical-ml`** (`P2` · `parked` · owner: unassigned) — Empirical ML & neural-network targets
  - *Done when:* Unparked only after P1 fronts identify specific, falsifiable empirical targets where experiments resolve genuine theoretical uncertainty.
  - *Anti-goals:* Do not write ad-hoc ML benchmarks before theory specifies what to measure.
