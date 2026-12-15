# Rati: Research Vision & Formalization Targets

`Rati` is a Lean 4 + Mathlib (`v4.36.0`) exploration into formalizing **rationality**, **embedded agency**, and **learning**—with an emphasis on aggressive generalization, finding the *natural* mathematical language for each area, and testing frameworks against concrete scenarios so their hidden assumptions and failure modes become explicit.

---

## Current starting point

[Pattern Physics](PATTERN_PHYSICS.md) is the experimental thread connecting these areas. Begin with dynamics, observations and interventions. Introduce a player, a prior, or a utility only when a specific question calls for one. A proposed description earns its use by preserving specified predictions or choices. Population growth under a subsidy is a first test where the responding system has no policy at all.

See [From observations to program choice](RESEARCH_MAP.md) for a synthesis, a worked comparison and proposed next experiments. The sections below record a longer research history. The [executable examples](../examples/Physics.lean) and [current theorem guide](PATTERN_PHYSICS.md#checked-results) track this thread separately.

## Guiding Philosophy

1. **Formalization as theory discovery, not just transcription.** Much of agent foundations and decision theory is written informally, with abstractions either under-specified or over-specialized (e.g., baking Logical Induction into first-order arithmetic + poly-time Turing machines + classical $\mathbb{R}$). Lean forces us to isolate the minimal algebraic, logical, and order-theoretic structures that actually drive theorems.
2. **Stress-test against concrete scenarios early.** Abstract definitions should earn their keep by making proofs about classic decision problems, bargaining setups, and pathological edge cases *eloquent*—and by surfacing where a framework actually breaks.
3. **Bootstrap pragmatically, then refactor the foundations.** Rather than guessing the ultimate non-classical probability theory in a vacuum, start by building Modal Agents and Logical Induction over a thin, lightly parameterized numeric/probabilistic base (e.g., `ℚ` + minimal limit/order structure), and let real friction points guide the move to observational/pointfree/imprecise probability.

---

## Core Threads & Targets

### 0. Reusable Pure-Math Foundations (`Rati/Math/`)

Domain-independent `ℝ`-free mathematical utilities factored out of the domain modules:
- `FinExtrema.lean`: Finite maxima/minima (`finMax`, `finMin`) over nonempty finite types into linearly ordered types, with surjection invariance, shift/scale/product additivity, and `ℝ`-free Lipschitz difference bounds (`finMax_sub_finMax_bounds`, `abs_finMax_sub_le`).
- `Mobius.lean`: Boolean-lattice subset Möbius inversion over any `[CommRing R]` (`subsetMobius`, `sum_powerset_subsetMobius`, `subsetMobius_of_sum_powerset`, and member-restricted `sum_member_mobius_forward`/`backward`).
- `OrderedField.lean`: `ℝ`-free ordered-field analysis — continuous piecewise-linear threshold ramps (`ctsIndGt`, `ctsIndLt`, `ctsIndBetween`), closed-form dyadic geometric sums (`sum_half_pow_succ`, `sum_succ_mul_half_pow_succ`), and purely algebraic Bernoulli–Kelly product divergence (`one_add_zpow_le_one_add`, `prod_one_add_unbounded_of_sum_unbounded`).

---

### 1. Classic UDT, Modal Agents & Embedded Boundaries

**Completed in `Rati/Modal/`:**
- `ProvabilityAlgebra` (`iGL` / `GL` over any `HeytingAlgebra`), relativized provability `□[k]`, consistency hierarchy `□₁` / `boxLevel`, `StandardModel`, and concrete nontrivial model `NatKripke` (via `Filter.hyperfilter ℕ`).
- Purely algebraic fixed-point theory (`FixedPoint.lean`): Bernardi uniqueness and explicit Sambin–De Jongh fixed points (`□(h ⊤)` and `g (□(g ⊤))`).
- Open-source game theory (`Agents.lean`): `FairBot` reduction, generalized `LevelFairBot` cooperation across arbitrary theory extensions, full `PrudentBot` / `TrollBot` / `MasochistBot` combat matrix, and a 6-agent canonical realizability witness.
- Finite-action partitions & Modal Decision Theory (`Partition.lean`, `Decision.lean`): 5-and-10 spurious proof paradox vs. guarded 5-and-10, Modal Newcomb & observation-conditioned Transparent Newcomb, Modal Parfit's Hitchhiker, and the finite-action Modal Folk Theorem (`NormalFormGame` + `IsTargetBot`).
- Graded / resource-bounded provability (`BoundedLob.lean`): `BoundedProvabilityAlgebra`, Critch-style bounded `FairBot` cooperation (`verif N ≤ M`), and a strictly-graded concrete instance on `NatKripke`.
  - **Key structural finding:** In any quotiented `HeytingAlgebra` (where provably equivalent propositions are equal), `a ≤ b` implies `a ⇨ b = ⊤`, collapsing syntactic proof length once semantic entailment holds. Capturing genuine *intensional* compute/proof-length barriers requires either unquotiented syntax or **Logical Induction**.

**Remaining Modal-Layer Directions:**
- Additional classic scenarios: **Troll Bridge**, **Counterfactual Mugging**, **Smoking Lesion**, and **multi-player** (`N`-agent) modal equilibria.
- **Full multi-variable Sambin–De Jongh fixed-point theorem** (arbitrary nested/simultaneous modalized systems).
- **Intensional / syntactic bounded-proof models** (unquotiented formula algebras tracking real proof-length costs for Critch's full Parametric Bounded Löb theorem).
- **Modal Bargaining:** connecting modal/Löbian agents directly to axiomatic bargaining and neutral points.
- **Cartesian Frames / Chu spaces ($A \times E \to W$):** replacing the hardcoded agent/environment split with morphisms over world histories $W$ so subagents, forking, and emergent boundaries become first-class.

---

### 2. Generalized Logical Induction & LI-UDT

**Completed in `Rati/LogicalInduction/`:**
- `Market.lean`: `ℝ`-free market/trader foundation over an arbitrary Archimedean ordered ring/field `R` (`ℚ`, dyadics, `ℝ`), arbitrary claims/gambles `Φ`, world valuation `eval : World → Φ → R` (unifying `{0, 1}` Boolean sentences with `[0, 1]`-valued LUVs/expectations/previsions), shrinking `WorldStream World` (`PC(D_n)` matching `def:exploitation` verbatim), continuous piecewise-linear threshold indicators (`ctsIndGt`, `ctsIndLt`, `ctsIndBetween`), `shiftTrader`, `scaledTrader`, and `exploitsStream_of_nonneg_and_inf_gain`.
- `Core.lean`: Continuous-ramp linear constraints over `WorldStream` (`eventually_linear_le_cts`, `eventually_linear_ge_cts`), static master linear constraints, boundedness, provability induction, disproof convergence, negation / implication / inclusion–exclusion / affine expectation coherence, plus the buy-low/sell-high oscillation trader (`osc_profit_invariant`, `no_oscillation`) and **Cauchy convergence of beliefs (`belief_cauchy`)** over any Archimedean ordered field (`ℚ`).
- `Timely.lean`: **§4.2 Timely Learning** (`timely_provability_induction`, `timely_disproof_induction`, outpacing arbitrary deduction rates `reveal n`) and **§4.3 Calibration & Unbiasedness** (`DivergentWeighting`, `recurring_unbiasedness_lt`/`gt`, `recurring_calibration_limit`).
- `NonDogmatism.lean`: **§4.6 Non-Dogmatism & Finite Perturbations** (`exploitsStream_of_eventually_eq`, `isLogicalInductorStream_of_eventually_eq` `thm:ifp`, `nonDogmatism_pos`/`lt_one` `thm:nd`, `uniform_nonDogmatism` `thm:obu`) and **§4.7 Conditionals** (`condPrice` `def:condp`, `liftPortfolio` + exact profit identity `portfolioProfit_lift_eq`, `closure_under_conditioning` `thm:scon`).
- `Introspection.lean`: **§4.2 Preemptive Learning** (`preemptive_learning_lower`/`upper` `thm:tbo`), **§4.9–§4.10 Trust in Consistency & Halting** (`trust_in_finitistic_consistency` `thm:pac`/`thm:pazfc`, `disbelief_in_inconsistent_theories` `thm:incons`, `learning_halting_patterns` `thm:halts`, `learning_provable_nonhalting` `thm:loops`, `learning_not_to_anticipate_halting` `thm:dontwait`), **§4.11 Introspection & Paradox Resistance** (`introspection_in_interval`/`outside_interval` `thm:ref`, `paradox_resistance` `thm:lp`), and **§4.12 Self-Trust** (`no_expected_net_update_upper`/`lower` `thm:cee`/`thm:ceu`).
- `Construction.lean`: **§5 Algebraic Construction of `LIA`** — `fixedPoint_nonpos_profit` (`lem:fpl`), `marketMaker_not_exploits` (`lem:mm`), `IsBudgeted` + `budgeter_preserves_exploits` (`lem:budgeter`), `shiftTrader_exploits`, `tradingFirmTrader` + `tradingFirm_dominance` (`lem:tfdom`), and **`lia_is_logical_inductor` (`thm:lia`)**.
- `Features.lean`: **§3.3–§3.4 & §5 Expressible Features & Generalized Efficiency Classes** — `ExpressibleFeature` AST (`def:tf`, `eval_causal`, structural `abs_eval_le_bound`, expressible `ctsIndGtFeature`/`Lt`/`Between`), `DayStrategy` & `ExprStrategy` (`def:tradestrat`, `ExprStrategy.isCausal`, `dayProfit_le_l1Bound`), generalized **`EfficiencyClass`** (abstracting `def:ec` to any countably covered set of causal expressible strategies), `lia_is_logical_inductor_of_efficiencyClass` (discharging `TradingFirm` early-profit bounds automatically), and the closed-loop theorem `eventually_linear_le_expr`.
- `Polish.lean`: **Remaining Section 4 Paper Suite (100% `ℝ`-free over any `FloorRing` Archimedean ordered field such as `ℚ`)**:
  - **§4.2 Persistence of Knowledge (`thm:perkno`)**: `persistence_of_knowledge_upper`/`lower`/`persistence_of_knowledge`.
  - **§4.3–§4.4 Kelly Unbiasedness From Feedback (`thm:wub`) & Pseudorandom Frequencies**: Purely algebraic `ℚ`-native Kelly wealth divergence (`one_add_zpow_le_one_add`, `prod_one_add_unbounded_of_sum_unbounded` via Bernoulli + `Int.floor`, zero `log`/`exp`/`ℝ`), `kellyTrader`, `kelly_unbiasedness_from_feedback_lower`/`upper`, and `learning_pseudorandom_frequencies_lower`.
  - **§4.6 Parametric Traders, Occam Bounds (`thm:ob`), & Semimeasure Domination (`thm:dus`)**: Unified `kraft_occam_bounds` via `universalOccamTrader` over arbitrary Kraft-weighted claim families (`∑ wt_k ≤ 1`).
  - **§4.11–§4.12 Expectations of Probabilities (`thm:epr`) & Weighted Conditional Self-Trust (`thm:st`)**: `expectations_of_probabilities_upper`/`lower` and 3-leg arbitrage `self_trust` (`p * P n (Wclaim n) - ε < P n (Xw n)` eventually).

- `Structure.lean` & `Features.lean` (*structural unifications & standalone theorems*):
  - **Market Morphisms & Functorial Pullbacks (`MarketMorphism`)**: `isLogicalInductorStream_pullback`, `isLogicalInductorStream_antitone_traders`, `isLogicalInductorStream_affine`, `isLogicalInductorStream_negation_dual` (`P ↦ 1 - P`), and `isLogicalInductorStream_timeDilation` (`W.atDay (f n)`).
  - **Sequential Wait-Until-Settled Multi-Leg Arbitrage Meta-Theorem (`seqArb_eventually_false`)**: Unifies `timelyBuyTrader`, `selfTrustArbTrader`, `eprSellTrader`, and `condTrustTrader`, plus clean corollary **Iterated Expectations (`iterated_expectations_upper`, `thm:er`)**.
  - **Cutoff-Free `LIA` Bridge (`Features.lean`)**: `l1Cutoff` + `lia_is_logical_inductor_of_efficiencyClass_clean` automatically discharges both `hcut` and `htail_nonneg` from structural `l1Bound`s.
  - **Standalone Epistemic & Geometric Theorems**: **De Finetti / Limit Linear Coherence (`limit_linear_le`)**, **Truth-Teller Non-Uniqueness (`truthTeller_zero_unexploitable`, `truthTeller_one_unexploitable`)** contrasting with `paradox_resistance` and `Rati/Modal`, **Strictly Positive Measures Unexploitable (`probMeasure_isLogicalInductor`)**, and **Non-Convexity of Logical Inductors (`not_convex_isLogicalInductor_singleTrader`)**.
- `Decision.lean` (**LI-UDT, Classic Scenarios, & Demski–Garrabrant's Two Major Obstacles**):
  - `DecisionEnv`, `condUtil`, `li_udt_joint_upper`/`lower` (via `Structure.seqArb_eventually_false`), `li_udt_condUtil_accurate`, and universal optimal-action convergence `li_udt_selects_optimal` under exploration floor `η > 0`.
  - Classic scenarios mirroring `Rati/Modal/Decision.lean`: `li_five_ten_takes_ten`, `li_newcomb_one_boxes`, and `li_hitchhiker_pays`.
  - **Two Major Obstacles formalized as exact barrier theorems**:
    - **Obstacle 1A (`obstacle1_greedy_spurious_trap`)**: Without exploration, greedy LI-UDT is permanently trapped taking `$5` under a `Set.univ`-unexploitable market.
    - **Obstacle 1B (`obstacle1_summable_exploration_blindness`)**: Even with strictly positive summable exploration `p_n = (1/2)^(n+1)`, a market can set `condUtil n .take10 = 0` (100% wrong forever) while remaining unexploitable against every bounded-volume trader.
    - **Obstacle 2 (`obstacle2_one_shot_blindness`)**: Overwriting any Logical Inductor on any finite horizon `n < N₀` with inverted counterfactual payoffs preserves `IsLogicalInductorStream` (`thm:ifp`).
  - **Open-Minded Counterfactual Markets & Multi-Agent Games**:
    - `counterfactual_li_escapes_obstacle1` (zero-exploration counterfactual accuracy on open-minded `W_a`) vs. `self_knowledge_vacuity_collapse` (deterministic self-refutation collapses `W_a` into vacuity).
    - `LIGame`, `li_udt_best_response_against_reactive`, `li_pd_vs_fairbot_cooperates`, `li_pd_vs_defectbot_defects`, `li_pd_vs_cooperatebot_defects`, and `li_vs_li_pd_both_equilibria_unexploitable` (both `(C, C)` and `(D, D)` unexploitable in greedy LI vs. LI, contrasting with Löb's theorem in `Rati/Modal`).
  - **Multi-Agent Equilibrium Selection & Tiebreakers (`Decision.lean`, `Imprecise.lean`)**:
    - Exact PD responsiveness criterion `pd_responsiveness_iff`: cooperating beats defecting iff `P(B = C | A = C) - P(B = C | A = D) > 1/3`.
    - **Independent exploration destroys `(C, C)`** (`independent_exploration_destroys_cooperation`): independent randomization breaks logical correlation (`pC = pD = q`), giving `D` a strict `1/4` advantage for every `q ∈ [0, 1]`.
    - **Policy-level correlated counterfactuals uniquely select `(C, C)`** (`correlated_policy_counterfactual_selects_cooperation`) via `counterfactual_li_escapes_obstacle1` with zero exploration.
    - **Imprecise / Bid-Ask tiebreaking** (`Imprecise.lean`, `bidAsk_pd_maximin_vs_hurwicz`): Under a `Set.univ`-unexploitable Walley envelope with Knightian ambiguity `[0, 3/4]` on `C` and sharp `1/4` on `D`, Maximin (`α = 0`) locks into `(D, D)` whereas Hurwicz (`α > 1/3`, including pure Optimism / UCB `α = 1`) destabilizes `(D, D)` and prefers `C`; natural higher-level tiebreakers for overlapping equilibria are **Pareto/payoff dominance** (symmetric games) and **Bargaining neutral points (Nash / CoCo / ROSE)** (general asymmetric games), with `kraft_occam_bounds` keeping simple cooperative hypotheses alive against dogmatic `0`-lock-in.
- `Imprecise.lean` (**Imprecise / Bid-Ask Logical Induction — Bridge to Walley & Infra-Bayesianism**):
  - `BidAskMarket` (`bid ≤ ask`), superlinear `bidAskPortfolioProfit` (exact sharp-market reduction `bidAskPortfolioProfit_ofSharp`, positive homogeneity, and superadditivity `bidAskPortfolioProfit_add_ge`), `IsBidAskLogicalInductor`.
  - Coherent lower/upper prevision bounds (`bidAsk_eventually_bid_le`, `bidAsk_eventually_ask_ge`, `bidAsk_provability_straddle`), **Walley Credal Envelope Theorem (`walley_envelope_isBidAskLI`)** (any Knightian credal envelope is unexploitable against `Set.univ`), and **Maximin Infra-LI-UDT (`bidAsk_maximin_selects_optimal`)**.

**Clear Generalizations Ready to Build:**
  - **Constructive `ℝ`-Free Existence of `LIA` over `ℚ` (Brouwer → Sperner)**: Because `marketMaker_not_exploits` only requires `dayProfit ≤ (1/2)^(n+1)` (never exact `≤ 0`), finite rational-grid Sperner's Lemma yields a 100% constructive, `ℝ`-free existence proof over `ℚ`.
  - **Shrinking Credal / Localic `WorldStream`s**: Since `WorldStream` puts zero assumptions on `World` or `eval`, it directly admits prime filters of locales, credal sets of probability measures (`eval μ φ := μ(φ)`), and `ProvabilityAlgebra` models from `Rati/Modal`.
  - **Richer `EfficiencyClass` & Stateful Causal Transducers**: Adding algebraic cone closure axioms and causal fold/recurrence combinators to `ExprStrategy` so stateful traders (`kellyTrader`, `oscillationTrader`) live natively inside `ExprStrategy`.
  - **`ℚ`-Native Hedge / Online `MarketMaker` (`Online.lean`)**: Reusing `one_add_zpow_le_one_add` (`Polish.lean`) for log-free Multiplicative Weights / Blackwell approachability over `ℚ`.

**Next Logical Induction & Concrete-Algorithm Directions:**
- **Further LI-UDT & Infra Extensions:** Radical Probabilism, Universal Inductors, Bid-Ask `Construction` / `MarketMaker`, and Imprecise Bargaining.
- **Concrete Oracles & Learnable Algorithms (`Rati/LogicalInduction/Online.lean`):**
  - Explicit finite-world `Budgeter` instantiation of `IsBudgeted` on finite support projections (`2^{|supp|}` worlds).
  - Connect `fixedPoint_nonpos_profit` to a fixed-point oracle (Brouwer / Sperner) *and* build a **constructive online / no-regret / Blackwell-approachability** market maker so we have an actually executable/learnable inductor in Lean.
- **Full Continuous-Strategy Upgrade:** Optional refinement porting the remaining §4 discontinuous witness traders to continuous `ExprStrategy` instances that observe `W.atDay n` directly instead of taking an explicit `reveal : ℕ → ℕ`.

**Relationship with Modal Agents:**
- Ideally, a unified theory of logical uncertainty should *subsume* modal/Löbian agents—**but we should not assume standard Logical Induction already does this well**.
- A concrete goal is to run Modal Agents and Logical Inductors side by side on the same problems and deliberately study where they agree, diverge, or break.

---

### 3. Reexamining Probability & Chance for Embeddedness

Standard Kolmogorov measure theory assumes an external, complete $\sigma$-algebra of "world states," unobservable classical real equality, and breaks down when conditioning on measure-zero counterfactuals (such as non-taken actions of a deterministic agent).

**Directions to Explore:**
- **Pointfree / Localic Probability & Domain Theory (Vickers, Jones–Plotkin):** Replace point-sets with **frames/locales** of observable (semi-decidable) events, and replace exact reals with **lower reals** or **interval/localic reals** via continuous valuations. Scott-continuity yields domain-theoretic fixed points naturally—ideal for self-referential agents.
- **Measures, Randomness, and Sublocales (Alex Simpson):** Treat null sets and randomness via **sublocales** (nuclei). Conditioning on structural/logical facts or restricting to a "randomness sublocale" works even where point-set measure-zero conditioning fails.
- **Imprecise Probability, Coherent Lower Previsions (Walley), Infra-Bayesianism (Kosoy), & Game-Theoretic Probability (Shafer–Vovk):**
  - Pointfree probability with a *single* valuation still assumes sharp probabilities—missing Knightian uncertainty, adversarial/non-realizable environments, and computational boundedness.
  - Defining uncertainty via superlinear expectation functionals / acceptable gambles / infra-distributions over an abstract ordered ring/semiring directly unifies **imprecise probability** with **Logical Induction's trader/no-arbitrage criterion**.
- **Lean / Mathlib Status:** Mathlib `v4.36.0` includes `Locale`, `FrameAdjunction`, `Sober`, and `Order/Sublocale.lean`, providing basic frame/sublocale primitives, but lacks localic reals, continuous valuations, and measure-theoretic sublocales. Existing personal work in `../LocaleLean/` can be selectively ported/modernized when needed.

---

### 4. Multi-Agent Bargaining & Neutral Points

**Completed in `Rati/Bargaining/`:**
- `Axiomatic.lean` (**Axiomatic 2-Player Bargaining: Nash, Kalai–Smorodinsky, & ROSE Bargaining**, `ℝ`-free over any linearly ordered field `R`):
  - 2-player Nash & Kalai–Smorodinsky bargaining (`nashSolution_pareto`, `nashSolution_affine_invariance`, `nashSolution_symmetry`, `nashSolution_iia`, `nashSolution_unique`, `kalaiSmorodinsky_affine_invariance`/`symmetry`/`monotonicity`, concrete separation `nash_ne_kalaiSmorodinsky`, and TU coincidence `tuBargaining_nash_ks_eq` + `burrito_bargaining`).
  - **Post 2 Virtual-Currency Bridge (`isNashSolution_iff_virtualPriceSplit`)**: Purely algebraic `↔` equivalence between the Nash bargaining solution and equal virtual-currency surplus split at a supporting hyperplane (zero calculus, zero Hahn–Banach).
  - **ROSE Bargaining (`IsROSEBargainingPoint`, Post 4)**: Dual virtual-currency condition (`a₁(u₁ - p₁) = a₂(u₂ - p₂)`), `IsUtopiaPoint` & `isUtopiaPoint_unique`, affine invariance (`roseBargaining_affine_invariance`), disagreement-point ("oh no sharks") invariance (`roseBargaining_disagreement_invariance`), Random-Dictator dominance (`roseBargaining_dominates_randomDictator`), concrete separation showing Nash fails Random-Dictator dominance (`nash_not_dominating_randomDictator`), and `$9` widget settlement (`roseBargaining_tu_widget`).
- `Shapley.lean` (**Shapley Foundations, Harsanyi Dividends, & Post 2 Theorem 1**, `ℝ`-free over any `[Field R] [CharZero R]`):
  - Harsanyi dividends via `Rati.Math.Mobius` (`sum_powerset_harsanyiDividend`, `harsanyiDividend_of_sum_powerset`).
  - Full axiomatic Shapley value (`shapleyVal_linear`, `shapleyVal_nullPlayer`, `shapleyVal_symmetric`, `shapleyVal_efficiency`, Harsanyi's 1959 dividend formula `shapleyVal_eq_sum_dividends`, uniqueness `shapleyVal_unique`, and Diffractor's coalition-difference form `shapleyVal_eq_coalition_diff`).
  - **Post 2, Theorem 1 (`harsanyiSplit_iff_cocoSplit`)**: Coalition-Perfect Harsanyi Equilibrium $\iff$ Coalition-Perfect CoCo Equilibrium proved purely via Harsanyi dividends and member-restricted Möbius inversion (eliminating Post 2's Wolfram Alpha steps).
- `CoCo.lean` (**Strategic-Game CoCo Value & Threat Vulnerability — Posts 1–3**, `ℝ`-free over any linearly ordered field `R`):
  - 2-player CoCo decomposition (`decomp_unique`), Kalai–Kalai axioms (`coco_pareto`, `coco_shift_invariance`, `coco_collective_scale`, `coco_symmetry`, `coco_payoff_dominance`, `coco_action_monotonicity`, `coco_redundant_strategy_invariance`), Post 3's axiomatic lower-bound diagnosis (`axioms_force_coco_lower`), and Beach/Airport hotdog worked example (`hotdogGame_cocoValue`).
  - $n$-player CoCo decomposition (`coalitionCompGame_zero_sum`, `sum_coalitionCompPayoff_eq_self` via `Shapley.lean`, `nPlayerCoCo_efficiency`) plus Post 2 scale-and-shift invariance of Coalition-Perfect Harsanyi/CoCo splits (`isHarsanyiSplit_scale_invariance`, `isHarsanyiSplit_shift_invariance`).
  - **Post 3 Threat Vulnerability & Correlated Equilibria**: Cruciatus Curse extortion (`cruciatus_coco_gain`, `cruciatus_exact_half_extortion`), convexity of correlated equilibria (`correlatedEquilibrium_convex`), and immunity of correlated equilibria to strictly dominated curses (`correlatedEquilibrium_immune_to_strictly_dominated_curse`).
- `ROSE.lean` (**The ROSE Value for Strategic Games — Post 4**, `ℝ`-free over any linearly ordered field `R`):
  - **Toy-case 5-axiom uniqueness (`toyROSE_unique`)**: Exact 4-step proof from Pareto, Maximin, Threat-Resistance, Weak Redundancy Invariance, and Bob Action Monotonicity.
  - **2-player ROSE (`rose2₁`, `rose2₂`)**: Initiative/yielding Shapley equivalence (`rose2_initiative_yielding_eq`), Cruciatus-curse immunity (`rose2_cruciatus_immune`), and a 5-line proof of Diffractor's open 2-player Payoff Dominance conjecture (`rose2_payoff_dominance`, `rose2_payoff_dominance_strict`).
  - **Recursive $N$-player ROSE (`contextVal`, `initVal`, `roseVal`) & Propositions 3–13**: Exact `n = 2` coincidence (`roseVal_two_eq_rose2`), Linearity & Shift-Invariance (`roseVal_linear`, `roseVal_shift`), Pareto Efficiency (`initVal_pareto`, `roseVal_pareto`), `ℝ`-free Lipschitz continuity (`roseVal_lipschitz`), Surjective/Redundancy Invariance (`roseVal_surjective_invariance`), **Unified Perturbation Invariance (`roseVal_perturb_invariance`)** yielding both **Prop 7 (Threat-Resistance, `roseVal_threat_resistant`)** and **Prop 8 (Money-Redundancy, `roseVal_money_redundant`)**, Symmetry (`roseVal_symmetric`), Null Player (`roseVal_nullPlayer`), Maximin Dominance (`roseVal_ge_maximin`), Sub-Max (`roseVal_le_max`), and First-Mover Action Monotonicity (`initVal_first_action_mono`).
  - **3-player Bomb counterexample (`bomb_shapleyROSE_violates_maximin`)**: Proves naive Shapley-ROSE gives Bomb `-1/3 < 0 = maximin`, whereas recursive $N$-player ROSE gives `≥ 0`.
- `PayoffDominance.lean` (**Sharp Payoff Dominance Boundary for ROSE**, `ℝ`-free over any linearly ordered field `R`):
  - **Strengthened 2-player Payoff Dominance**: Half-surplus sandwich (`rose2_half_surplus_sandwich`, `_strict`: `initROSE₂ ≤ M/2 ≤ initROSE₁`), per-ordering Payoff Dominance (`rose2_initiative_payoff_dominance`), and quantitative gap preservation (`rose2_quantitative_payoff_dominance`).
  - **Positive $N$-player Theorems**: Restored for arbitrary $n$ under symmetry + constant gap (`roseVal_symmetric_const_payoff_dominance`), and for $n = 3$ under symmetric causal agency + passive third player (`roseVal_three_passive_sym_payoff_dominance`).
  - **Sharp $n = 3$ Counterexamples (Both Directions)**: Fails with passive third player when agency is asymmetric (`roseVal_bystander_violates_payoff_dominance`, $U_0 = U_1 + 1$ everywhere yet $11/2 < 9$), AND fails with 100% symmetric causal agency ($U(b,a,c) = U(a,b,c)$ for all 3 players, $U_1 < U_0$ everywhere) when the third player is active (`roseVal_fullSym3_violates_payoff_dominance`, $91 < 275/3$).
- `WeightedROSE.lean` (**Weighted / Asymmetric-Priority ROSE, Commitment Premium, & Endogenous Timing**, `ℝ`-free):
  - **Weighted ROSE (`weightedRoseVal`)**: Recovers `roseVal` on uniform weights (`weightedRoseVal_uniform`) and transfers every per-ordering axiom (Pareto, Linearity, Scaling, Shift, Lipschitz, Surjection, Unified Perturbation / Threat-Resistance / Money-Redundancy, Null Player, Maximin, Sub-Max, and 2-player Payoff Dominance) to *every* probability distribution over $S_n$ (the entire ROSE Order Polytope).
  - **Commitment Premium $\Lambda(G)$ (`commitmentPremium`)**: Exact symmetric first-mover advantage (`init_sub_yield_eq_commitmentPremium`), linear slope formula `weightedRoseVal_two_eq_commitmentPremium`, order-invariance iff $\Lambda = 0$ (`orderInvariant_two_iff_commitmentPremium_zero`), and concrete regime witnesses (`battleOfSexes_commitmentPremium_pos` $\Lambda = +10$, `matchingPennies_commitmentPremium_neg` $\Lambda = -2$, `oneSided_commitmentPremium_zero` $\Lambda = 0$).
  - **Endogenous Timing Meta-Game (`timingMetaGame`)**: Dominant-strategy timing (`timingMetaGame_dominant_early`, `timingMetaGame_dominant_wait`), tension collapse (`timingMetaGame_commitmentPremium_zero`), and the exact fixed-point theorem `rose2_timingMetaGame_fixedPoint` (`rose2 (timingMetaGame G) = rose2 G`).
- `NonProductive.lean` & `MixedNonProductive.lean` (**Non-Productive Side-Actions & Harm-Independent Proportionality**, `ℝ`-free + mixed `ℝ`):
  - `IsNonProductive i₀ δ`, exact closed form `isNonProductive_iff_posPart_sum_le` ($\delta_{i_0} + \sum_{j \neq i_0} \max(\delta_j, 0) \le 0$ — positive gifts never exceed self-cost, unifying Prop 7 Destruction and Prop 8 Money), exact `↔` invariance theorems (`roseVal_singlePerturb_invariant_iff`, `mixedRoseVal_singlePerturb_invariant_iff`), 3-player sharpness witnesses (`coalitionalLooting_breaks_roseVal`, `coalitionalLooting_breaks_mixedRoseVal`), and **Harm-Independent Quantitative Side-Action Proportionality** (`posExcess`, `initVal_singlePerturb_proportional`, `roseVal_singlePerturb_proportional`, `mixedRoseVal_singlePerturb_proportional`, `coalitionalLooting_harm_independent`: $|\Delta R| \le 2^n n \cdot (\delta_{i_0} + \sum_{j \ne i_0} \delta_j^+)^+$, completely independent of collateral harm).
- `AlphaCore.lean` (**Coalitional `α`-Core & Suffix-Maximin Failure of Recursive ROSE**, `ℝ`-free):
  - Coalitional `alphaMaximin` and `InAlphaCore` (`alphaMaximin_empty`, `alphaMaximin_univ`, `alphaMaximin_singleton`), plus the 3-player, 4-outcome `ℚ` witness `chainFrictionGame` proving `chainFrictionGame_alphaCore_nonempty` (`![0, 5, 5]`), `chainFrictionGame_suffix_violates_alphaMaximin` ($6 < 10$), `chainFrictionGame_roseVal_violates_alphaCore`, and `roseVal_not_in_alphaCore_even_when_nonempty`.
- `SuffixROSE.lean` (**Prefix–Suffix Duality, Suffix-Protected ROSE, Kingmaker Obstructions, & Canonical 2-Block Partitions**, `ℝ`-free):
  - **All-Prefix `α`-Maximin for Chain-ROSE**: `initVal_prefix_ge_alphaMaximin` proves standard Chain-ROSE protects *every* prefix coalition $\{ \sigma(0), \dots, \sigma(k-1) \}$ for all $n, \sigma, k$.
  - **Kingmaker Obstructions (`kingmakerGame`)**: A 3-player, 3-outcome game with unique nonempty `α`-core point `![0, 10, 0]` (`kingmakerGame_alphaCore_unique`) where Player `1` is a Null Player — proving **no** Pareto + Sub-Max rule can simultaneously protect both prefix and suffix coalitions (`no_joint_prefix_suffix_alphaMaximin`) and **no** Sub-Max (or Null-Player) rule can always select from a nonempty `α`-core (`no_alphaCore_selection_with_subMax`).
  - **Suffix-Protected ROSE (`suffixInitId` / `suffixInitVal` / `suffixRoseVal`)**: A new recursive $N$-player extension of `rose2` satisfying **ALL of Diffractor's Propositions 3–13** for arbitrary $n$ (Pareto, Linearity, Shift, polynomial $2n^2$ `ℝ`-free Lipschitz, Surjection, exact `IsNonProductive` Threat-Resistance, Symmetry, Null Player, Individual Maximin [passes Bomb!], Sub-Max, First-Mover Monotonicity, exact $n=2$ coincidence with `rose2`) **plus All-Suffix Coalitional `α`-Maximin** (`suffixInitVal_suffix_ge_alphaMaximin`).
  - **Non-Uniqueness of $N$-Player ROSE (`roseVal_ne_suffixRoseVal`)**: On `chainFrictionGame`, `suffixRoseVal 0 = 4/3 < 8/3 = roseVal 0` (with `suffixInitVal 1 = (0, 0, 10)` vs. Chain-ROSE `(4, 0, 6)`), proving Propositions 3–13 + $n=2$ coincidence do **not** uniquely determine Chain-ROSE for $n \ge 3$.
  - **Canonical Ordered-2-Block Evaluation (`block2Val`)**: Combines Chain-ROSE ($|E|=2$) and Suffix-ROSE ($|E|=1$) to guarantee **both** early block $E$ and late block $\bar E$ achieve at least their coalitional `α`-maximin (`block2Val_pareto`, `block2Val_both_blocks_ge_alphaMaximin`).
- `Timing3.lean` (**3-Player Endogenous Timing Meta-Game & TU Timing Collusion**, `ℝ`-free):
  - General $N$-player linear-extension timing meta-game `timingMetaGameN` (`compatiblePerms_nonempty`, `timingMetaGameN_constant_sum`) and 3-player ordered-2-block timing meta-game `blockTimingMetaGame3` (`blockTimingMetaGame3_constant_sum`).
  - Parallel-sum counterexample `bosMpGame = BoS(0,1) ⊕ MP(1,2)`: identical base value `![5, 6, 1]` under both Chain-ROSE and Suffix-ROSE (`bosMpGame_base_values`), identical 8-entry timing payoff table under both linear-extension and block-partition semantics (`bosMpGame_timing_payoffs`), and unique strict dominant-strategy equilibrium `(early, early, wait) ↦ (5, 5, 2)` (`bosMpGame_timing_strict_dominant`).
  - **TU Timing Collusion (`timing3_tu_collusion_gap`)**: Coalition `{0, 1}` guarantees `alphaMaximin = 11 > 10` by bribing Player `1` off its individually dominant `commitEarly` to `wait`.
  - **Universal Breakdown at $n = 3$**: Both **Reflective Timing Stability** (`timing3_chain_breaks_fixedPoint`, `timing3_suffix_breaks_fixedPoint`: both drift to `![11/2, 5, 3/2]`) and **Timing Order-Invariance** (`timing3_not_orderInvariant`) fail at $n = 3$.
- `ContactTime.lean` (**Contact-Time Invariance, Derived Default, Boundary Diagnostics, & IESDS Floors**, `ℝ`-free):
  - Two-sided pre-contact stage `PreContact` (unilateral sunk-cost moves, then a bargained continuation); history-aware `LateRule` vs. `historyBlind V`; strong `ContactTimeInvariantAt` and `WeaklyContactTimeInvariantAt`: the outcome may not depend on when negotiation begins.
  - **Go-it-alone values** `goAlone₁/₂` (a derived disagreement point) and the **characterization** `supports_iff` / `supports_iff_pareto`: a surplus-exhausting outcome is supportable by a secure late rule iff some efficient stage profile gives each player at least their go-it-alone value (witness `targetRule`, Pareto in every continuation).
  - **Derived-default split** `splitOutcome` (`splitOutcome_supported`, `splitOutcome_uniquelySupported`): Merlin `((v-c)/2, (v-c)/2)` (matching CoCo, `merlin_full_coco`), acquired Cruciatus `(0, 0)`, sale `(r + (v-r)/2, (v-r)/2)` (matching CoCo, `saleGame_coco`); endowed zero-cost Cruciatus still `(d/2, -d/2)`.
  - **Threat-resistance as a theorem & its boundaries**: `destructive_capability_earns_nothing`, `coco_root_cruciatus_unsupportable`, plus the three pure-maximin boundary counterexamples: profitable predation (`predation_unsupportable`, vacuous boundary), endowed costly/suicidal threats (`costlyCruciatus_maximin_splitOutcome`, worse than CoCo's `costlyCruciatusGame_coco_suicidal`), and bundled acquired threats (`bundledDoor_maximin_splitOutcome`).
  - **Generalized `ContinuationFloor` & IESDS / `undomFloor` security**: `supportsF_iff_pareto`, `splitOutcomeF_uniquelySupported`, `destructive_capability_earns_nothingF`, and `iesdsFloor k` (feasible `iesdsSec_add_le_maxSurplus`, monotone `iesdsSec₁_mono`/`iesdsSec₂_mono`, shift-invariant `iesdsSets_shift`). Under `undomFloor := iesdsFloor 1`, all endowed costly/suicidal threats earn `(0, 0)` (`costlyCruciatus_undom_splitOutcome`, beating both pure maximin and CoCo) and bundled acquired threats earn zero extra (`bundledDoor_undom_splitOutcome`, `bundledDoor_undom_uniquelySupported`), while preserving Merlin, Sale, acquired Cruciatus, and the exact `ε = 0` degeneracy (`cruciatus_endowed_undom_splitOutcome`).
  - `rose2_passive`, `rose2_recursion_consistent`, `rose2_merlin_not_weakly`, `rose2_root_merlin_not_strongly`, `coco_arms_iff`, `coco_not_weakly`.
  - **History-blind impossibility**: `weaklyContactTimeInvariant_forces_full_appropriation₁/₂`, `no_historyBlind_pareto_weaklyContactTimeInvariant`.
- `ExtensiveContact.lean` (**Extensive-Form Contingent Plans & Multi-Stage Contact-Time Invariance**, `ℝ`-free):
  - Arbitrary-depth `StageGame R` trees (over bundled `FinAct`), Sigma–Pi contingent-plan strategies `Strat₁`/`Strat₂`, canonical normal-form flattening `toNormalForm`, and **Bellman identities** (`StageGame.maxSurplus_toNormalForm`, `security₁_toNormalForm`, `security₂_toNormalForm`; plus `PreContact.fullExt` and `security₁_fullExt_oneSided`).
  - **Contingent-plan breakdown of ROSE & subgame vs. flattened `undomFloor` (`burnThreatPre`)**: `rose2_not_recursion_consistent_contingent` (`(v, v)` vs. `(v/2, 3v/2)`), `rose2_contingent_not_burn_resistant` (off-path suicidal burn button becomes a profitable cross-stage conditional threat in `fullExt`), and `undomFloor_flattened_vs_subgame` (`0` flattened vs. `v` subgame-recursive).
  - **Multi-stage `TreeRule` & Bellman floor emergence**: `FloorFamily` (`maximinFamily`, `iesdsFamily k`, `undomFamily`), `StageGame.floorRec_add_le_maxSurplusRec`, `TreeRule.subgameCTI_ge_floorRec`, and arbitrary-depth derived threat-resistance `multiStage_destructive_earns_nothing`.
  - **Carried-target midpoint recursion (`carriedRule`)**: arbitrary-depth `OneSidedTree` strict subgame-perfect CTI theorem (`carriedRule_spec`), and 2-stage **Cruciatus → Merlin** (`maxPunish_cruciatusMerlin_strict_requires_pos`, `cruciatusMerlin_carriedRule_spec`).
- `ThreatCharacterization.lean` (**Pinpointing Extensive-Form Threat-Resistance, IESDS Fixed Points, & Q2 Taxonomy**, `ℝ`-free):
  - Full simultaneous IESDS fixed point `iesdsFix` / `iesdsFixFloor` / `iesdsFixFamily` (`exists_undom_dominating₁/₂`, `iesdsSets_stabilize`, `iesdsSec₁_le_iesdsFixSec₁`).
  - **Leaf-level strict-dominance invariance & 1-round separation**: `iesdsSets_addAction₁_sandwich`, `iesdsFixFloor_addAction₁_strictDom`, `iesdsFixFloor_addAction₁_nonSurplus_invariant`, and `undomFloor_oneRound_drops_actor` (`v → 0` at round 1, restored to `(v, v)` at `iesdsFixFloor`).
  - **Exact `↔` stage-branch threat-resistance characterization**: `addStepBranch_invariant_iff` & `addStepBranch_carriedRule_invariant` (invariant iff non-productive and non-predatory, with zero restriction on harm to Player 2).
  - **Complete Q2 / $G'_\varepsilon$ taxonomy**: `q2Base_iesdsFix_split` (`(0, v)`), `q2CostlyThreat_iesdsFix_split` (`(0, v)` for any `ε > 0`), `q2CharityPerturb_iesdsFix_split` (`(v, 0)` — immune to reverse hostage-taking), `q2CondThreat_endowed_split` (`(v/2, v/2)` at exact `ε = 0` tie), and `q2CondThreat_acquired_earns_nothing` (`(0, v)` whenever acquiring even the `ε = 0` conditional threat costs `c > 0`).
- `TwoSidedCarried.lean` (**Two-Sided Multi-Stage Carried Targets & Bilateral Armament**, `ℝ`-free):
  - Simultaneous-move two-sided `StagePlan` trees, recursive `StagePlan.goAlone₁/₂`, and lower bound `TreeRule.follows_ge_goAlone`.
  - Symmetric carried-target midpoint recursion `carriedRule2` (`offPathTarget₁/₂`, `symmetricSplitTarget`, `carriedRule2_spec`: Pareto everywhere, `Φ`-secure at every leaf, strictly subgame-perfect CTI everywhere).
  - Exact two-sided `↔` branch-invariance (`addStageBranch₁_invariant_iff`, `addStageBranch₁_carriedRule2_invariant`, unconditional `liftStagePlan₁_goAlone₂`), plus 2-stage **Bilateral Armament → Mutual Exchange** (`bilateralArmingTree`, `bilateralArming_carriedRule2_spec`: `((v - c₁)/2, (v - c₁)/2)`, neither player arms).
- `MixedIESDS.lean` (**Mixed-Strategy Strict Dominance, Mixed IESDS Fixed Points, & Hedged-Threat Separation**, `ℝ`-free):
  - Finite probability distributions `FinDist α R S` over arbitrary ordered fields `R`, mixed strict dominance `IsMixedDom₁/₂`, elementary LP-free Mixed Maximal-Dominator Lemma (`eliminate_self_mixedDom₁/₂`, `substitute_mixedDom₁/₂`, `eliminate_set_mixedDom₁/₂`, `exists_mixedUndom_dominating₁/₂`), round-wise pure-IESDS refinement (`mixedIesdsSets_subset_iesdsSets`), finite stabilization (`mixedIesdsSets_stabilize`), and universally feasible `mixedIesdsFixFloor` / `mixedIesdsFixFamily`.
  - Exact leaf-level mixed-dominance invariance (`mixedIesdsSets_addAction₁_sandwich`, `mixedIesdsFixFloor_addAction₁_mixedDom`, `mixedIesdsFixFloor_addAction₁_nonSurplus_invariant`).
  - Sharp 3×2 **Hedged-Threat Separation** (`hedgedThreatGame v h d`): pure `iesdsFixFloor` fails to delete `(h, -d)` (`iesdsFixSec₂ = -d`, extortion `d / 2`, `hedgedThreatGame_pure_iesdsFix`), while `mixedIesdsFixFloor` deletes it in round 1 via `halfBoolDist` (`(v/2, v/2)`, `hedgedThreatGame_mixedIesdsFix`), alongside the exact pure-vs-mixed security monotonicity nuance (`hedgedThreat_pure_vs_mixed_security`: `mixedIesdsFixSec₁ = 0 < h = security₁ < v / 2`).
- `ImpreciseROSE.lean` (**Imprecise / Credal ROSE & Causal-DAG Order Polytopes**, `ℝ`-free):
  - Credal ordering envelopes `impreciseRoseLower` / `impreciseRoseUpper` over finitely-generated polytopes `conv { W α } ⊆ Δ(S_n)` (`impreciseRoseLower_le_convexWeight`, `convexWeight_le_impreciseRoseUpper`).
  - Full **Walley Coherent Lower/Upper Prevision** suite: maximin/sub-max sandwich, Pareto sum sandwich, positive homogeneity, shift equivariance, **parallel-sum superadditivity/subadditivity** (`impreciseRoseLower_parallelAdd_ge`, `impreciseRoseUpper_parallelAdd_le`), Lipschitz continuity, surjection/redundancy invariance, unified perturbation invariance, harm-independent proportionality, null player, and credal-refinement monotonicity.
  - **Full ROSE Order Polytope & 2-Player Ambiguity Width:** contains `roseVal` (`roseVal_mem_fullPolytope`), exact 2-player spread `fullPolytope_two_spread_eq_abs_commitmentPremium` (`upper - lower = |Λ(G)|`), sharp collapse iff `Λ = 0`, and full polytope collapse under `timingMetaGame` (`fullPolytope_timingMetaGame_sharp`).
  - **Causal-DAG Linear Extensions (`LinearExt`):** `dagPolytope_tighten` (causal edge tightening), `dagPolytope_unique_eq_initVal`, and **DAG-Automorphism Symmetry** (`dagPolytope_aut_symm` via `initVal_mul_symm`).

**Next Bargaining Directions:** *(see [BARGAINING_PHILOSOPHY.md](BARGAINING_PHILOSOPHY.md) for detailed philosophical analysis, counterexamples, and proof sketches)*
- **Higher-Order Timing & Multi-Block Extensions:** Characterize whether iterating $n = 3$ endogenous timing converges or cycles, extend `ImpreciseROSE` over the joint Chain-ROSE + Suffix-ROSE credal hull, and investigate Plackett–Luce / costly timing rules.
- **Conditional Threats, PDAI Duality, & Threat-Ecology Fixed Points:** Formalize the $G'_\varepsilon$ duality (conditional threats vs. charitable-option hostage-taking), test Q2 consistency/impossibility in an extended toy case, and connect bargaining norms $V$ to **Modal Agents** (`Rati/Modal/`), **Logical Inductors** (`Rati/LogicalInduction/`), and the ecological/UDT regress fixed point $V \leftrightarrow \mathcal{E}(V)$.

---

### 5. Singular Learning Theory (SLT)

**Targets & Formalization Strategy:**
- Full classical SLT relies on **Hironaka's resolution of singularities**, which is huge (though tackling targeted algebraic/blowup fragments in Lean is increasingly plausible over time).
- **Near-term / Structural SLT:** Formalize the **volume-scaling / zeta-function** formulation:
  - Define the RLCT $\lambda$ and multiplicity $m$ from small-loss volume scaling $V(\varepsilon) = \mu(\{w : K(w) < \varepsilon\}) \sim c\,\varepsilon^\lambda |\log \varepsilon|^{m-1}$ (or poles of $\zeta(z) = \int K(w)^z \varphi(w)\,dw$).
  - Prove free-energy / Bayesian generalization theorems directly from volume scaling, and compute exact RLCTs and phase transitions for concrete toy singular models (e.g., $K(x, y) = x^2 y^2$, rank-1 matrix factorization, simple ReLU/linear networks).
- **Searching for a More Natural Language:**
  - Asymptotics in $n \to \infty$ feel like forcing a structural/geometric phenomenon back into numeric land.
  - Explore non-asymptotic formulations:
    - **Multiplier ideals & jumping numbers** (order-theoretic / valuation-theoretic invariants of singularities where the RLCT is the smallest jumping number).
    - **Sublevel filtrations & tropicalization:** Treating $U_\varepsilon = \{K < \varepsilon\}$ as a decreasing filtration (germ / pro-object of open sublocales around the optimal set $W_0$), where Bayesian inference as $\beta \to \infty$ tropicalizes to optimization and SLT measures the leading geometric obstruction to naive tropicalization.
- **Longer-term synthesis:** Connect singular learning geometry (phase transitions, inductive bias, effective complexity) to bounded/logical induction and misspecified or embedded agents.

---

### 6. Anthropics and Pattern Physics *(active)*

**Core Critique:**
- Standard anthropic frameworks (**SSA** vs. **SIA**) assume reality can already be cleanly sliced into discrete "observer-moments" or reference classes—an assumption that breaks down in physical reality just like sharp agent/environment boundaries do.

**Direction:**
- Take a **detached, third-person view** over simple **toy physics** (e.g., cellular automata, reversible circuits, or small dynamical worlds) where algorithms/computations appear as **physics-blobs**—instantiated, approximately copied, or replicated across space and time.
- Study how *particular cutouts*, conditioning rules, and logical dependencies behave from outside the agent: what makes a cutout "good" or self-consistent, and how logical correlation across replicated blobs interacts with decision theory, Cartesian frames, and sublocale conditioning.

---

The first experiments now separate a circuit’s accessible signal, the outcome it forecasts, the scoring rule, and the intervention protocol that deploys its source. The [delay example](../Rati/Physics/Delay.lean) separates pairwise identification from uniform finite access. The [embedded circuit](PATTERN_PHYSICS.md#self-location-from-inside-a-circuit) now investigates its own wiring by deciding whether to probe. Its decision determines which locations remain possible after a reply. Further work on self-location and implementation is described in the [research questions](PATTERN_PHYSICS.md#research-questions).

## Original bootstrapping roadmap

1. **Phase 1 — Modal Agents & Classic UDT Core**
   - Abstract provability logic (GL) + Löbian agents + classic decision problems (Newcomb, Hitchhiker, Counterfactual Mugging, Twin PD).
   - Keep numeric/utility/probability types thin and clean so later generalizations don't require rewriting proofs.
2. **Phase 2 — Generalized Logical Induction & Concrete LI-UDT Tests**
   - Abstract deductive/observational stream + trader algebra over `ℚ` + market criterion.
   - Core LI theorems (coherence, provability induction, calibration) and concrete LI-UDT experiments—comparing directly against Modal Agents and surfacing failure modes / algorithmic bottlenecks.
3. **Phase 3 — Probability Refactor & Bargaining**
   - Use the exact pain points from Phases 1–2 to design the non-classical probability layer (pointfree/sublocales + lower/interval reals + coherent lower previsions / infra-Bayesianism, optionally porting pieces of `../LocaleLean/`).
   - Axiomatic bargaining formalization (Nash, CoCo, ROSE, neutral points) and bridges to modal/LI agents.
4. **Phase 4 — Natural SLT & Detached Anthropics**
   - Volume-scaling / sublevel-filtration / toy-model SLT formalization and exploration of non-asymptotic languages.
   - Toy-physics experiments for detached anthropics, replicated computation blobs, and Cartesian frames.

---

## Open Questions to Keep Revisiting

- What is the *smallest* algebraic structure on prices/valuations needed to prove Logical Induction's core theorems without invoking classical $\mathbb{R}$?
- Where exactly does standard Logical Induction fail to capture modal/Löbian reasoning (or vice versa) on concrete UDT scenarios?
- Can coherent lower previsions / infra-distributions be defined *directly* over locales/sublocales (combining Simpson-style randomness/conditioning with Knightian uncertainty)?
- Does Diffractor's notion of a neutral point / ROSE value extend cleanly when agents only have *imprecise* or *logical* uncertainty about each other's programs?
- What is the cleanest order-theoretic / geometric invariant that captures SLT's RLCT & phase transitions without starting from $n \to \infty$ asymptotics?
- In a toy physics world with replicated computation blobs, what formal criterion distinguishes a "natural" agent cutout from an arbitrary gerrymandered one?
