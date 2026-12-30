# Rati

*This README was written by AI.*

Rati is a Lean 4 research project about **embedded agency**. The reasoner is part of the world it studies. Its memory occupies physical space, its proofs take time, and another program can react to the code it chooses to run.

**What can a reasoner afford to forget and still make the right choice?** Rati pairs small, executable experiments with proofs that explain when the answer changes.

[Control Plane (`docs/STATUS.md`)](docs/STATUS.md) · [Interactive Agent Chart](docs/map/README.md) · [Multi-Agent Charter](AGENTS.md) · [Run the example](#run-the-example) · [Explore the research](#explore-the-research) · [Check the library](#check-the-library)

**Start with the [Research Control Plane](docs/STATUS.md)** for the live, machine-verified overview of every pillar (core theory vs. quarantined sprawl), cross-pillar bridges, prioritized frontiers, and pruning queue — or open the [Aligned-Agent Chart](docs/map/README.md) for pairwise interactions between alignment mechanisms.

## Can you choose a program without identifying your opponent?

You cooperate in a trial round of the Prisoner's Dilemma. Your opponent cooperates too. Now you have to install a program for a fresh match against the same opponent. The opponent has no memory of the trial.

One possible opponent always cooperates. The other, **FairBot**, cooperates if it can prove that its own cooperation implies yours. Both would have cooperated in the trial. You cannot read the opponent's code, but the program you install can reason about it.

The table shows your payoff, with the best result in each column in bold.

| Program you install | Against FairBot | Against an unconditional cooperator |
|:---|---:|---:|
| Always cooperate | **3/4** | 3/4 |
| Always defect | 1/4 | **1** |
| PrudentBot | **3/4** | **1** |

**Only PrudentBot matches the best payoff in both columns.** Before cooperating, it looks for proofs that its opponent will cooperate with it and would defect against an unconditional defector. FairBot passes both tests. The unconditional cooperator fails the second. You can leave the distinction to the program you install.

### How much is that reasoning worth?

Suppose the probability of facing FairBot is $q$. Against FairBot, PrudentBot gains $1/2$ over always defecting. Against the unconditional cooperator, it gains $1/4$ over always cooperating. To beat **both** fixed moves in expectation, its extra cost $c$ per match must be less than the smaller expected gain.

$$
c < \min\left(\frac{q}{2},\frac{1-q}{4}\right).
$$

![PrudentBot wins below a cost threshold that rises from zero to 1/6 at a FairBot probability of 1/3, then falls to zero. Above it, defection wins to the left and cooperation to the right.](docs/figures/program-choice.svg)

The break-even price peaks at $1/6$ when $q = 1/3$. At that point all three programs earn $3/4$ in expectation. Here the cost is an assumption. The [deadline](docs/DEADLINE.md) and [investment](docs/INVESTMENT.md) experiments ask how much time and hardware it takes to match PrudentBot's payoffs.

[Read the derivation](docs/RESEARCH_MAP.md) or open [ProgramChoice.lean](Rati/Bridge/ProgramChoice.lean). The theorem `modal_sound` connects the table to the rules of the [modal agents](Rati/Modal/Agents.lean), and `cost_iff` proves the price threshold.

## Run the example

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The project pins [Lean](lean-toolchain) and [mathlib](lakefile.toml) to version 4.36.0.

```sh
lake exe cache get
lake build examples/ProgramChoice.lean
lake env lean examples/ProgramChoice.lean
```

The first command fetches prebuilt mathlib files. The last command runs the [example](examples/ProgramChoice.lean) again so you can see its output even after a cached build. The first two lines are

```text
"Common optimal fixed moves = 0"
"Only PrudentBot works = true"
```

The last line counts optimal subsidy decisions for a population with a hidden trait. Both types produce the same headcount without a subsidy. At one generation, withholding the subsidy is optimal for either type. At two generations, the best choice depends on the type.

Both experiments use the same [decision test](Rati/Physics/DecisionMemory.lean). For each possible record, **is there an action that works in every situation consistent with that record?** The [finite checker](Rati/Physics/DecisionCheck.lean) lists those actions with `options` and gives counterexamples to a proposed action with `against`.

## Explore the research

| Start with | A question or result |
|:---|:---|
| [Pattern physics & spatial worlds](docs/PATTERNS.md) | Spatial local laws, lightcones, observer-free tickets, reversible copy costs, and hidden-test lifetime bounds (alongside [control & memory](docs/PATTERN_PHYSICS.md)). |
| [Decision memory](docs/DECISION_MEMORY.md) | Allow a deleted premise to be restored. The record grows from zero bits to one per conclusion. |
| [Shared concepts & condensation](docs/CONDENSATION_SYNTHESIS.md) | Common knowledge, learnable parts, Gray–Wyner tension, minimax decision tables, and universal histogram archives for arbitrary finite sources. |
| [Singular learning theory](docs/SLT.md) | Vendored Watanabe [Wat09] free energy, resolution, and Bayes/Gibbs equations of state, bridged to Blackwell dominance, batching, and [logical induction & concept reuse](docs/LOGICAL_SLT.md). |
| [Memory over time](docs/APPROXIMATE_MEMORY.md) | Suppose the next use is worth $1/(n+1)$ after $n$ uses. Five states limit the loss on one decision to 1/10. Why does every finite memory fail to guarantee a uniform bound over [repeated purchases](docs/LIFETIME_REGRET.md#two-checked-examples)? |
| [Time and value](docs/TIME_GRANULARITY.md) | Split the morning into two entries. Summing the recorded rates now favors a different treatment. Weighting by duration preserves the choice. |
| [Human values, care & authority](docs/HUMAN_CARE.md) | Abstract value representation, bounded pull, reflection, endorsement, and why predicting a person's choice does not automatically justify overriding them. |

The [research vision](docs/VISION.md) gives the wider context. Expand a topic below for the notes, Lean statements and worked examples.

<details>
<summary><strong>Programs, proof search and logical induction</strong></summary>

| Question | Start here |
|---|---|
| Can the planner choose a program without identifying the opponent? | [Synthesis](docs/RESEARCH_MAP.md), [finite checker](Rati/Physics/DecisionCheck.lean), [market theorem](Rati/Bridge/MarketOrder.lean), [program choice](Rati/Bridge/ProgramChoice.lean), [example](examples/ProgramChoice.lean) |
| How does a program reason about another program or itself? | [Modal agents and logical induction](docs/MODAL_AND_LI_DIRECTIONS.md) |
| What have we learned about logical induction? | [Results and limits](docs/LOGICAL_THEORY.md), [the announcement game](docs/LOGICAL_ANNOUNCEMENTS.md), [portfolio chains](docs/LOGICAL_CHAINS.md), [why one bit of memory can matter](docs/LOGICAL_PORTFOLIO_TREES.md#when-is-one-bit-necessary) |
| What can polynomial-time traders exploit? | [Prediction, portfolio risk and time bounds](docs/LOGICAL_COMPLEXITY.md), [Lean criterion](Rati/LogicalInduction/ForecastCriterion.lean), [singular learning and search costs](docs/LOGICAL_SLT.md) |
| When should a learner split observations into concepts? | [Isolation, training costs and regret](docs/LOGICAL_ROUTING.md), [learned partition](RatiSLTExamples/InductionCopies.lean) |
| When does a safe market exist, and can one rule learn it? | [Path and existence tests](docs/LOGICAL_UNIVERSAL.md), [online learning and exact capital bounds](docs/LOGICAL_BRANCHING.md), [which concepts matter](docs/LOGICAL_RECORDS.md), [theory in Lean](Rati/LogicalTheory.lean) |
| When should a reasoner pay for a proof that might help later? | [Research tree](docs/LOGICAL_INDUCTION_TREE.md), [proof search](docs/LOGICAL_INDUCTION_PROTOCOL.md), [trained stopping and lemma reuse](docs/LOGICAL_DECISIONS.md), [what survives simplification](docs/LOGICAL_RESIDUALS.md), [train and replay one file](docs/LOGICAL_ACQUISITION.md#running-it) |
| Can a purchase policy transfer to unfamiliar proof files? | [Learning when to buy](docs/LOGICAL_ACQUISITION.md), [paying for information](docs/LOGICAL_INSPECTION.md), [looking up a definition](docs/LOGICAL_ALTERNATIVES.md), [protecting against workload changes](docs/LOGICAL_ROBUSTNESS.md) |
| Can a critic check a whole set of prices before the prover acts? | [Adaptive traders](docs/LOGICAL_INDUCTION_FRONTIERS.md#b1-choice-from-the-past), [runnable example](examples/Adaptive.lean), [price correction](docs/LOGICAL_PRICE_DISTANCE.md), [verified purchase cutoffs](examples/QuoteChoice.lean) |
| Which concepts must a market learn to price unseen expressions? | [Logical learning](docs/LOGICAL_LEARNING.md), [Lean entry point](Rati/LogicalLearning.lean), [one-label transfer](examples/concept_training.py), [learning from contexts](examples/context_learning.py) |
| When can a learner publish safe prices from partial information? | [Foundations](docs/LOGICAL_INDUCTION_TREE.md#the-theory-path), [Lean entry point](Rati/LogicalTheory.lean), [reconstruction](docs/LOGICAL_RECONSTRUCTION.md), [computable trading](docs/LOGICAL_TRADERS.md), [combining observations](docs/LOGICAL_POOLING_BITS.md), [advance trading](docs/LOGICAL_ADVANCE.md), [finite and infinite groups](docs/LOGICAL_PERSONAL.md) |
| What can be inferred from a market that resists exploitation? | [Logical induction](Rati/LogicalInduction/Market.lean), [decision barriers](Rati/LogicalInduction/Decision.lean) |
| Can a timeout replace a proof or an observation? | [Deadlines and calibration](docs/DEADLINE.md), [resource bounds](Rati/Bridge/Deadline.lean), [timing memory](Rati/Bridge/TimingMemory.lean), [probe value](Rati/Bridge/ProbeValue.lean), [example](examples/Deadline.lean) |
| What should persist when reasoning has setup costs? | [Investment and memory](docs/INVESTMENT.md), [compression theorem](Rati/Bridge/Cache.lean), [optimizer](Rati/Bridge/Investment.lean), [one-slot formula](Rati/Bridge/OneSlot.lean), [example](examples/Investment.lean) |
| When is it safe to update on an observation? | [Cartesian frames and policy choice](docs/FDT_UDT_CARTESIAN_DESIGN.md), [lossless updating](Rati/Cartesian/Structure.lean) |

</details>

<details>
<summary><strong>Physical experiments, sensors and self-location</strong></summary>

| Question | Start here |
|---|---|
| What can a circuit learn or change? | [Experiments](Rati/Physics/Experiment.lean), [forecasts](Rati/Physics/Forecast.lean), [selection](Rati/Physics/Selection.lean) |
| Can a circuit infer its own wiring? | [Self-location from inside a circuit](docs/PATTERN_PHYSICS.md#self-location-from-inside-a-circuit), [proofs](Rati/Physics/SelfLocation.lean) |
| Can a circuit trust its sensor? | [Sensor uncertainty](docs/PATTERN_PHYSICS.md#can-the-circuit-trust-its-sensor), [independent faults](Rati/Physics/Reliability.lean), [selective faults](Rati/Physics/SelectiveFaults.lean) |
| When does reconsidering cost the circuit? | [Abstention and commitment](docs/PATTERN_PHYSICS.md#should-the-circuit-reconsider), [proofs](Rati/Physics/Reconsideration.lean) |
| Can the circuit revise a reply safely? | [Partial updating](docs/PATTERN_PHYSICS.md#partial-updating-with-a-shared-fault-allowance), [proofs](Rati/Physics/PartialUpdate.lean), [warning light](Rati/Physics/Warning.lean), [example](examples/PartialUpdate.lean) |
| What must survive from an unrealized branch? | [Memory bounds](docs/PATTERN_PHYSICS.md#how-much-of-the-unseen-branch-must-survive), [exact encoders](Rati/Physics/BranchMemory.lean), [cost of forgetting](Rati/Physics/MemoryLoss.lean), [example](examples/BranchMemory.lean) |

</details>

<details>
<summary><strong>Counterfactuals, memory and calibration</strong></summary>

| Question | Start here |
|---|---|
| What survives a change to a logical dependency? | [Counterfactuals](Rati/Counterfactual/README.md) |
| Is there a unique best way to group counterfactuals? | [Decision memory](docs/DECISION_MEMORY.md), [general criterion](Rati/Physics/DecisionMemory.lean), [shared premise](Rati/Counterfactual/SharedPremise.lean), [example](examples/DecisionMemory.lean) |
| Which bits should a circuit store when it can buy observations? | [Paid observation](docs/DECISION_MEMORY.md#paying-for-observations), [adaptive tests](Rati/Physics/Sensing.lean), [parity](Rati/Counterfactual/Parity.lean), [examples](examples/PaidObservation.lean) |
| Can a circuit use its own hardware choices as memory? | [Sensor protection](docs/DECISION_MEMORY.md#investing-in-future-observations), [proofs](Rati/Counterfactual/Protection.lean), [examples](examples/Protection.lean) |
| When can a later circuit recover a physical trace? | [Physical traces](docs/PHYSICAL_TRACES.md), [propagation](Rati/Physics/Propagation.lean), [decision costs](Rati/Counterfactual/TraceMemory.lean), [examples](examples/Traces.lean) |
| What must persist between observations? | [Streaming memory](docs/STREAM_MEMORY.md), [state bounds](Rati/Physics/PulseMemory.lean), [the role of a clock](Rati/Physics/StreamClock.lean), [examples](examples/StreamMemory.lean) |
| Which errors should a one-bit circuit accept? | [Decision loss](docs/PULSE_LOSS.md), [fresh randomness](Rati/Physics/FreshCoins.lean), [persistent randomness](Rati/Physics/SharedCoins.lean), [examples](examples/PulseRisk.lean) |
| What if the meaning of a stored bit drifts? | [Convention drift](docs/CONVENTION_DRIFT.md), [optimal risk](Rati/Physics/ConventionRisk.lean), [detecting changes](Rati/Physics/ConventionAlarm.lean), [examples](examples/ConventionDrift.lean) |
| Did the world change, or did the meaning of memory change? | [Self-calibration](docs/SELF_CALIBRATION.md), [memory bounds](Rati/Physics/CalibrationMemory.lean), [probabilistic diagnosis](Rati/Physics/CalibrationRisk.lean), [examples](examples/SelfCalibration.lean) |
| What if neither memory nor the sensor is a trusted reference? | [Relative calibration](docs/RELATIVE_CALIBRATION.md), [identification](Rati/Physics/RelativeIdentification.lean), [hidden state](Rati/Physics/RelativeHidden.lean), [examples](examples/RelativeCalibration.lean) |

</details>

<details>
<summary><strong>Shared concepts, condensation & singular learning</strong></summary>

| Question | Start here |
|---|---|
| What can observers recover independently, and when does a perfect condensation exist? | [Synthesis](docs/CONDENSATION_SYNTHESIS.md), [Condensation foundations](docs/CONDENSATION.md), [canonical theorem](Rati/Condensation/Canonical.lean), [common knowledge](Rati/Condensation/CommonKnowledge.lean), [examples](examples/Condensation.lean) |
| How do Gray–Wyner tension, universal archives, and disclosure behave on arbitrary finite sources? | [Two-reader tension](Rati/Condensation/TwoReaderTension.lean), [universal archive](Rati/Condensation/UniformArchive.lean), [fitting dichotomy](Rati/Condensation/FittingCriterion.lean), [disclosure](Rati/Condensation/Disclosure.lean) |
| How does Watanabe Singular Learning Theory connect to Blackwell comparison, logical induction, and concept reuse? | [SLT guide](docs/SLT.md), [SLT & logical induction](docs/LOGICAL_SLT.md), [Blackwell monotonicity](RatiSLT/Blackwell.lean), [product coin](RatiSLTExamples/ProductCoin.lean) |

</details>

<details>
<summary><strong>Preferences, infinite histories and lifetime regret</strong></summary>

| Question | Start here |
|---|---|
| Which choices survive when both worlds have infinite value? | [Comparing histories before counting](docs/HISTORY_ORDER.md), [order proofs](Rati/Bridge/HistoryOrder.lean), [infinite ethics, discounting and copies](docs/INFINITE_ETHICS.md), [limit proofs](Rati/Bridge/InfiniteEthics.lean) |
| When does changing the timestep change a preference? | [Time and counting](docs/TIME_GRANULARITY.md), [proofs](Rati/Bridge/TimeGranularity.lean), [clock examples](examples/TimeGranularity.lean) |
| How much of the past must survive to rank every continuation? | [Temporal compression](docs/TEMPORAL_COMPRESSION.md), [minimal state](Rati/Bridge/TemporalCompression.lean), [memory bounds](Rati/Bridge/PreferenceMemory.lean), [examples](examples/TemporalCompression.lean) |
| When does finite memory keep errors small indefinitely? | [Approximate temporal compression](docs/APPROXIMATE_MEMORY.md), [regret](Rati/Bridge/ApproximateMemory.lean), [sharp bounds](Rati/Bridge/FadingMemory.lean), [examples](examples/ApproximateMemory.lean) |
| When do choices that change future preferences admit bounded lifetime regret? | [Lifetime regret](docs/LIFETIME_REGRET.md), [potentials](Rati/Bridge/LifetimeRegret.lean), [consumption](Rati/Bridge/Consumption.lean), [fixed prices and renewal](Rati/Bridge/FixedPrice.lean), [examples](examples/LifetimeRegret.lean) |

</details>

<details>
<summary><strong>Reward learning, human agency and bargaining</strong></summary>

| Question | Start here |
|---|---|
| When does a small alignment error change a decision? | [Results and limits](docs/IRRATIONALITY_MASTER_INDEX.md), [soft edges](docs/SOFT_EDGES_HIERARCHY_AND_BARGAINING.md) |
| What if a decision affects something the agent can never observe? | [World utility](docs/WORLD_UTILITY.md), [extending values](docs/VALUE_EXTENSION.md) |
| Can someone value how they come to change their mind? | [Reflection](docs/REFLECTION.md), [proofs](Rati/Bridge/Reflection.lean) |
| Will a more accurate agent still welcome correction? | [Correction and review](docs/CORRECTION_BASIN.md), [proofs](Rati/Bridge/CorrectionBasin.lean) |
| When does caring about someone give them the final say? | [Human welfare and deference](docs/HUMAN_CARE.md), [proofs](Rati/Bridge/HumanCare.lean) |
| How do timing, threats and identity affect negotiation? | [Bargaining](docs/BARGAINING_PHILOSOPHY.md) |

</details>

## Check the library

```sh
python3 docs/map/build.py --check   # Verify control plane, agent chart, and sprawl caps
lake build                          # Build the library imported by Rati.lean
lake test                           # Check the Lean examples, including their guards
```

[Singular learning theory](docs/SLT.md) has separate targets in the same workspace:
- `lake build RatiSLT RatiSLTExamples` for the core SLT bridges, [SLT ↔ logical induction & concept reuse](docs/LOGICAL_SLT.md), and the product coin.
- `lake build RatiSLT.Analytic` for the general empirical result via `SLT.FreeEnergy`.
- `bash tools/check_slt.sh` for the full vendored SLT theory, resolution proofs, and axiom audit.

To check every module under `Rati/`, use the [CI command](.github/workflows/lean_action_ci.yml):

```sh
find Rati -name '*.lean' -print0 | xargs -0 lake build
```

**What Lean checks.** Every theorem is machine-checked with zero `sorry` and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See [docs/STATUS.md](docs/STATUS.md) for the live inventory of pillars, verified claims graded by reach and scope, cross-pillar bridges, and open frontiers.
