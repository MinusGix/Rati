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
| [Pattern physics](docs/PATTERN_PHYSICS.md) | Two circuits emit identical signals. Invert one input and their outputs diverge. |
| [Decision memory](docs/DECISION_MEMORY.md) | Allow a deleted premise to be restored. The record grows from zero bits to one per conclusion. |
| [Shared concepts](docs/CONDENSATION_SYNTHESIS.md) | Each bit on one instrument is independent of each bit on the other. Yet both instruments can tell whether the other's two bits agree. |
| [Learning what to save](docs/CONDENSATION_RECORDS.md) | For the same three rewards, preserving facts, reliable choices and all values takes one, three and six labels. With [weaker evidence](docs/LEARNING_FORECAST_MEMORY.md) the counts become one, one and a growing alphabet. |
| [One bit per person](docs/SLT_ONE_BIT.md) | Everyone can answer the same randomized question for a mean. An infinite-range distribution requires a growing question list. [Flips and erasures](docs/SLT_LINKS.md) of the same guessing accuracy can change whether learning is possible. |
| [One question for everyone](docs/SLT_COMMON_QUESTION.md) | The [minimum number of questions](docs/SLT_DIMENSION.md) is the number of independent averages needed by the decision, once the data suffice. [One follow-up](docs/SLT_FOLLOWUP.md) cuts the questions used for mean absolute deviation from a growing list to two. [Two actions](docs/SLT_GATE.md) give an exact cost for the private coin needed to measure a sum of moments. |
| [Pool first or ask each person?](docs/SLT_BATCH_BITS.md) | The same noisy bits can transmit a whole population law when one person sees the panel first. Even adaptive questions to individuals can leave only constants learnable. |
| [One bit per person, kept over time](docs/SLT_RETAINED_BITS.md) | A single question about two actions can recover a whole distribution. A schedule chosen in advance matches all local feedback protocols for continuous estimation. |
| [Choose a bit before learning the task](docs/SLT_TABLE_DECISIONS.md) | Preparing for a single unequal prediction cost can prepare us for every price and a second task with many tied choices. |
| [How many questions should we prepare?](docs/SLT_PRICE_QUESTIONS.md) | One tailored question serves a known price. Any two prices need two questions on a fresh panel, and those two cover all positive prices. |
| [How expensive is a wrong choice?](docs/SLT_BALANCED_MARGIN.md) | Find two plausible populations with equal stakes on opposite sides. Their largest common stake bounds the worst Bayes regret within a factor of eight. Both endpoints are sharp. |
| [Ten labels for any two-state instrument](docs/LEARNING_TWO_STATE_RECORDS.md) | A single record preserves the value of every bounded decision under every prior to within half a percentage point. An instrument with eleven readings makes this sharp. |
| [Memory over time](docs/APPROXIMATE_MEMORY.md) | Suppose the next use is worth $1/(n+1)$ after $n$ uses. Five states limit the loss on one decision to 1/10. Why does every finite memory fail to guarantee a uniform bound over [repeated purchases](docs/LIFETIME_REGRET.md#two-checked-examples)? |
| [Time and value](docs/TIME_GRANULARITY.md) | Split the morning into two entries. Summing the recorded rates now favors a different treatment. Weighting by duration preserves the choice. |
| [Human welfare and authority](docs/HUMAN_CARE.md) | An assistant can predict a person's informed choice perfectly. What reason does it have to leave them the final say? |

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
<summary><strong>Shared concepts, noisy parity and grouping</strong></summary>

| Question | Start here |
|---|---|
| How do recoverability, compression and prediction differ? | [Core results in one example](docs/CONDENSATION_SYNTHESIS.md), [overview and research directions](docs/CONDENSATION_FRONTIERS.md), [two optima with very different prediction errors](Rati/Condensation/ParityRiskSolution.lean), [the limit for many pairs](docs/CONDENSATION_BLOCKS.md), [one hardest decision against every affordable archive](docs/CONDENSATION_MINIMAX.md), [one archive for all finite laws on a fixed alphabet](docs/CONDENSATION_UNIVERSAL.md), [matching bounds at every length](docs/CONDENSATION_LENGTH.md), [when long words beat all short private masks](Rati/Condensation/BlockGap.lean), [one decision table for all finite tasks](docs/CONDENSATION_DECISIONS.md), [all attainable public experiments](docs/CONDENSATION_EXPERIMENTS.md) |
| Which equally cheap record should a later scientist keep? | [Two test settings order the frozen parity codes](docs/PARITY_FROZEN.md), [exact comparison of repeated binary mixtures](Rati/Learning/MixtureComparison.lean), [a decision where 43 times the sample size cannot compensate](Rati/Condensation/ParityFrozenTask.lean) |
| What if an observer can bet on several pairs at once? | [Exact public views](docs/CONDENSATION_EXACT.md), [sharp cutoff for how many positions](docs/CONDENSATION_ORDER.md), [the jump from one position to two](docs/CONDENSATION_SINGLE.md), [matching finite bounds with private masks](Rati/Condensation/ParityFinitePrice.lean), [why any fixed information loss changes the price](docs/CONDENSATION_OVERLAP.md), [all finite observations in one table](docs/CONDENSATION_PRICES.md) |
| Which local distinctions can be discarded? | [Forecast partitions, private costs and a finite decision region](docs/CONDENSATION_FORECASTS.md), [support bounds](Rati/Condensation/MaskValue.lean) |
| Can we infer noisy parity from counts alone? | [A nine-cell example](docs/PARITY_RECOVERY.md), [exact recognition](Rati/Condensation/ParityCheck.lean), [covariance fit](Rati/Condensation/ParityScan.lean) |
| Which questions can independent draws answer? | [Uniform and pointwise learning](docs/LEARNING_CLASSIFICATION.md), [almost-sure learning and safe stopping](docs/LEARNING_STOPPING.md), [where exponential accuracy is possible](Rati/Learning/LocalAccuracy.lean), [learning a tag’s exact inspection order](docs/CONDENSATION_LEARNING.md) |
| When can we tell from a sample whether private masks help? | [A decision with an error bound](docs/PARITY_SAMPLING.md), [an executable monitor for repeated checks](docs/PARITY_SAMPLING.md#checking-an-unbounded-stream), [why the test must sometimes abstain](Rati/Condensation/ParityAbstention.lean), [matching sample costs for learning the bits](docs/LEARNING_COORDINATES.md) |
| How close do six fair bits get? | [Integer cutoffs, a certified price and a reusable mask below one bit of entropy](docs/PARITY_SEARCH.md), [Lean guarantee](Rati/Condensation/ParitySearch.lean) |
| How much randomness should we prepare before learning the noise? | [The sharp common entropy budget, optimal finite weights and finite tests](docs/PARITY_COMMON_MASK.md), [Lean theorem](Rati/Condensation/ParityCommonBudget.lean) |
| Does enough fair randomness attain the optimum? | [Rational obstruction and convergence](docs/PARITY_RATIONAL.md), [three-way tie theorem](Rati/Condensation/ParityIrrational.lean) |
| When does it first pay to say anything? | [The rarest report and the end of silence](docs/CONDENSATION_SILENCE.md), [certified length cutoffs](Rati/Condensation/ParityWordExample.lean) |
| How soon can longer records improve both cost and prediction? | [Two pairs at every noise](docs/CONDENSATION_TWO.md), [Lean witnesses](Rati/Condensation/ParityDoubleSolution.lean) |
| What is the cost of better forecasts from the shared message? | [Prediction curve, finite bounds and price per mistake](docs/CONDENSATION_PREDICTION.md), [closed-form choice of error](Rati/Condensation/ParityDistortionRule.lean) |
| What can observers recover independently, and when does a perfect condensation exist? | [Condensation and learned concepts](docs/CONDENSATION.md), [canonical theorem](Rati/Condensation/Canonical.lean), [verified checker](Rati/Condensation/Check.lean), [examples](examples/Condensation.lean) |
| Can arbitrarily many hidden worlds drive the error to zero? | [Finite minima and continuity](docs/CONDENSATION_MINIMUM.md), [support bound](Rati/Condensation/SupportBound.lean), [independent seed bound](Rati/Condensation/SeedMinimum.lean) |
| How much decision value survives when noise destroys a shared concept? | [Noisy parity](docs/CONDENSATION.md#noisy-parity-with-the-masks-intact), [spectral gap](Rati/Condensation/ParitySpectrum.lean), [value translation](Rati/Condensation/Transfer.lean) |
| Which shared concept minimizes the worst score excess? | [Optimal noisy parity](docs/NOISY_PARITY.md), [randomized ties](Rati/Condensation/ParityOptimum.lean), [unrestricted converse and equality cases](Rati/Condensation/ParityConverse.lean) |
| Can independent private masks change the optimum? | [Biased bits and uniform masks](docs/PARITY_MASKS.md), [exact minimum at low noise](Rati/Condensation/ParityLowNoise.lean), [strict improvement](Rati/Condensation/ParityEighth.lean), [general bounds](Rati/Condensation/ParityMaskBound.lean) |
| When do independent masks first help? | [Sharp threshold and proof boundary](docs/PARITY_THRESHOLD.md), [four-report reduction](Rati/Condensation/ParityThreshold.lean), [attainment with three mask values per reader](Rati/Condensation/ParityMaskMinimum.lean) |
| What score can the best masks attain? | [The unrestricted formula](docs/PARITY_PINNING.md), [three bits per budget query](docs/PARITY_BUDGET.md), [its exact Lean boundary](Rati/Condensation/ParityPinFormula.lean), [all optimizers and both solutions at the crossing](docs/PARITY_EQUALITY.md) |
| Which noise level is hardest? | [Unique peak and inverse marks](docs/PARITY_PEAK.md), [one evaluation per decimal place](docs/PARITY_PEAK.md#one-evaluation-per-decimal-place), [arbitrary precision](docs/PARITY_PEAK.md#arbitrary-precision), [strict decrease](Rati/Condensation/ParityPeak.lean), [matching a fixed mask](Rati/Condensation/ParityPartner.lean) |
| Which masks attain the minimum? | [Event test for fixed laws](docs/PARITY_EQUALITY.md#the-event-test), [Lean characterization](Rati/Condensation/ParityOptimalMasks.lean), [why identical laws require three atoms](Rati/Condensation/ParityCommonMask.lean) |
| Can a small coin replace a large die? | [Compare all budgets with one noise level](docs/PARITY_SIGNALS.md), [simulate the original decisions](Rati/Condensation/ParityParallelSimulate.lean), [when three labels are necessary](Rati/Condensation/ParityParallelErasureExample.lean) |
| Which noise is hardest for each encoder? | [Nine prices side by side](docs/PARITY_MODELS.md), [unique maxima and their ordering](Rati/Condensation/ParityModels.lean) |
| What if both readers have the same coin bias? | [Two independent copies, the optimal price and when different laws help](docs/PARITY_PUBLIC_MASKS.md), [Lean converse](Rati/Condensation/ParityInteractiveCopiesMinimum.lean) |
| When can the observation be discarded? | [Forecast loss and memory](docs/LEARNING_FORECAST_MEMORY.md), [optimal storage with a randomness budget](docs/LEARNING_TWO_STATE_RECORDS.md), [what individual and population records identify](docs/SLT_POPULATION.md) |
| Can a few tasks certify every future decision? | [One test for summaries and two for a complete reference](docs/LEARNING_DECISION_TESTS.md), [a two-score audit for any noisy-parity record](docs/CONDENSATION_TRANSFER.md) |
| Which equally cheap messages are most useful? | [All optimal replies and prediction tradeoffs](docs/PARITY_REPLIES.md), [simulation error as worst decision loss](docs/LEARNING_COMPARISON.md) |
| What if a sender can reply? | [Three labels, a switch in prediction and one formula for both prices](docs/PARITY_DIALOGUE.md), [why two messages suffice](docs/PARITY_DIALOGUE.md#why-two-messages-suffice) |
| What if each sender sees only its own report? | [Separate messages and exact budgets](docs/PARITY_PARALLEL.md), [fixed-law intervals](docs/PARITY_PARALLEL.md#holding-the-laws-fixed), [minimum randomness for uniform grids](docs/PARITY_PARALLEL.md#minimum-randomness-for-a-whole-budget-region) |
| Which mask laws help immediately? | [The two events at the crossing](docs/PARITY_ONSET.md), [fixed-law criterion](Rati/Condensation/ParityOnset.lean), [common binary threshold and exact ranges](docs/PARITY_BINARY.md) |
| How large must a uniform mask be to help? | [Two possible sizes and the effect of a veto](docs/PARITY_SIZE.md), [uniform threshold](Rati/Condensation/ParityUniformCut.lean), [seven exact minima](Rati/Condensation/ParityUniformExamples.lean) |
| How much can any mask save near independence? | [High-noise expansion](docs/PARITY_HIGH_NOISE.md), [finite bounds and identical binary masks](Rati/Condensation/ParityHighNoise.lean), [limits](Rati/Condensation/ParitySavingsLimit.lean) |
| When can shared concepts benefit from coordinating their errors? | [Four-bit phase diagram](docs/PARITY_PHASE.md), [symmetry and bundles](docs/PARITY_SYMMETRY.md), [optimal symmetric bit](Rati/Condensation/ParityPrice.lean), [bundle bound](Rati/Condensation/Bundle.lean) |
| What information survives when concepts form larger groups? | [Coarse graining and decision costs](docs/PARITY_SCALE.md), [entropy decomposition](Rati/Condensation/Scale.lean), [overlap bound](Rati/Condensation/Overlap.lean) |
| When does a second level of grouping persist? | [Critical prices and fixed points](docs/PARITY_CRITICAL.md), [Lean bounds](Rati/Condensation/Critical.lean), [finite comparisons](examples/parity_critical.py) |
| Can optimal concepts survive a change in intensity? | [Continuum phases and decision tables](docs/PARITY_CONTINUUM.md), [parity and price bounds](Rati/Condensation/Continuum.lean), [interval checks](examples/parity_continuum.py) |

</details>

<details>
<summary><strong>Dense parity, coverage and reconstruction</strong></summary>

| Question | Start here |
|---|---|
| Does whole-word grouping return at high intensity? | [Dense splits and re-entry](docs/PARITY_DENSE.md), [marked triangle bound](Rati/Condensation/Dense.lean), [re-entry checks](examples/parity_dense.py) |
| Can a short list cover the inputs? | [Coverage and six-way reuse](docs/PARITY_COVERAGE.md), [weighted clique proof](Rati/Condensation/Coverage.lean), [coverage checks](examples/parity_coverage.py) |
| Can six interleaved parts work in all 15 pairings? | [A construction and its limits](docs/PARITY_REUSE.md), [rank penalty](Rati/Condensation/Reuse.lean), [reuse checks](examples/parity_reuse.py) |
| What hierarchy would a dense winner require? | [Inverse coverage and overlap scaling](docs/PARITY_INVERSE.md), [finite inverse bounds](Rati/Condensation/Inverse.lean), [checks](examples/parity_inverse.py) |
| Can the fragment test be iterated? | [Recursive coverage and information cost](docs/PARITY_RECURSION.md), [core extraction and decoding](Rati/Condensation/Recursion.lean), [depth checks](examples/parity_recursion.py) |
| Can independent hierarchies share a cause? | [Joint decoding and the cost of a latent cut](docs/PARITY_LATENT.md), [point separation](Rati/Condensation/PointSeparation.lean), [information bounds](Rati/Condensation/Latent.lean), [checks](examples/parity_latent.py) |
| Can each participant recover the same concept? | [A counterexample to local reconstruction and a fixed family with re-entry](docs/PARITY_RECONSTRUCTION.md), [parity equations](Rati/Condensation/Reconstruction.lean), [exact checks](examples/parity_reconstruction.py) |
| How many alternatives must a dense winner have? | [Multiplicity and rare clouds](docs/PARITY_MULTIPLICITY.md), [four-fragment and rank bounds](Rati/Condensation/Multiplicity.lean), [exact checks](examples/parity_multiplicity.py) |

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
lake build       # Build the library imported by Rati.lean
lake test        # Check the Lean examples, including their guards
```

[Singular learning theory](docs/SLT.md) has separate targets in the same workspace.
Run `lake build RatiSLT RatiSLTExamples` for the product coin, [posterior decision rates](docs/SLT_DECISIONS.md) and [reward inference from noisy demonstrations](docs/SLT_IRRATIONALITY.md).
Run `lake build RatiSLT.Analytic` for the general empirical result via free energy.
Run `bash tools/check_slt.sh` for the full theory, resolution proofs and axiom audit.

Some modules sit outside the [root imports](Rati.lean). To check one, run `lake build Rati.Cartesian.Structure`. To include every module under `Rati/`, use the [CI command](.github/workflows/lean_action_ci.yml).

```sh
find Rati -name '*.lean' -print0 | xargs -0 lake build
```

**What Lean checks.** Each theorem states its assumptions and conclusion. The notes also contain mathematical arguments on paper, interpretations and open questions. For [noisy parity with fair binary masks](docs/NOISY_PARITY.md), Lean proves the minimum over all finite extensions, classifies the optimizers and bounds the crossover. With [arbitrary finite independent masks](docs/PARITY_MASKS.md), Lean proves the [unrestricted minimum](Rati/Condensation/ParitySolution.lean) and every equality case for all $0<p<1/2$. The proofs are independent of the [numerical certificate](examples/noisy_parity_bounds.py) and [mask tables](examples/parity_masks.py).

The [sharp threshold near $0.158956$](docs/PARITY_THRESHOLD.md) marks the onset of improvement from independent private masks. Below it AND is optimal. Above it two independently biased bits and a three-way shared announcement attain the minimum. At the threshold both constructions tie and the [minimum reaches its unique peak](docs/PARITY_PEAK.md). Above the threshold the [pinning formula](docs/PARITY_PINNING.md) computes the score by equating the pairwise information of the announcement and the two reports.

With [**separate messages**](docs/PARITY_PARALLEL.md) the unmasked alternative is a whole bit or silence. Independent masks start helping at $p>0.08911933215\ldots$. Two marks at one information root give the optimum above the switch. For fixed laws the winning noises form one possibly empty interval. The [grid formula](Rati/Condensation/ParityParallelGridValue.lean) needs just three candidates. A weighted mask of entropy below two bits [reproduces the whole budget region](Rati/Condensation/ParityParallelReproduce.lean) of an arbitrarily large uniform die. [One comparison at noise $1/4$](docs/PARITY_SIGNALS.md) decides whether replacement is possible at every noise while retaining all the information about the two bits.

[**One reply**](docs/PARITY_DIALOGUE.md) strictly improves the separate price at every noise. At $p=0.09537653\ldots$ the same two coins give two optimal conversations. Both have three transcripts, but the best prediction of the second bit makes errors about $0.95\%$ or $30.78\%$ of the time. The joint encoder's price is the smaller of the reply price and the agreement gate price. With freely chosen independent laws, [no finite conversation can improve on one reply](Rati/Condensation/ParityInteractiveCollapse.lean) when every message is retained. [Every tie retains exactly the information of an optimal reply](docs/PARITY_DIALOGUE.md#what-equality-forces). With [one prescribed three-outcome law](docs/PARITY_DIALOGUE.md#a-fixed-law-that-needs-exactly-three-messages) on both sides, exactly three messages are necessary and sufficient.

With the **same** binary law on both sides the [sharp threshold and unique peak](docs/PARITY_ONSET.md#all-shared-records) move to $p_\Delta\approx0.160109565$. A [single information comparison](Rati/Condensation/ParityBinarySolution.lean) decides whether any bias or encoder can save. For the [common binary minimum](docs/PARITY_BINARY.md), send both marks separately and equate all three pairwise mutual informations. This gives one bias at every noise. Choose the cheaper of that construction and the gate. Above $p_\Delta$ the three possible optimal message types have [different prediction properties](docs/PARITY_BINARY.md#what-the-fourth-label-predicts). A [single theorem](Rati/Condensation/ParityBinaryMinimum.lean) gives the answer for one, two or at least three permitted outcomes.

For **many independent pairs**, the [limiting excess](docs/CONDENSATION_BLOCKS.md) is $h(p)-(1-p)h(p/(2(1-p)))-p\log 2$. Its unique maximum occurs near $p=0.138461$. All optimal auxiliaries in this formula predict each parity with error $p$. Yet the [shared message of an actual code](docs/CONDENSATION_BLOCKS.md#what-can-be-predicted-from-the-message-alone) can leave every individual bit unpredictable within two bits of the optimum for the entire word. Another [single encoder](docs/CONDENSATION_DECISIONS.md) is asymptotically optimal for every fixed finite decision task with additive loss on the source pairs.

For **any finite two-reader source**, [one test](docs/CONDENSATION_GENERAL.md) decides whether a public observation can be approached at a random position or realized exactly on every preselected group of $k=o(n)$ positions at the same limiting cost. Even exact silence is possible at the unrestricted limit. For [every imperfect source](docs/CONDENSATION_CUTOFF.md), the sublinear cutoff is sharp. A deterministic fact is available at the limit exactly when either reader can already compute it alone. [An extra $O(\sqrt{nk})$ nats](docs/CONDENSATION_ROOT_GENERAL.md) suffices at each target’s own minimum price. [A fixed positive inspection fraction](docs/CONDENSATION_LABELS.md) is possible exactly for perfect sources and labels equivalent to the common part, with constant output required when that part is constant.

At [literally zero cost](docs/CONDENSATION_ZERO.md), a fair shared bit can supply an extra independent-looking copy through $\lfloor n/6\rfloor$ positions. A rational biased bit fails already at pairs. [One successful pair](docs/CONDENSATION_COPY.md) suffices for a positive fraction of the word for **any** finite shared law. For bits, [two endpoint values and an integer Bézout identity](docs/CONDENSATION_BITS.md) classify every possible bias. If $p^d=1/2$, exactly the powers of two $d$ work, even for [a fixed positive fraction](docs/CONDENSATION_RATE.md). For [every fixed finite two-reader experiment](docs/CONDENSATION_FRACTION.md), unbounded free orders already give a fixed positive fraction. [One number field and a finite list of real embeddings](docs/CONDENSATION_SAMPLING.md) test all repeatable tags together with the source ring. Once any nonconstant bit is repeatable, every finite tag law can be approximated arbitrarily closely. Every repeatable nonconstant tag needs and admits $\Theta(r\log(en/r))$ input letters for $2\le r\le n$. A [quartic bias](docs/CONDENSATION_CONSENSUS.md) can copy itself even though no finite word yields a fair coin. [Vanishing Taylor coefficients](docs/CONDENSATION_JETS.md) test individual orders on mixed finite alphabets. For the shared bit of bias $2^{-1/3}$, [every open interval of tag biases](docs/CONDENSATION_ORDERS.md) contains **every positive integer** as an exact cutoff. For any shared bit, a test on its algebraic conjugates classifies [all repeatable rows](docs/CONDENSATION_ROWS.md). [A finite rational test](docs/CONDENSATION_RATIONAL.md) distinguishes free inspection, exponentially small cost and a positive gap per letter on a fixed fraction of the word. [Merging states that give identical reports](docs/CONDENSATION_PROJECTION.md) subtracts exactly the information the requested label carries about the distinctions lost.

At the limiting cost for noisy parity, [every randomized readout of one fair bit](docs/CONDENSATION_EXPERIMENTS.md) can be the whole public observation at a sampled position. For any two such observations, [three actions suffice](docs/CONDENSATION_ACTIONS.md) to witness the largest decision advantage at the source prior. Two always suffice exactly when $p\ge1/3$. At $p=1/5$, a pair tying on both prediction tasks gives a gain of $1/18$ with two actions and $1/15$ with three. [Actual messages](docs/CONDENSATION_EXACT.md) attain these gains and the exact prediction tie. One message can realize the desired experiment on every subword of up to $k=o(n)$ pairs at once. [This cutoff is sharp](docs/CONDENSATION_ORDER.md) even for completely hiding all those subwords. There is also a [quantitative guarantee at length 250,000](docs/CONDENSATION_FINITE.md).

Even with [no condition on what the message reveals](docs/CONDENSATION_LENGTH.md), the total excess above the limiting line has order $1+\log n$. Giving an observer the full bit on every two positions raises this to [order $\sqrt n$](docs/CONDENSATION_ROOT.md). Erase that bit with any fixed positive probability and the cost returns to [logarithmic order](docs/CONDENSATION_OVERLAP.md), including the case of complete silence. An observation the bit cannot simulate costs [linear extra price](docs/CONDENSATION_PRICES.md), even for a single inspected position.

For **better bit predictions**, the [exact tradeoff](docs/CONDENSATION_PREDICTION.md) has two active regimes meeting at $t=(1-\sqrt{1-2p})/2$. At the one-pair crossing, long words can reduce the prediction error from $7.95\%$ to $5.71\%$ at the same limiting cost. At the original accuracy they can cut the cost from $0.21897$ to $0.16044$ nats per pair. The [strict finite gap](Rati/Condensation/ParityDistortionWords.lean) holds uniformly over private masks at every fixed positive error budget and word length.

The [Lean proof](docs/PARITY_SOLUTION.md) checks the middle interval using two flag probabilities and rational prices. A [single trial pair](docs/PARITY_PINNING.md#two-bounds-from-one-trial) gives both bounds without solving an inverse. The [budget iteration](docs/PARITY_BUDGET.md) produces binary masks capturing at least three quarters of the optimal saving on the first round. Varying the noise too gives a [sharp error bound for the crossing](docs/PARITY_PEAK.md#the-spread-is-an-error-bar). The [classification](docs/PARITY_EQUALITY.md) covers arbitrary finite extensions, including hidden randomness. The [asymptotic saving near independence](docs/PARITY_HIGH_NOISE.md) also holds for an explicit pair of identical binary masks. The Python and C++ checks in [examples](examples/) are independent of the proof and run separately from `lake test`.
