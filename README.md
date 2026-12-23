# Rati

Rati is a Lean 4 research project about rationality in a world that contains the computations doing the reasoning. It uses proofs and small executable examples to investigate which assumptions about information, agency and bargaining matter for a decision.

**Start with [Pattern Physics](docs/PATTERN_PHYSICS.md).** Two circuits can produce identical signals forever and respond differently when a wire is changed. Two populations can grow identically until a subsidy is introduced. What information must a description retain to predict the consequences of an intervention?

**For the synthesis and next experiments, see [From observations to program choice](docs/RESEARCH_MAP.md).** A cooperative reply can leave two opponents indistinguishable. Can a planner still choose an optimal program? The [worked example](examples/ProgramChoice.lean) connects decision memory, modal agents and logical induction, then applies the same check to selection.

**For the whole picture of the aligned agent, see the [chart](docs/map/README.md).** It shows the parts of an agent that serves people, the variants of each, what happens when they meet, how far each result reaches, and what nobody has asked yet.

## Run the experiments

With the pinned Lean toolchain and mathlib dependencies available, check all the examples and print the program comparison from the project root.

```sh
lake test
lake env lean examples/ProgramChoice.lean
lake env lean examples/Deadline.lean
lake env lean examples/Investment.lean
```

For a quick iteration, use `lake build examples/ProgramChoice.lean` to check just that file and its dependencies. The examples print results and check them with Lean guards. [Partial updating](examples/PartialUpdate.lean) compares two devices that see the same echo and act differently because of their plans for the other echo. [Branch memory](examples/BranchMemory.lean) checks how many message states that distinction requires. [Decision memory](examples/DecisionMemory.lean) shows how restoring a missing premise changes what must be remembered. Use `lake build` to check the [root library](Rati.lean). Some research modules are separate targets, such as `lake build Rati.Cartesian.Structure`.

To check every research module, including files outside the root import graph, run the same command as CI.

```sh
find Rati -name '*.lean' -print0 | xargs -0 lake build
```

## Research map

| Question | Start here |
|---|---|
| When does a small alignment error change a decision? | [Results and limits](docs/IRRATIONALITY_MASTER_INDEX.md), [soft edges](docs/SOFT_EDGES_HIERARCHY_AND_BARGAINING.md) |
| Can the planner choose a program without identifying the opponent? | [Synthesis](docs/RESEARCH_MAP.md), [finite checker](Rati/Physics/DecisionCheck.lean), [market theorem](Rati/Bridge/MarketOrder.lean), [program choice](Rati/Bridge/ProgramChoice.lean) |
| What should persist when reasoning has setup costs? | [Investment and memory](docs/INVESTMENT.md), [compression theorem](Rati/Bridge/Cache.lean), [optimizer](Rati/Bridge/Investment.lean), [one-slot formula](Rati/Bridge/OneSlot.lean), [example](examples/Investment.lean) |
| Can a timeout replace a proof or an observation? | [Deadlines and calibration](docs/DEADLINE.md), [resource bounds](Rati/Bridge/Deadline.lean), [timing memory](Rati/Bridge/TimingMemory.lean), [probe value](Rati/Bridge/ProbeValue.lean), [example](examples/Deadline.lean) |
| Can a circuit infer its own wiring? | [Self-location from inside a circuit](docs/PATTERN_PHYSICS.md#self-location-from-inside-a-circuit), [proofs](Rati/Physics/SelfLocation.lean) |
| Can a circuit trust its sensor? | [Sensor uncertainty](docs/PATTERN_PHYSICS.md#can-the-circuit-trust-its-sensor), [independent faults](Rati/Physics/Reliability.lean), [selective faults](Rati/Physics/SelectiveFaults.lean) |
| When does reconsidering cost the circuit? | [Abstention and commitment](docs/PATTERN_PHYSICS.md#should-the-circuit-reconsider), [proofs](Rati/Physics/Reconsideration.lean) |
| Can the circuit revise a reply safely? | [Partial updating](docs/PATTERN_PHYSICS.md#partial-updating-with-a-shared-fault-allowance), [proofs](Rati/Physics/PartialUpdate.lean), [warning light](Rati/Physics/Warning.lean) |
| What must survive from an unrealized branch? | [Memory bounds](docs/PATTERN_PHYSICS.md#how-much-of-the-unseen-branch-must-survive), [exact encoders](Rati/Physics/BranchMemory.lean), [cost of forgetting](Rati/Physics/MemoryLoss.lean) |
| Is there a unique best way to group counterfactuals? | [Decision memory](docs/DECISION_MEMORY.md), [general criterion](Rati/Physics/DecisionMemory.lean), [shared premise](Rati/Counterfactual/SharedPremise.lean) |
| Which bits should a circuit store when it can buy observations? | [Paid observation](docs/DECISION_MEMORY.md#paying-for-observations), [adaptive tests](Rati/Physics/Sensing.lean), [parity](Rati/Counterfactual/Parity.lean), [examples](examples/PaidObservation.lean) |
| Can a circuit use its own hardware choices as memory? | [Sensor protection](docs/DECISION_MEMORY.md#investing-in-future-observations), [proofs](Rati/Counterfactual/Protection.lean), [examples](examples/Protection.lean) |
| When can a later circuit recover a physical trace? | [Physical traces](docs/PHYSICAL_TRACES.md), [propagation](Rati/Physics/Propagation.lean), [decision costs](Rati/Counterfactual/TraceMemory.lean), [examples](examples/Traces.lean) |
| What must persist between observations? | [Streaming memory](docs/STREAM_MEMORY.md), [state bounds](Rati/Physics/PulseMemory.lean), [the role of a clock](Rati/Physics/StreamClock.lean), [examples](examples/StreamMemory.lean) |
| Which errors should a one-bit circuit accept? | [Decision loss](docs/PULSE_LOSS.md), [fresh randomness](Rati/Physics/FreshCoins.lean), [persistent randomness](Rati/Physics/SharedCoins.lean), [examples](examples/PulseRisk.lean) |
| What if the meaning of a stored bit drifts? | [Convention drift](docs/CONVENTION_DRIFT.md), [optimal risk](Rati/Physics/ConventionRisk.lean), [detecting changes](Rati/Physics/ConventionAlarm.lean), [examples](examples/ConventionDrift.lean) |
| Did the world change, or did the meaning of memory change? | [Self-calibration](docs/SELF_CALIBRATION.md), [memory bounds](Rati/Physics/CalibrationMemory.lean), [probabilistic diagnosis](Rati/Physics/CalibrationRisk.lean), [examples](examples/SelfCalibration.lean) |
| What if neither memory nor the sensor is a trusted reference? | [Relative calibration](docs/RELATIVE_CALIBRATION.md), [identification](Rati/Physics/RelativeIdentification.lean), [hidden state](Rati/Physics/RelativeHidden.lean), [examples](examples/RelativeCalibration.lean) |
| What can a circuit learn or change? | [Experiments](Rati/Physics/Experiment.lean), [forecasts](Rati/Physics/Forecast.lean), [selection](Rati/Physics/Selection.lean) |
| How does a program reason about another program or itself? | [Modal agents and logical induction](docs/MODAL_AND_LI_DIRECTIONS.md) |
| What can be inferred from a market that resists exploitation? | [Logical induction](Rati/LogicalInduction/Market.lean), [decision barriers](Rati/LogicalInduction/Decision.lean) |
| When is it safe to update on an observation? | [Cartesian frames and policy choice](docs/FDT_UDT_CARTESIAN_DESIGN.md), [lossless updating](Rati/Cartesian/Structure.lean) |
| How do timing, threats and identity affect negotiation? | [Bargaining](docs/BARGAINING_PHILOSOPHY.md) |
| What survives a change to a logical dependency? | [Counterfactuals](Rati/Counterfactual/README.md) |

[Research vision](docs/VISION.md) collects the broader programme and earlier milestones. The Lean statements specify the exact hypotheses and conclusions of each result.
