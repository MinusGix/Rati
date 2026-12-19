# Pattern Physics

A population contains two hereditary types. Left alone, each individual produces one descendant. Knowing total headcount suffices to predict every future headcount. Now offer a nutrient that lets one type produce two descendants. The old description immediately loses predictive power.

**Which distinctions must a model preserve for the experiments we can run and the questions we care about?**

This is the starting point for Rati's work on physical implementations, embedded reasoning and anthropics. A modeler chooses what to call an organism, a player, a copy or a signal. Once the dynamics, interventions and observations are fixed, whether the description preserves their consequences is a mathematical question. Several descriptions can work at once.

## Try it

From the repository root, run

```sh
lake build Rati.Physics Rati.Counterfactual.TraceMemory
lake env lean examples/Physics.lean
lake env lean examples/Embedded.lean
lake env lean examples/Control.lean
lake env lean examples/ControlCompute.lean
lake build examples.ControlClosed examples.ControlRelease
lake build examples.ControlRegister examples.ControlDriver examples.ControlShift
lake build examples.ControlLabelling examples.ControlMarked examples.ControlAudit
lake env lean examples/Reliability.lean
lake env lean examples/Reconsideration.lean
lake env lean examples/PartialUpdate.lean
lake env lean examples/BranchMemory.lean
lake env lean examples/DecisionMemory.lean
lake env lean examples/PaidObservation.lean
lake env lean examples/Protection.lean
lake env lean examples/Traces.lean
lake env lean examples/StreamMemory.lean
lake env lean examples/PulseRisk.lean
lake env lean examples/ConventionDrift.lean
lake env lean examples/SelfCalibration.lean
lake env lean examples/RelativeCalibration.lean
```

Start with [the physics examples](../examples/Physics.lean), then run [the embedded circuit](../examples/Embedded.lean) and [the sensor tests](../examples/Reliability.lean). Compare [the choice to abstain](../examples/Reconsideration.lean) with [partial updating](../examples/PartialUpdate.lean). Then [limit the information retained about the old plan](../examples/BranchMemory.lean).

| Experiment | What changes? | What to look for |
|---|---|---|
| Two wires | Invert one input | The outputs across the two layouts go from `[false, false]` to `[false, true]` |
| Forecast | Charge twice as much for error at one site | The best shared forecast moves from 1/2 to 2/3 |
| Delayed pulse | Stop querying at time 4 | Arrivals at 4, 5 and 100 all return 4 |
| Population | Extend the horizon from 2 to 3 generations | A subsidy costing five becomes worthwhile |
| Copies | Add a program that can inspect syntax | Both payout rules now select the same program |
| [Self-location](#self-location-from-inside-a-circuit) | Give the circuit one writable bit | At full reward the best score rises from 3/4 to 4/4 |
| [Sensor reliability](#can-the-circuit-trust-its-sensor) | Concentrate faults on one of four contexts | The same overall reward can hide a drop in confidence from 75% to 50% |
| [Reconsideration](#should-the-circuit-reconsider) | Offer 2.5 for abstaining after a probe | Every local choice can be optimal while the policy loses at least 0.46 on average at 74% reliability |
| [Partial updating](#partial-updating-with-a-shared-fault-allowance) | Change the planned action for the other echo | The same observation now leads to a different reply |
| [Branch memory](#how-much-of-the-unseen-branch-must-survive) | Limit how much of a plan the updater can consult | One bit can cut conditional loss in half while preserving the deployment guarantee |
| [Decision memory](DECISION_MEMORY.md) | Restore one shared premise | The required message grows from zero bits to one per conclusion |

## The interface

[Experiment.lean](../Rati/Physics/Experiment.lean) uses a deterministic response table. It can have infinite input and output types.

```lean
structure Experiment (I E O : Type) where
  run : I → E → O
```

* **Intervention `I`** specifies what can be varied. This could be a physical input, a policy installed in several places, a sampling deadline, or a protocol governing many generations.
* **Context `E`** specifies what is held fixed across those alternatives. It can include a hidden wiring diagram, initial conditions and a random tape.
* **Output `O`** specifies what is retained. A full history, a signal reaching a circuit and a score computed by an outside evaluator are different readouts.

A deterministic model with a random tape still needs a law over tapes to make probabilistic predictions. Reusing a tape across interventions is a coupling assumption. It matters when comparing outcomes across alternatives.

For a transition function $F$ and an installation map, the history of a run is

$$H(i,e,t) = F^t(\operatorname{install}(i,e)).$$

`dynamics` constructs this experiment. Use `observe` to project the history and `restrict` to change the menu of interventions. For instance, [Wires.lean](../Rati/Physics/Wires.lean) uses

```lean
(dynamics step (install z)).observe fun h => (h 1).y
```

This reads one physical wire after one step. A policy that changes the common source of two copies and a patch that changes just one output bit require different installation maps. The interface leaves that distinction visible.

### Where does the intervention menu come from?

[Local edits](LOCAL_EDITS.md) starts with labelled changes to whole states. It recovers the finest unchanged context and tests whether the edits identify a common register. The [toggle example](../examples/ControlRegister.lean) shows how two valid layouts can disagree on hypothetical initializations while the actual edits realize neither menu.

[Writable control](WRITABLE_CONTROL.md) tests whether choosing a value of the present physical state captures every attainable guarantee. Overlapping strongest guarantees obstruct this representation. Lean constructs a smallest implementation retaining the missing record. The [faulty writer](../examples/ControlMarked.lean) needs one extra bit if the updater sees the physical state and one value per letter if it sees only the edits.

[Closed control](CLOSED_CONTROL.md) starts with one deterministic update on a register and its surroundings. It derives the least control interface compatible with that law, tests what setting the actual register can do and recovers products of independent machines after removing redundant memory. Individual deadline menus can hide any grouping of the writers. Even complete visible histories can conceal a transfer between registers that appears when the surroundings change.

[Independent edits](EDIT_FACTORS.md) starts with composable effects and their minimum implementation costs. Under positive integral costs for nonidentity effects and subadditivity, Lean recovers elementary changes and a finest partition classifying every direct product with additive cost across the boundary. A separate test determines whether independent effects stay independent from a particular starting state. The cost of an edit can itself come from the least number of ticks a feedback circuit needs.

[Embedded control](EMBEDDED_CONTROL.md) derives the menu a circuit can implement from its sensor, commands and register. One circuit must succeed across all hidden starts. A request sent to an already installed program must also survive the input phase. The [two-tick example](../examples/ControlRequests.lean) has two independent blocks with one register value, one block with two or three values, and eight blocks with four.

[Feedback control](FEEDBACK_CONTROL.md) gives the exact decision rule on restorable domains and recovers independent blocks from local tables and shared clock factors. [Sensor gains](FEEDBACK_GAINS.md) and [Guarantee factors](GUARANTEE_FACTORS.md) separate timed interventions, uniform guarantees and physical products.

[Control products](CONTROL_PRODUCTS.md) asks whether the machine determines the sites themselves. For finite plants, one product accounts for all valid state and control splits exactly when each pair of state replacement operations satisfies interchange. Blind toggles violate this law. Independent write-or-hold commands recover the individual bits. A further question is which boundaries remain when control is distributed among circuits with private sensors.

[Control programs](CONTROL_PROGRAMS.md) puts a terminating edit controller into the system. The exact memory cost for fixed words is their number of distinct suffixes. In a writable transition table, independent components first merge and then separate as memory grows. [Release in the existing machine](CLOSED_CONTROL.md#4-what-can-the-existing-machine-deliver) instead fixes the transition table. Even physically disconnected devices can lose an independent choice when they must be ready together.

### What counts as the same situation?

Write $R_e(i)=\operatorname{run}(i,e)$. A summary $v$ of the context is **sufficient** when

$$v(e)=v(e') \implies R_e=R_{e'}.$$

This gives a precise sense in which the response itself is the coarsest exact summary. Every sufficient description determines the response. It can retain extra information, including information no permitted experiment can reveal. This claim assumes that the decoder gets the intervention and the summary alone. [Later observations](DECISION_MEMORY.md) change the criterion.

There are several distinct comparisons here.

1. **Passive observation.** Restrict the experiment to its default setting.
2. **Intervention.** Compare responses to every allowed change.
3. **Accessible information.** Specify what probes, computation and memory a reasoner can use to recover a fact.
4. **Decision.** Ask which differences change the value or ranking of available policies.

Adding a probe can split previously indistinguishable contexts. Forgetting part of the output can merge them. A restriction on computational resources and a restriction on the objective can cut across one another. There is no assumption that these comparisons form a single linear order.

## Checked results

### Static constraints and physical histories

[`history_iff` and `dynamics_map`](../Rati/Physics/Experiment.lean) give two ways to certify a model.

* The initial condition and all the local transition equations characterize the executed history uniquely. One can reason about a run as a static collection of constraints.
* If a projection commutes with installation and with one physical step, it carries the full history to the corresponding history in the other model, under every intervention.

The first result covers deterministic forward evolution. Simultaneous logical constraints with multiple solutions or no solution require a further account of which constraints may change. The second result gives a test for a proposed implementation map. It does not select a privileged map.

### Observation, prediction and control

In [the wiring experiment](../Rati/Physics/Wires.lean), $X$ normally copies $Z$. A hidden switch makes $Y$ read either $X$ or $Z$. The two layouts produce identical passive output histories forever. After inverting $X$, the output identifies the switch. `wiring_required` proves that any summary sufficient for both settings must distinguish the layouts.

[`sufficient_iff_decoder`](../Rati/Physics/Experiment.lean) turns sufficiency into a single decoder for every intervention when the output type is inhabited. This is an existence theorem. It places no time bound on decoding.

[`Sufficient.preserves_value`](../Rati/Physics/Decision.lean) constructs a reduced experiment and a Cartesian frame morphism. For any finite prior, sum the masses of contexts with the same summary. Every intervention then retains its expected utility for every utility on the retained output. An objective depending on information discarded by the readout falls outside this guarantee.

### A finite circuit can know less than its response table determines

A `Test` is a well-founded decision tree. Each query restarts from the same context. For a finite answer alphabet the tree is finite. `response_eq_iff_tests` says that two fixed contexts agree on all Boolean tests exactly when their response tables agree. If they differ, one query suffices **for that pair**. A physical probe that consumes or changes the specimen needs a history-dependent model.

The stronger question asks whether **one test works across every context**. With finitely many possible answers and an inhabited result type, `testable_iff_finset` gives an exact criterion. An adaptive tree can recover a fact everywhere if and only if some fixed finite set of interventions determines the fact. Collect all probes used on any branch to obtain such a set. Conversely, build a tree by successively restricting the reachable contexts to those consistent with each answer. Adaptivity may still save queries on a particular run.

[Delay.lean](../Rati/Physics/Delay.lean) exhibits the quantifier distinction. A pulse arrives at some $a\in\mathbb N$. A query at deadline $t$ reveals whether $a\leq t$. Every two distinct arrival times can be separated. Yet

> **`testable_iff`** — A single finite adaptive test computes $f(a)$ for every arrival time exactly when $f$ is eventually constant.

Follow the branch on which every answer is negative. Once the arrival is later than all deadlines on that branch, the result is fixed. Conversely, if $f$ stabilizes at $n$, a scan computes $f(\min(a,n))$. Consequently no finite test recovers parity on all inputs. A loop that waits until the pulse arrives can terminate on each input while having no uniform finite bound.

This also explains a limit issue for imprecise probability. Take all point masses at finite arrival times. The lower probability of arrival by any fixed deadline is zero, while eventual arrival has lower probability one. `no_uniform_deadline` proves the underlying quantifiers. The interpretation via lower probabilities is a mathematical consequence, with no measure library needed in the current proof.

### What should identical local states forecast?

[Forecast.lean](../Rati/Physics/Forecast.lean) allows a finite set of scored sites, nonnegative rational weights $w_e$, targets $y_e$ and a signal $s(e)$. Sites with the same signal must issue the same report. The outside scoring rule charges

$$L(p)=\sum_e w_e(p(s(e))-y_e)^2.$$

`fit` takes the weighted mean in each signal class. A zero-mass class contributes nothing and Lean returns zero there. `decomposition` proves that the excess loss of any report is the weighted squared distance from that fit. In particular, if a coarse signal is obtained by forgetting information from a fine signal, `refinement_gain` gives

$$L_{\rm coarse}^*-L_{\rm fine}^*=\sum_e w_e(\hat y_{\rm coarse}(e)-\hat y_{\rm fine}(e))^2.$$

For red and blue targets with a shared observation, the unique optimum is $r/(r+b)$ when the total weight is positive. In `Wires.no_common_report`, weights $(1,1)$ and $(2,1)$ give incompatible optima despite identical passive evidence. A reset probe can instead give zero error.

The score specifies how errors count. The physical setup specifies which signals reach the circuit. A third question remains open. How could a circuit inside this setup learn which scoring or sampling process it faces? This distinction lets us study self-location without first deciding what counts as consciousness or how many observers exist.

### Choosing a program before deployment

[Copies.lean](../Rati/Physics/Copies.lean) installs the same candidate source once alongside a blank with probability $3/5$, or twice with probability $2/5$. The scorer knows the layout. Both slots receive the same local input. The two installed copies agree by `double_agrees`. A correct guess earns one in the single layout and $k$ in the double layout.

| Program | One shared prize, $k=1$ | Separate prizes, $k=2$ |
|---|---:|---:|
| Always guess single | 3/5 | 3/5 |
| Always guess double | 2/5 | 4/5 |
| Inspect code equality | 1 | 7/5 |

The blind preference switches at $k=3/2$. Syntax inspection attains the upper bound for every nonnegative $k$. `probe_sensitive` shows that a bounded simulation can also distinguish the two layouts, until an extra delay is introduced in the blank.

In this copy experiment, [`selectBest`](../Rati/Physics/Decision.lean) runs **outside** the simulated universe. It chooses a maximizing installation from a nonempty finite list, breaking ties in favor of the first entry. An evaluator uniformly accurate to $ε$ on this menu loses at most $2ε$ against its best member. This bound assumes the same deployment protocol. The [VM](../Rati/Cartesian/PatternPhysics.lean) bounds recursion depth. Evaluating two siblings can consume more total work than the depth bound.

### Self-location from inside a circuit

**Does my output affect my own next input?** Install the same circuit in either of two sockets. Both show an initial bit $z$. A pulse in the linked socket changes the return bit to $\neg z$. A pulse in the reference socket leaves it at $z$. This reuses the [wiring experiment](../Rati/Physics/Wires.lean). Now the circuit itself chooses whether to send the pulse. It cannot reset the world.

[Embedded.lean](../Rati/Physics/Embedded.lean) puts three things in the physical history. The surrounding system (the plant) has a state, the installed circuit has fixed code, and the circuit has a writable register. Each tick uses the old register and current sensor reading to produce one command and the next register. The plant receives the command and advances. The only path back to the circuit is the next reading.

* `same_readings` proves that identical sensor histories force identical local states and outputs under the same code.
* `invariant` gives a way to prove permanent indistinguishability. Find a relation between plant states that preserves readings and survives every common command.
* `covered_indistinguishable` applies this to a sensor that always returns zero during the reply phase. Even unlimited memory cannot distinguish the sockets at any time. The payment register can still differ.

#### A two-tick decision

In [SelfLocation.lean](../Rati/Physics/SelfLocation.lean) the first signal includes a public late prize $d$ from zero to four. The circuit can report its location immediately for four units if correct, or spend one tick probing and report for $d$ units if correct. A second probe earns nothing. The reply identifies the phase and shows the return bit. It omits the original bit, the location and the prize. The final score is private to the evaluator.

The one-bit `reasoner` simulates each candidate command under both hypothesized wirings and sums their predicted payments with equal weights. A guess earns two on average. Probing lets it compare the return with its stored baseline, so it earns $d$ with certainty. It probes exactly when $d>2$, breaking ties in favor of an immediate guess. `realized` checks the internal prediction against the actual deployed history in every context. `optimal` proves a bound over all deterministic circuits with this interface, including those with more memory.

For example, the following traces start with $z=1$ and $d=3$.

| Socket | Tick 1 | Register after tick 1 | Tick 2 reading | Report |
|---|---|---|---|---|
| Reference | Probe | 1 | 1 | Reference |
| Linked | Probe | 1 | 0 | Linked |

The tick is a synchronous transition, with one table lookup and one plant step. The search is small enough to compile away. `compiled_eq` proves equality of the entire device with a threshold comparison and an inequality test on bits. We count writable state and interaction time. Gate count, physical power and sequential search time remain unmodeled.

#### The evidence in receiving a reply

A memoryless device has only one register state. Suppose it probes on **both** initial bits. A return of one could be an unchanged one or an inverted zero. Now change just its first decision. It probes **only on zero** and otherwise reports immediately. Receiving a reply now implies the original bit was zero. The very same return of one identifies the linked socket.

`possible` enumerates locations compatible with the current register and signal, the installed code, the time and the stipulated experiment. This is an external check of what the device's local evidence supports. The device never reads the list. `selective_evidence` proves the distinction above. `reasoner_evidence` proves that after the one-bit circuit probes, only the true location is compatible with its record.

Across the four equally weighted combinations of baseline and location, the best expected payments are

| Resources | Optimum | At $d=4$ |
|---|---:|---:|
| One tick, any register | $2$ | 2 |
| Two ticks, no writable memory | $\max(2,1+d/2)$ | 3 |
| Two ticks, one bit or more | $\max(2,d)$ | 4 |

The [executable traces and guards](../examples/Embedded.lean) use totals, four times these averages. `must_remember` proves that beating the selective device requires the register to take different values after the two baselines. `memoryless_optimal` establishes the middle row, while `memory_gain` gives the exact gap. A circuit designed for two ticks may do badly if stopped early. At $d=4$ the reasoner has collected zero after one tick.

### Can the circuit trust its sensor?

Take the very same two-tick experiment. The socket still computes the correct bit. A hidden component between that bit and the circuit can pass it through, mask it to zero, or invert it. The component sees only the bit. The circuit gets no failure flag. The payout register still checks the actual location.

Suppose the stored baseline is zero and the echo is one. The ordinary circuit reports “linked”.

| Location | Sensor | Wire before sensor | Echo | Payment at $d=4$ |
|---|---|---:|---:|---:|
| Linked | Clean | 1 | 1 | 4 |
| Reference | Inverted | 0 | 1 | 0 |

If masking is the only possible fault, a one rules it out. Allow inversion and both locations remain possible after **either** echo. Even with resets and adaptive choices of baseline, an inverted sensor at one location exactly imitates a clean sensor at the other. The proof of `inverted_indistinguishable` in [Reliability.lean](../Rati/Physics/Reliability.lean) uses the general experiment interface. `probe_record` connects each query to the actual local register and signal. These tests observe only the echo. An independent calibration input or access to the payment would change the experiment.

#### From possible locations to justified confidence

Keep the four equally weighted combinations of baseline and location. First assume one common probability law for the three sensor modes, independent of the context. Its weights are rational. We know only that the clean probability is at least $p$, with $0 \le p \le 1$.

After probing, how confident can the device be that the ordinary comparison with its stored bit gives the right location? For **each** baseline and echo, `confidence_range` proves that the possible conditional probabilities are exactly the rationals in $[p,1]$. For example, a half-clean, half-masked sensor makes a one conclusive and a zero correct with probability $2/3$. A half-clean, half-inverted sensor gives confidence $1/2$ either way. `confidence` returns `none` for a record with zero probability under the specified law.

This interval describes the evidence under a family of models. Choosing a policy requires a scoring rule too. Here we maximize the worst expected payment over the allowed laws. The design parameter $p$ is supplied before installation. The device has one writable bit.

* An immediate report gets four in half the contexts, averaging two.
* Probing and using the ordinary comparison earns $d$ on every clean run, so it guarantees at least $pd$ on average.
* `saddle` proves that the best guaranteed expectation is exactly $\max(2,pd)$. The circuit probes when $pd>2$ and reports immediately on ties. At $p=1$, `fully_trusted` recovers the original circuit.

Why can no larger memory improve the guarantee? Consider a sensor that is clean with probability $r=\max(p,1/2)$ and otherwise inverts. At each baseline, the very same echo is generated at opposite locations by these two modes. Any deterministic reply can be right in at most one of them. If $p \le 1/2$, even the full late prize only ties an immediate guess under this law. The same law bounds every transition table, including ones that probe selectively.

#### What if faults concentrate on particular runs?

[SelectiveFaults.lean](../Rati/Physics/SelectiveFaults.lean) lets each baseline and location have its own sensor law. Only the average clean probability must reach $p$. This allows a physical correlation between wiring and failure. The one-bit device still earns $d$ on every clean run when it probes. The common law used for the upper bound is still allowed. Thus `global_optimal` gives the **same optimal guarantee before installation**.

The evidence inside a run changes dramatically. For any particular remembered baseline and echo, the least possible probability that the ordinary comparison is correct, among profiles where the record occurs, is

$$
\begin{cases}
0 & p < 3/4,\\
1/(5-4p) & 3/4 \le p \le 1.
\end{cases}
$$

`sharp_lower` proves the minimum and supplies witnesses. The [runnable examples](../examples/Reliability.lean) focus on the record “baseline zero, echo zero” with $d=4$.

| How faults arise | Overall clean fraction | Confidence given that record | Average payment |
|---|---:|---:|---:|
| Invert independently one quarter of the time | 75% | 75% | 3 |
| Invert every linked run at baseline zero | 75% | 50% | 3 |
| Invert every reference run at baseline zero and 4% of linked runs at that baseline | 74% | 0% | 2.96 |

Why the jump? Each of the four contexts has mass $1/4$. At 74% reliability, we can spend 25 percentage points suppressing every correct occurrence of this record and one more point creating false occurrences. The record occurs 1% of the time and is always misleading. At 75%, suppressing every correct occurrence leaves no mass for creating false ones. The record would be impossible. To produce it at all, each false occurrence must be matched by at least as much correct mass.

### Should the circuit reconsider?

Offer the circuit **2.5 units for abstaining after a probe**, with four units for a correct report. The socket already pays zero if the circuit sends a second pulse. A separate contract now pays for that pair of pulses. An immediate report still earns two on average. The circuit learns nothing about its payment.

Suppose at least 74% of runs have clean sensors. Both devices below start by probing, remember one bit, and see the same echo. What should they do next?

* **Commit.** Before installation, choose a complete table of actions. Following the ordinary comparison guarantees at least $4 \times 0.74 = 2.96$ in expectation. Keep that report.
* **Reconsider.** For the record in hand, take the worst expected payment of each reply across all allowed profiles that can produce it. Some profile makes the ordinary report always wrong on this record. An all-clean profile makes the reverse report always wrong. Abstaining guarantees 2.5. Take it.

The second device makes a strictly optimal local choice at **every** possible reply. The first device has strictly higher expected payment under **every** allowed profile. This comparison averages over contexts and sensor modes. On a particular inverted run, the first device earns zero and the second gets 2.5.

#### What changes when the device sees this coming?

[Reconsideration.lean](../Rati/Physics/Reconsideration.lean) allows the first decision to depend on the baseline and the reply to depend on both bits. For fixed prizes, these tables cover all deterministic choices on a two-tick history. The `realized` theorem connects each table to the physical payments of a one-bit circuit. The circuit has no access to the fault profile.

Let $L(p)$ be the minimum confidence from `sharp_lower` above, $d$ the late prize, and $s$ the abstention payment. The exact minima after **any** echo are $d L(p)$ for the ordinary report, zero for the opposite report, and $s$ for abstention. The local rule favors the ordinary report on ties.

| Policy choice | Best guaranteed expectation |
|---|---:|
| Choose any table before installation | $\max(2,s,pd)$ |
| Require optimal replies after probing, with $s > d L(p)$ | $\max(2,s)$ |
| Require optimal replies after probing, with $s \le d L(p)$ | $\max(2,s,pd)$ |

`policy_ceiling` includes tables that abstain on only some records. `replan_optimal` lets the device anticipate its later choices and decide whether to probe at all. At 74% reliability, lowering the offer to one unit makes that device guess immediately for an average of two. The committed device still probes.

`loss_iff` gives the two conditions for a strict loss. The offer must beat the worst conditional payment of following the echo, and the committed report must beat both the offer and an immediate guess. For the four-unit prize and 2.5-unit offer, the [executable example and interval proof](../examples/Reconsideration.lean) give the exact range **$5/8 < p < 17/20$**. At the lower endpoint the two plans have equal guarantees. At the upper endpoint the local rule can keep the report.

The key assumption is that a single fault allowance covers all four contexts. Each individual conditional calculation can concentrate that allowance on its own record. No single allowed profile can do this for every record at once. `strict_loss` proves the consequence for deterministic conditional maximin replies. The device still uses the echo when it commits. What changes is when it chooses the rule for acting on that evidence.

### Partial updating with a shared fault allowance

Can a circuit use its current evidence to reconsider a report while keeping the original guarantee? In [PartialUpdate.lean](../Rati/Physics/PartialUpdate.lean) the circuit keeps the first command and can revise all four replies independently. It carries a table of four payoff targets and a common price for a sensor fault. The table and price are fixed in the code. The single writable bit still stores the baseline.

#### What the circuit retains

Choose a reference policy $P$ and a nonnegative price $k$. For each baseline $z$ and actual location $h$, compute

$$T(z,h)=\min\big(P_{\rm clean}(z,h),\ P_{\rm inverted}(z,h)+k\big),$$

where the two terms use the payments of the **same** policy under different readings. A masked bit is either unchanged or inverted, so these two tests cover it too. Price is an accounting device. The plant never pays for a fault.

At an echo, the circuit computes the ordinary guess $g$ and checks each candidate reply against two targets.

* If $g$ is correct, the payment must reach $T(z,g)$.
* If $g$ is wrong, a fault was necessary. The payment plus $k$ must reach $T(z,\neg g)$.

Both targets can be looked up without knowing the actual location. Among the replies that pass, the circuit maximizes the same conditional minimum as before. It keeps the old reply on a tie. The original reply always passes.

**Why this composes.** On every run the payment plus the charge for any fault covers the appropriate target. Take expectations. Since faults occupy at most $1-p$ of the probability mass, the revised policy guarantees at least

$$\operatorname{average}_{z,h} T(z,h) - (1-p)k.$$

The proof of `preserve` applies even if all four replies change. It subtracts the shared allowance just once. The local checks are sufficient conditions. They can exclude changes that would be safe if coordinated across records.

For the optimal reference policy, choose $k=d$ when the plan is to probe and report, and zero for the safe plan. `exact_reserve` and `optimal` recover the full $\max(2,s,pd)$ guarantee. At 74% reliability with $d=4$ and $s=2.5$, each target is four. The ordinary report passes both checks. Abstention fails the first one. The guarantee is **2.96**. Choosing a price of 2.5 instead certifies only 1.85 and lets the circuit switch to abstention on every reply, earning 2.5.

#### Change only the plan for an unseen echo

In the [executable test](../examples/PartialUpdate.lean) set $p=1/2$, $d=4$ and $k=s=2.5$. Both reference policies always probe. At baseline one both follow a zero and abstain on a one. At baseline zero both initially follow a zero. Change just the planned response to a **one** at baseline zero, then show the device a **zero** there.

| Planned reply to the unseen one | Target if the ordinary guess is right | Revised reply to the observed zero |
|---|---:|---|
| Follow | $\min(4,0+2.5)=2.5$ | Abstain |
| Abstain | $\min(4,2.5+2.5)=4$ | Follow |

In the second row a fault already leads to a payment of 2.5 in that context. The plan relies on getting all four units when the sensor is clean. The two local records and the two conditional probability intervals are identical. The difference comes entirely from the action on the unrealized branch.

#### Give the circuit new evidence

[Warning.lean](../Rati/Physics/Warning.lean) adds a light that can appear only with the echo. Assume a clean sensor never triggers it. Detection can otherwise depend arbitrarily on the wiring and fault mode. Silence gives no assurance. With the same four-unit prize and 2.5-unit offer, a flagged one proves inversion because masking produces zero. The circuit reverses its report. A flagged zero leaves both locations possible, so it abstains.

When the original plan calls for reporting, `warning_bound` gives a guaranteed expected payment of at least $pd+s\Pr(\text{warning})$. The table shows the measured expectations at 74% reliability with a light that catches every fault. The channel law is the same in all four contexts in each row.

| Remaining 26% of runs | Conditional maximin without light | Partial update without light | Partial update with light |
|---|---:|---:|---:|
| Masked | 2.5 | 3.48 | 3.61 |
| Inverted | 2.5 | 2.96 | 3.805 |

The light can cost money on a particular run. Masking an existing zero preserves a correct report, but the warning leads to abstention. The bound compares the new expectation to the original guarantee. It relies on the no-false-alarm assumption. How a circuit could establish or relax that assumption remains open.

### How much of the unseen branch must survive?

Suppose the circuit receives a zero. It can read its old reply to zero, but it has discarded the rest of the plan. **What message should it have saved before seeing the echo?**

Keeping the old reply always passes the safety checks. Extra information lets the circuit choose the *best* reply that passes. [BranchMemory.lean](../Rati/Physics/BranchMemory.lean) counts the possible messages for a deterministic encoder and decoder that work for every reference table. The decoder gets the observed echo, the old reply for that echo, and the fixed experiment parameters. The baseline register and access to that one old reply are separate resources. If the entire plan is already available in code, the circuit can just look up the other entry.

#### Three answers to the same observation

Use a late prize of three, an abstention offer of one, clean mass at least $7/8$ and fault price $1/2$. The lower confidence is $2/3$, so the conditional guarantees of reversing, abstaining and following are zero, one and two. Hold the observed echo and its old reply fixed. The old reply is **reverse**.

| Old reply on the unseen echo | Target if the ordinary guess is wrong | Best permitted revision here |
|---|---:|---|
| Follow | 3 | Reverse |
| Abstain | 1 | Abstain |
| Reverse | 0 | Follow |

The target when the ordinary guess is right is zero in every row. When it is wrong, following covers only the fault charge of $1/2$, abstaining covers $1.5$, and reversing covers $3.5$. The three rows force different answers. A two-state message must conflate at least two of them.

**Three states also suffice, even before the echo arrives.** Label the replies 0, 1 and 2. Save the sum of the two labels modulo three. After the echo, subtract the label of the visible old reply modulo three. This recovers the other label for whichever echo actually arrived. The same construction works with fewer labels when several unseen replies are interchangeable.

#### Exact size across prices

Let $V=dL(p)$ be the conditional guarantee for following. Assume $0<s<d$, $V>s$, and a nonnegative fault price $k$. The unseen reply matters through its payment $u$ on a clean return. The only distinctions needed are $u\le k$, $k<u\le s+k$, and $u>s+k$. The theorem `response_iff` proves that these are exactly the distinctions detectable by varying the visible old reply.

| Fault price | Message states after learning the baseline | Message states before learning the baseline |
|---|---:|---:|
| $0 \le k < \min(s,d-s)$ | 3 | 9 |
| $\min(s,d-s) \le k < d$ | 2 | 4 |
| $k \ge d$ | 1 | 1 |

The first column of counts allows the encoder to select the row for the current baseline. The second requires one message to work for both baselines, given the baseline at decoding. Two independently chosen rows square the number of states. Storing two modular sums attains this bound. `Classes.minimal_table` rules out smaller joint encodings. The price changes the obligations being enforced, so increasing it to save memory may change the certified payoff.

The [earlier example](#change-only-the-plan-for-an-unseen-echo) has a different ranking, with abstention preferred. For those exact parameters, `abstentionExample` proves that one bit per row is necessary and sufficient. It records whether exactly one of the old replies follows the echo.

#### What if the circuit has only one bit?

[MemoryLoss.lean](../Rati/Physics/MemoryLoss.lean) measures how much conditional value the decoder gives up compared with the best permitted reply, taking the worst case over reference rows and echoes. In the three-state range above the bounds are tight.

| Extra information for this baseline | Minimum worst-case conditional loss | In the three-unit example |
|---|---:|---:|
| None | $V$ | 2 |
| One bit | $\min(s,V-s)$ | 1 |
| Three states | 0 | 0 |

With one bit, merge the pair of outcomes separated by the smaller payoff gap. The encoder stores the parity of two labels and the decoder chooses a reply that works for both possibilities in the merged class. Any smaller loss would force every answer to be exact, contradicting the three-state lower bound.

`within_preserves` proves that these approximate replies still cover every original target. The loss measures a missed opportunity **at the observed record**. The same lower bound on expected payment across the entire deployment still holds. The [executable examples](../examples/BranchMemory.lean) check the encoders, the impossibility of squeezing nine states into eight, and the numerical loss bounds.

### Is there a coarsest way to group counterfactuals?

The [decision memory walkthrough](DECISION_MEMORY.md) generalizes the branch experiment. The decoder may receive new evidence after the encoder has discarded its original context. This extra evidence can reduce the minimum message length and leave several incompatible ways to attain that minimum. For the two-echo updater, a coarsest grouping of whole rows exists exactly when the unseen reply never matters.

The [logical dependency example](../examples/DecisionMemory.lean) changes the permitted interventions. While a common premise is missing, further deletions leave every conclusion unsupported. Restoring that single premise makes every surviving conclusion relevant to at least one possible query.

### Which observations should the circuit buy?

Give the circuit one bit of memory. If one known wire will be expensive to inspect, remembering its value saves the entire cost of answering that query. If either of two wires can become expensive after storage, the unique optimal partition groups “both” with “neither” and “left only” with “right only”. The circuit can then recover the expensive value by reading the cheap one.

[Paid observation](DECISION_MEMORY.md#paying-for-observations) proves the general result and compares sensing before and after the query arrives. The set of possible surviving wires stays fixed. Changing future access alone changes the optimal description.

### Can the circuit use its own hardware choices as memory?

Let the circuit protect one of two sensors against a price increase. When the decoder sees only its stored bit, a single fixed installation achieves the best worst-case cost even if the installer can inspect the world. When the decoder can see the switch position, the installer can leave a second bit in the hardware. In the [four-wire experiment](../examples/Protection.lean), that cuts the required readings from two to one.

The [investment model](DECISION_MEMORY.md#investing-in-future-observations) separates what an action changes about future measurement costs from what its visible effects tell a later circuit about the past.

### Can a later circuit recover a fading trace?

A switch leaves three signals that arrive at different times. Any one component may fail. When each signal lasts one tick, every snapshot is ambiguous. A circuit that retains all three reports can still reconstruct the switch if the same component is faulty throughout. If the fault can move at each tick, even the complete history is ambiguous.

[Physical traces](PHYSICAL_TRACES.md) studies this distinction for arbitrary networks of shared components. Different readers can pool their partial observations under the same conditions. The [executable example](../examples/Traces.lean) also shows why a majority vote can fail when the wiring makes three reports depend on a single component.

### What must the circuit remember between pulses?

With one possible fault, two agreeing reports settle the bit. When the first two disagree, remember to follow the third. Those three possibilities are the smallest sufficient state space after the second pulse.

[Streaming memory](STREAM_MEMORY.md) derives the minimum at every tick for the shortest reliable stream. It also shows how a three-state reader can handle arbitrarily many faults by using more sources and an external clock. The same hardware without a clock faces a different bound when its answer must stay correct at all later stopping times.

### Which errors should a one-bit circuit accept?

If exactly one report is wrong, one bit suffices. Remember whether the first two reports agreed. If they did, the last report must be wrong. Otherwise it must be right. This rule fails on every clean stream.

[Choosing which errors to accept](PULSE_LOSS.md) solves the case where the chance of a fault lies in an interval. With no information about that chance, fresh random draws give a worst-case error of one third. If a random choice of program also persists between ticks, the error drops to one fifth. The program setting carries no evidence about the switch, yet it changes what the reader can do with its evidence.

### What if the reader forgets how to interpret a bit?

Give the reader two equally likely program settings. Reversing the register labels in just one program leaves every answer probability unchanged as long as the setting persists. Now let the setting flip with probability one quarter. The two implementations have worst-case errors of 7/16 and 5/16 even though the register remains intact.

[Convention drift](CONVENTION_DRIFT.md) derives the optimal error for a hidden flip, an uncertain flip rate, a visible change and repeated drift during a delay. With a known one-in-four flip chance, adjusting how much to trust the bit brings the error down to 2/7.

### Did the world change, or did the meaning of memory change?

An archive appears to say 0000. The world now reads 0011. Perhaps the last two features changed. Perhaps the archive originally meant 1111, the first two features changed and the convention flipped. If both histories are possible and leave identical physical traces, repeated inspection cannot settle the question.

[Self-calibration](SELF_CALIBRATION.md) gives an exact test for this ambiguity. It also shows how one can learn the old convention by provoking a change in a signal, and how three jointly informative observations can succeed when every pair is useless.

### What if the sensor and the physical model are also suspect?

Replay a memory labeled 0. Apply the same action twice. The sensor reads 0, then 1. In a deterministic two-state system with stable, one-to-one labels, the action must toggle the state. The last reading names the original state, so sensor 1 corresponds to memory 0. The reader has learned a physical rule and a translation together. It still cannot say which device has the “right” names.

[Relative calibration](RELATIVE_CALIBRATION.md) proves which translations can be identified, what predictions survive ambiguous translation, and how the guarantees change if the sensor hides physical state.

### Selection without a negotiating opponent

[Selection.lean](../Rati/Physics/Selection.lean) starts with counts $p_x$ and integer reproduction rates $r_i(x)$ fixed by an intervention. At generation $t$ there are $p_x r_i(x)^t$ descendants of type $x$. For a proposed grouping $g$, aggregate by adding counts.

> **`aggregate_iff`** — A specified coarse reproduction law preserves every aggregate history for every initial population exactly when $r_i(x)=\bar r_i(g(x))$ for every intervention and type.

The forward proof needs just one founder and one generation. The reverse proof applies at every horizon. This exact criterion relies on hereditary types, independent reproduction, fixed rates and the ability to consider every initial population.

A subsidy doubles the responsive type's reproduction rate and leaves the other type unchanged. The evaluator values each responsive descendant at one unit and pays cost $c$ once. With $m$ responsive founders, the subsidy is strictly worthwhile exactly when $c<m(2^t-1)$. One founder and cost five give a reversal between generations two and three.

This is a decision against a selection process. Bargaining adds further questions about which offers can persist, which commitments can be enforced and what outcomes should count as mutually beneficial.

## Research questions

These are proposed experiments and theorem targets.

| Direction | Next test | What would count as progress? |
|---|---|---|
| First-person anthropics | Hold the local record fixed while varying the number of executions, shared actuators, broadcasts, scoring wires and memory resets independently. | Characterize which sampling or scoring laws can be identified from internal observations. Where identification fails, derive tight bounds on decisions. |
| Bargaining and ecology | Let an offer alter type frequencies, with future offers depending on observed population history. Include mutation or resource limits. | Derive stability or a cycle from the response dynamics. Determine when replacing the population by an optimizing opponent preserves the offer ranking. |
| Logical counterfactuals | Compare a changed output, changed source and changed constraint in a circuit with shared subcomputations. | Give sufficient conditions for physical intervention and repair of a [dependency graph](../Rati/Counterfactual/RelevantCloth.lean) to commute. Test invariance under redundant wires. |
| Bounded reasoning | Charge for individual computational steps and let another circuit inspect the planner while it deliberates. | Bound deployment loss when the time spent selecting a program changes the experiment itself. Separate the costs of finding and checking a proof. |
| Imprecise probability | Compare precise laws, finite families, and families with unbounded delays. | Determine when lower expectations commute with increasing limits. Find conditions under which bid–ask intervals must narrow on settled claims. |
| Partial updating | Allow false alarms and give the circuit only bounds on detection errors. | Determine when a single fault price still suffices and quantify the cost of simpler internal representations. |
| Robust implementations | Perturb initial conditions or circuit encodings under an explicit generative law. | Quantify how much probability mass preserves a response up to an error tolerance. Check what happens when the same implementation is described twice. |

### Connections

Wentworth and Lorell's [natural latents](https://www.lesswrong.com/posts/mMEbfooQzMwJERAJJ/natural-latents-the-concepts) motivate asking which information is shared across descriptions. Their mediation and redundancy conditions are statistical. Here the wiring example asks a complementary question about preserving responses to specified changes.

The separate LocaleLean project already has σ-valuations, finite-prefix payoffs on Cantor space and uniform approximation of continuous expectations. A small bridge would give an experiment an infinite random tape, prove that a bounded run reads a finite prefix, and transport its expected payoff from the finite table. The first target is a fair independent tape with rational payoffs. General event limits and imprecise envelopes need their own hypotheses. Rati currently builds independently of LocaleLean.
