# From observations to program choice

**Which distinctions must survive, where, and until when?** A reasoner can sometimes forget a distinction because its future choices agree across the remaining possibilities. It can also forget because the program it installs will make the distinction later. Those explanations have very different consequences if inspection is slow, expensive or faulty.

My recommendation is to hold one small experiment fixed across several theories. Change the available interventions, evidence or computational budget one at a time. This gives us a way to ask which extra assumption actually changes a decision.

## What we have

| Question | Checked result | What to keep explicit |
|---|---|---|
| Which changes can be made independently? | [Edit factors](EDIT_FACTORS.md) classifies all cost-additive direct products of composable effects. | What counts as the same effect, what resources are charged, and who can issue each command? |
| Where is the register and which values can be written? | [Local edits](LOCAL_EDITS.md) recovers the invariant surroundings, classifies register layouts and finds the strongest attainable guarantees even without a reset. | Which edits can be issued uniformly from an unknown starting state? |
| Can current state record the intervention? | [Writable control](WRITABLE_CONTROL.md) gives a disjointness criterion and a smallest implementation that keeps a record when guarantees overlap. | Can the memory update see the physical state, or only the edit? |
| What can be inferred from one closed transition law? | [Closed control](CLOSED_CONTROL.md) derives a least interface and reconstructs both state and memory factors from responses to varying inputs. | The proposed register boundary, which settings are available, and whether one choice must work through time. |
| Which interventions can an embedded computation implement? | [Embedded control](EMBEDDED_CONTROL.md) tests uniform feedback, fixed memory, requests arriving after installation and source changes preserving the past. | Which inputs actually reach the circuit, and when? |
| What can be done at some common finishing time? | [Feedback control](FEEDBACK_CONTROL.md) reduces exact interventions on restorable domains to blind scripts and clock compatibility. | A uniform goal from an unknown start admits a separate reduction even for irreversible machines. |
| What can new observations change? | [Sensor gains](FEEDBACK_GAINS.md) gives a maximal presentation of timed control and tests when a sensor adds any uniform guarantee. | Keep exact effects, goals and minimum rank distinct. |
| Do independent guarantees reveal the physical components? | [Guarantee factors](GUARANTEE_FACTORS.md) proves a canonical product for the guarantees and classifies which splits lift when physical factors exist. | Hidden conditional updates can conceal any grouping of visible bits. |
| How much memory do independent requests need? | [Control programs](CONTROL_PROGRAMS.md) characterizes the exact budget for a shared controller and computes the partition of a writable transition table. | Whether we design the controller, test an existing program or wait for several programs to finish together. |
| Can the interventions identify independent sites? | [Control products](CONTROL_PRODUCTS.md) derives the components from timed transformations and characterizes exactly when every valid split fits one product. | Shared versus private sensors, equal deadlines and simultaneous assembly on infinite plants. |
| Can a description predict the consequences of an intervention? | [Experiments](../Rati/Physics/Experiment.lean) ask whether a response factors through a description. [Selection](../Rati/Physics/Selection.lean) gives an exact test for grouping hereditary types by their growth rates across protocols. | Which interventions are allowed? A passive description can fail under a subsidy. |
| What does a record have to preserve? | [Decision memory](DECISION_MEMORY.md) requires a common acceptable action in every group still indistinguishable at decision time. For exact prediction the memory problem becomes graph coloring. With ties, pairwise agreement can miss a joint obstruction. | What question will be asked later, and what else will be visible then? |
| Can the record be maintained? | [Streaming memory](STREAM_MEMORY.md) separates encoding once from repeatedly updating a bounded state. [Relative calibration](RELATIVE_CALIBRATION.md) shows that even complete agreement on observable predictions can coexist with opposite requirements for restoring a physical state. | Update rules, clock, label conventions, physical goal and a bound on hidden state. |
| How can one program respond to another? | [Program physics](../Rati/Cartesian/PatternPhysics.lean) separates fast and slow implementations by bounded simulation. [Modal agents](../Rati/Modal/Agents.lean) constrain responses by provability. [Bounded proofs and markets](../Rati/Modal/DecidableBoundedBridge.lean) show how adding refutations can settle claims that positive proof search leaves open. | Which inspection mechanism exists? What does a timeout mean? |
| What makes a game? | [Counterfactual bargaining](../Rati/Counterfactual/Bargaining.lean) turns choices of active wires and continuation values into a game. [Bargaining](BARGAINING_PHILOSOPHY.md) then asks how to divide surplus given specific assumptions. | Who can replace which part of the system, what else changes with it, and who values the resulting histories? |

The common object is an [`Experiment`](../Rati/Physics/Experiment.lean) with a response for each intervention and context. A record groups contexts. A prediction must agree throughout a group. A decision needs only one acceptable answer throughout it. A strategic analysis additionally specifies the deviations each participant can make. Evolution can enter as a response law with no assigned beliefs or utility.

## One experiment, three ways to make progress

A planner encounters either FairBot or an unconditional cooperator. It observes the opponent's move in a probe match. Deployment is a **fresh match against the same type**. The opponent has no memory of the probe. The planner sees no source code. An installed modal program can reason about its counterpart.

[ProgramChoice.modal_sound](../Rati/Bridge/ProgramChoice.lean) verifies both moves in every entry against the canonical modal arena, assuming a standard model of a nontrivial provability algebra. Payoffs use the project's [normalized Prisoner's Dilemma](../Rati/LogicalInduction/Decision.lean). Each entry gives our move, their move and our payoff.

| Installed program | FairBot | Unconditional cooperator |
|---|---|---|
| Always cooperate | C,C · 3/4 | C,C · 3/4 |
| Always defect | D,D · 1/4 | D,C · 1 |
| PrudentBot | C,C · 3/4 | D,C · 1 |

1. **Change the evidence.** A cooperative probe gets cooperation in both worlds. Neither fixed move is best in both. A defecting probe distinguishes the worlds, so the planner can choose the right fixed move. This uses the reset assumption.
2. **Change the deployment menu.** Keep the cooperative probe. At zero extra cost, PrudentBot attains the best payoff in each column. The planner can forget the opponent's identity. The installed program still has to respond differently. The optimal payoff is unchanged by access to the better probe once this program is available.
3. **Change the uncertainty assumptions.** With the cooperative probe and only fixed moves, two markets can resist every trader in the model forever and rank the moves oppositely. A specified distribution can select between them. A no-exploitation requirement alone leaves the choice open.

## An exact link to logical induction

Treat each installation as a claim paying its payoff in that world. Replacing the program can change the other side's move. Conditioning on having observed our move would require a separate argument.

[MarketOrder.forced_iff](../Rati/Bridge/MarketOrder.lean) proves that on a **fixed finite set of worlds**, every unrestricted logical inductor eventually prices A strictly above B exactly when A pays at least as much everywhere and more somewhere. The date can depend on the market.

* In the forward economic argument, buy A and short B whenever the order is tied or reversed. Each trade is safe everywhere and earns a fixed positive amount in one surviving world. Infinitely many such trades violate the project's [non-exploitation criterion](../Rati/LogicalInduction/Market.lean). This direction only needs that particular causal trader, and also works on shrinking streams under the stated payoff conditions.
* For the converse, if B wins somewhere, put enough weight there while retaining positive weight on every other world. This yields an unexploitable static market favoring B. If the claims agree everywhere, a static mixture prices them equally.

Thus [`mem_options_iff`](../Rati/Bridge/MarketOrder.lean) gives two ways to recognize a common best response on a finite observation cell. Check payoffs directly, or check that each rival either pays identically throughout the cell or is eventually priced strictly lower by every unrestricted market on it. Identical payoffs need their own clause. The result supplies neither a trading algorithm for a bounded reasoner nor a deadline for making the choice.

**A cost changes the conclusion immediately.** Charge PrudentBot an extra c per match. For any positive c, each fixed program can beat PrudentBot in some unexploitable market. For a specified probability q of FairBot, the two gains from inspection before cost are q/2 over defection and (1−q)/4 over cooperation. [`cost_iff`](../Rati/Bridge/ProgramChoice.lean) gives the following exact condition for strict preference over both.

```text
c < min(q/2, (1−q)/4).
```

At q = 1/3 the gains coincide at 1/6. This is the largest possible threshold because one gain rises as the other falls. The cost is a stipulated surcharge. Deriving it from execution is an open experiment.

## How to iterate

Run `lake test` to check all examples, or `lake build examples/ProgramChoice.lean` for this experiment. Use `lake env lean examples/ProgramChoice.lean` to replay printed results.

The [example](../examples/ProgramChoice.lean) uses [`DecisionTask.bestResponse`](../Rati/Physics/DecisionCheck.lean) for both the program game and a population. For one founder, passive headcount hides whether it responds to a subsidy. At cost one, withholding the subsidy is optimal for either type at one generation, allowing a tie. At two generations no common optimum remains. The horizon alone changed which distinction matters.

* Use `options` for the common actions and `against` to find contexts defeating an action. An impossible record accepts every action vacuously.
* Use `failures` to look only at reached records. With a nonempty action type, `works_iff` turns an empty result into a proof that one decoder works. For custom acceptance rules, supply a decidable predicate.
* Keep the smallest failure as a guard. Then prove the parameter boundary that explains it. Enumeration here is for small finite tables. A useful next tool would shrink a failure to one witness per rejected action and replay it via [`works_iff_no_obstruction`](../Rati/Physics/DecisionMemory.lean).

Run `lake build examples.ControlLabelling examples.ControlMarked` to check [unknown register labels](../examples/ControlLabelling.lean) and [the cost of remembering a preparation](../examples/ControlMarked.lean). The [axiom audit](../examples/ControlAudit.lean) runs with `lake build examples.ControlAudit`.

Run `lake build examples.ControlRegister examples.ControlDriver examples.ControlShift examples.ControlRelease` to check [the inferred boundary](../examples/ControlRegister.lean), [the cost of shared code](../examples/ControlDriver.lean), [changes of the partition with memory](../examples/ControlShift.lean) and [loss of independence at joint release](../examples/ControlRelease.lean).

Run `lake build examples.ControlClosed` to compare [whole histories with probes of memory](../examples/ControlClosed.lean) directly from closed step tables.

Run `lake build examples.Control examples.ControlCompute examples.ControlRequests` to check the [hidden wiring test](../examples/Control.lean), [intrinsic decomposition](../examples/ControlCompute.lean) and [shared register](../examples/ControlRequests.lean) together.

## What I would do next

1. **Let the reasoner revise its infrastructure.** The [deadline experiment](DEADLINE.md) compares observation, simulation and proof search. The [investment experiment](INVESTMENT.md) now prices their preparation and proves what to retain for a known workload. Next allow a changing mix of encounters and charge for rewriting a slot. When is keeping an apparently obsolete answer cheaper than rebuilding the inference that produced it?
2. **Let both sides replace programs.** Compute the response table under unilateral replacements and check profitable deviations before applying a bargaining rule. Compare changes of a final move, a policy and shared source. Seek a pair of descriptions that agree on outcomes but disagree on stability. Then ask which deviations a coarse description must preserve. For selection, use growth under rare introductions as a separate stability test.
3. **Run a market alongside the same trials.** Feed the [proof stream](../Rati/Modal/LogicalInductionBridge.lean) into a small rational market with explicit traders and budgets. Record price, admissible worlds and decision regret on each day. Compare the order forced by surviving worlds with actual finite-day decisions. Test [bid–ask prices](../Rati/LogicalInduction/Imprecise.lean) separately. In particular, distinguish uncertainty about the opponent from a trader's inability to compute the relevant comparison.

The longer-run question for self-location is similar. If several physical sites share a record, which proposed replacements propagate to which sites, and which consequences do we score? The common-action test can expose when a choice needs no weighting over sites. When it fails, that is a reason to study additional evidence, intervention structure or weights. It does not derive a privileged way of counting observers.
