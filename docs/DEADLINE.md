# How long does a planner need to match PrudentBot?

A timeout can be useful evidence. Suppose a simulated FairBot would finish by tick 2, and an unconditional cooperator would finish at tick 7. At tick 2 silence tells the planner to defect. If it remembers the two speeds but forgets which type is faster, either type might be silent. Now it may have to wait until tick 7.

**A single bit that identifies neither opponent saves five ticks.** It records how to interpret a later observation. This is a small strategic example of [relative calibration](RELATIVE_CALIBRATION.md).

## The game and the clock

The [program comparison](RESEARCH_MAP.md#one-experiment-three-ways-to-make-progress) gives PrudentBot 3/4 against FairBot and 1 against an unconditional cooperator. A selector can match both payoffs by installing a fixed cooperator in the first world and a fixed defector in the second. [`optimal_iff`](../Rati/Bridge/Deadline.lean) proves those choices are necessary too.

The deadline is for selecting the program. The match then starts fresh against the same type. The planner receives only stored information and the outputs of the enabled channels. It can precompute its decision table for the known setup. Each engine runs in parallel at a configurable rate. Zero disables an engine. The comparison below assigns each enabled engine one unit of its own budget per tick.

| Resource available alone | Earliest tick guaranteeing both target payoffs |
|---|---:|
| Retained reply to a previous cooperative probe | Never |
| Retained reply to a previous defecting probe | 0 |
| New defecting probe with four ticks of round-trip latency | 4 |
| Simulation with both delays set to 0 | 2 |
| Simulation with both delays set to 5 | 7 |
| Proof search with either delay | 3 |

A previous probe has already finished when this clock starts. [`memory_states`](../Rati/Bridge/Deadline.lean) shows that when the live signals coincide, two memory states suffice and one cannot work. The model charges no time for reading a bit or looking up the final decision.

## What the engines compute

Both engines ask whether the opponent would cooperate against **fixed defection**. The [response proofs](../Rati/Bridge/ResponseSearch.lean) connect their answers to the original game.

* **Simulation** runs the [VM](../Rati/Cartesian/PatternPhysics.lean). Against a fixed move, one response program returns its input and the other returns true. Wrapping either in `delay d` takes exactly `d + 2` levels of evaluator depth, including the final zero-delay instruction. A timeout remains distinguishable from a completed negative answer.
* **Proof search** receives a verified specification of the eventual response. The claim is named by a literal definition in [`DiagForm`](../Rati/Modal/EffectiveDiagonal.lean). Search works backwards through definitions, truth introduction and bounded provability. The positive case uses truth introduction, a definition axiom and modus ponens. Every proof of this named formula costs at least three units. In the other case cooperation would require a proof of falsity. [`proveReply_iff`](../Rati/Bridge/ResponseSearch.lean) proves the search finds a proof exactly when the full system has one within budget for this question.

These are two interfaces to the fixed-move response table. They do not simulate arbitrary modal self-reference. The proof engine benefits from a specification that abstracts away the delay. Its cost depends on the representation of the claim. Neither depth nor proof cost measures host CPU time, and preparing the specification is outside the clock.

## When do the channels substitute for one another?

[`Setup.frontier`](../Rati/Bridge/Deadline.lean) proves a selector exists exactly when at least one condition holds by time t.

* The stored records differ.
* The fresh probe has returned.
* The available simulation depth reaches the faster response.
* The available proof budget reaches three.

If all four fail, even a joint decoder sees identical records. [`choose_optimal`](../Rati/Bridge/Deadline.lean) verifies an executable selector that cooperates when ambiguous. It uses silence as evidence only when the known timing model warrants it.

Now allow both assignments of the two delays. The log can record only the assignment. [`timing_frontier`](../Rati/Bridge/TimingMemory.lean) proves the simulation threshold is the **minimum** completion depth if the log distinguishes the assignments and the **maximum** otherwise. This holds for arbitrary delays and rates. With depths 2 and 7, adding proof search reduces the uncalibrated deadline to 3. The calibrated deadline stays at 2.

## What is an outside answer worth?

For a known timing model and probability q of FairBot, [`best_attains` and `expected_le`](../Rati/Bridge/ProbeValue.lean) verify an optimal deterministic decoder. When the record is ambiguous it takes the better fixed move under q.

[`gain_eq`](../Rati/Bridge/ProbeValue.lean) computes the gross value of buying a trial. It is zero if the reply arrives late or the other resources already suffice. Otherwise it is `min(q/2, (1−q)/4)`. Buy for a strict expected improvement exactly when the quoted price is below this gain.

With q = 1/3, delivery at tick 2 and proof budget growing by one per tick, the reply is worth 1/6 at deadline 2 and zero at every other deadline. Extra time can erase the value of a purchase.

Run the [guarded comparisons](../examples/Deadline.lean) from the project root.

```sh
lake build examples/Deadline.lean
lake env lean examples/Deadline.lean
```

The example enumerates ticks 0 through 9 using the [finite decision checker](../Rati/Physics/DecisionCheck.lean). The theorems range over all natural deadlines.

## What if the planner pays for preparation?

[Investment and memory](INVESTMENT.md) charges for building the proof engine, observing a regular opponent and learning a timing convention. A fixed mix of opponents can favor different records as the number of encounters grows.
