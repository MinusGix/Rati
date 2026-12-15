# What must survive between reports?

A switch sends the same bit through three separate components. They report in sequence, the reports fade, and at most one can be wrong. The circuit can update a register once per report. What should the register mean after the first two?

| First two reports | Register meaning | If the third is 0 | If the third is 1 |
|---|---|---:|---:|
| 00 | Answer 0 | 0 | 0 |
| 01 or 10 | Follow the third report | 0 | 1 |
| 11 | Answer 1 | 1 | 1 |

A disagreement tells the circuit that the fault allowance has been spent. It can forget which report came first. It must retain the consequence for how to use the next report.

**Three states are necessary.** Pick any two rows. Some column gives different answers. If the circuit enters the same state in those two cases, feeding it that final report makes it fail in one of them. Over the whole run, the minimum number of states in use goes from one to two to three and back to two. A binary register needs two bits of capacity at the peak.

What if the circuit only has one bit? [Choosing which errors to accept](PULSE_LOSS.md) looks at how the stakes and the available randomness change what the bit should mean.

Run the [executable examples](../examples/StreamMemory.lean) from the repository root.

```sh
lake build Rati.Physics
lake env lean examples/StreamMemory.lean
```

## What the bound counts

[Stream.lean](../Rati/Physics/Stream.lean) gives the reader a starting state, a deterministic update and a final answer function. An update sees the state, the current report and, unless specified otherwise, the tick. Past observations cannot be revisited. The state count excludes the external clock, the update circuit and the source of the reports. A reader with $m$ states can use a binary register of $\lceil\log_2 m\rceil$ bits.

Each tick brings a report from a distinct component. At most $e$ reports are visibly missing and at most $f$ disagree with the original bit. The reader must be correct for every allowed history. The theorem `possible_iff` checks the equivalence with the [physical trace model](PHYSICAL_TRACES.md) for one separate, live route per component. Repeated readings of a shared source need their own analysis.

## The shortest reliable stream

At $N=e+2f+1$ reports, at least $f+1$ agree with the original bit. With one fewer, the record containing $e$ gaps, $f$ zeros and $f$ ones could come from either bit.

After $t$ reports, count the ones, cap the count at $f+1$, and merge counts so low that even all ones in the remaining slots cannot reach the threshold. The resulting register ranges from $L_t=\max(0,t-e-f-1)$ to $U_t=\min(t,f+1)$. On each new one, increment up to the cap. On every tick, raise the register to the new floor if needed. At the deadline, answer one exactly at the cap.

[PulseMemory.lean](../Rati/Physics/PulseMemory.lean) proves that one such reader achieves the smallest possible width **at every tick simultaneously**. For $0\le t\le N$,

$$
W_t=U_t-L_t+1, \qquad \max_t W_t=f+2.
$$

| Wrong reports allowed | Gaps allowed | Reports needed | Minimum states after each tick, starting at tick zero |
|---:|---:|---:|---|
| 1 | 0 | 3 | 1, 2, 3, 2 |
| 2 | 0 | 5 | 1, 2, 3, 4, 3, 2 |
| 2 | 2 | 7 | 1, 2, 3, 4, 4, 4, 3, 2 |

The lower bound uses the same idea as the three-row table. The theorem `opposed_iff` asks whether a single continuation can complete one prefix to a valid zero history and another to a valid one history. Every further one needs room in the first history's fault allowance. Every further zero needs room in the second's. Gaps must fit both. If the remaining slots can be filled this way, the two states must differ. At each tick `profile_lower` exhibits $W_t$ mutually distinguishable prefixes, all admitting valid completions. The upper bound counts states even on arbitrary inputs.

### What the labels mean

Without erasures, `score_forced` proves that **every** exact reader at this horizon keeps apart all histories distinguished by the clipped count at the same tick. It can always retain more detail if it has spare capacity.

With erasures, [StreamLabels.lean](../Rati/Physics/StreamLabels.lean) gives a more flexible characterization. Through tick $f+1$, an exact reader using the minimum width at that tick has one state for each positive count on gap-free prefixes. Name its states by these counts. After seeing $p$ ones and $g$ gaps, its label must lie between $p$ and $p+g$. Between consecutive ticks in this range, a genuine one advances the label, a zero preserves it, and an allowed gap can do either. These are necessary constraints. They do not guarantee that every sequence of choices permits a correct final answer.

For example, with one possible gap and one possible wrong report, a reader that counts ones merges an initial gap with zero. Its equally economical dual counts zeros and merges the gap with one. No exact reader can merge both pairs. The label describes how the circuit will use the evidence. It need not be a guess about the missing value.

## Why compressing the past once is easier

Take five reports with at most one wrong answer. Pick any instant to transmit a summary of the past to a future decoder. If at least three reports have arrived, send their majority. Otherwise at least three remain, so send a constant and let the decoder decide from those remaining reports.

**One bit suffices at every chosen handoff. No one-bit reader can update its way through the stream.** The first statement allows unrestricted workspace on either side of a single handoff. A reader must compute the next summary from its current one and the next report.

The obstruction holds at any stream length when even one error is allowed. Consider the state just before the last report, following an all-zero or all-one prefix. Either final bit is legal in each case, and the two prefixes require opposite answers. They use up both states. The last report can therefore never change the answer. Remove that report and finish by simulating a fixed final input. The shorter reader remains correct because any valid prefix can be extended by the true bit. Repeating the argument would produce a correct reader with no observations.

See `one_bit_at_each_cut` in [StreamClock.lean](../Rati/Physics/StreamClock.lean) and `three_needed` in [BlockReader.lean](../Rati/Physics/BlockReader.lean).

## Spending observations to save memory

With an external clock, three states suffice for **any finite fault and erasure allowances**. Arrange $(f+e+1)(f+1)$ distinct reports in $f+e+1$ blocks of length $f+1$. Accept one if any block is entirely ones.

| State | Information retained |
|---|---|
| Clean | Every report in the current block so far was one. |
| Missed | A zero or gap spoiled this block. Start clean at the next boundary. |
| Won | A complete block of ones has already occurred. Keep this state. |

If the true bit is zero, an all-one block requires too many faults. If it is one, at most $f+e$ blocks can be spoiled. At least one block succeeds. This is a sufficient stream length. The proof does not establish the earliest tick at which three states suffice.

For two faults and no gaps, five reports require four states. Nine reports suffice with three clocked states. The [examples](../examples/StreamMemory.lean) check every nine-bit sequence against each original value consistent with it.

### Where does the clock live?

Require a single reader to stay correct at **every stopping time** from some deadline onward. A clocked reader can freeze its answer at the deadline. A reader using the same transition rule at every tick needs at least $f+2$ states, however late the deadline. A simple counter that saturates at $f+1$ ones attains this bound without a clock.

The proof in `Reader.stationary_lower` considers a long run of zeros followed by a long run of ones. In a stationary machine with at most $f+1$ states, any state reached by repeatedly supplying one symbol can be reached in at most $f$ steps by removing loops. Shorten just the zeros and the result must be read as one. Shorten just the ones and it must be read as zero. Both streams still meet the required minimum length and end in the same state.

The two shortened streams may have different lengths. This last lower bound concerns lasting correctness, leaving open the comparison for a clockless reader queried at just one prearranged later tick. It also matters physically who supplies the block boundaries. If the clock is part of the circuit under study, its state belongs in the accounting.
