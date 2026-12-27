# What should the second reader say?

At 10% disagreement, **22 different transcript partitions** achieve the same minimum price. Some tell an observer more about the two hidden bits than others. Two even support exactly the same randomized decisions while allowing different deterministic predictions.

Take the [two-copy problem](PARITY_PUBLIC_MASKS.md#two-copies-of-the-same-binary-law). The bits $B,C$ are fair and disagree with probability $0<p<1/2$. Both readers get independent draws from the same binary law, independent of the bits. Choose its bias freely. Keep every public message. Each reader must still recover its own report using its private record. The observer sees only the transcript.

## The entire list

Write $q=\min(Q,b)$ for the [optimal rare-face probability](PARITY_PUBLIC_MASKS.md#three-competing-marks), $h$ for binary entropy and $p_C\approx0.09908884$ for the crossing $Q=b$. Choose a first speaker and a marked bit. The first question is always **did you see that bit and the rare face?**

* At $p\le p_C$, one optimum asks for the second bit on a miss and stops on a hit. Call this `full`.
* At $p\ge p_C$, ask the second reader the same question on a miss. On a hit, the first bit is already public. The second reader can use up to $h((1-p)q)$ nats of **conditional** entropy on that branch.

Both options are available at equality. For the second option, the table lists every possible answer on a hit. Agreement and disagreement refer to the two bits. The coin face in the table belongs to the second reader.

| Reply | What the observer learns on a hit | Conditional entropy | Last allowed noise |
|---|---|---:|---:|
| `stop` | Nothing further | $0$ | All |
| `both` | Whether the second reader also has the marked bit and rare face | $h((1-p)q)$ | All |
| `rare` | Whether disagreement occurs with the rare face | $h(pq)$ | All |
| `heavy` | Whether disagreement occurs with the common face | $h(p(1-q))$ | $p_H\approx0.14460460$ |
| `bit` | Whether the bits disagree | $h(p)$ | $p_B\approx0.13502175$ |
| `split` | Whether the bits disagree and, if so, which face occurred | $h(p)+p h(q)$ | $p_S\approx0.12172185$ |

**Why only these?** The opening exhausts the budget of the reader who hears it. [All further messages](../Rati/Condensation/ParityInteractiveCopiesExact.lean) can be represented by one answer depending on the opening and the second report. [The cost of an extra answer](../Rati/Condensation/ParityInteractiveExtra.lean) is its conditional entropy times the chance of reaching the branch. If the two agreeing reports have different labels, distinguishing them already uses the whole allowance. Otherwise the second speaker partitions three possibilities, giving five more choices. This [six-case argument](../Rati/Condensation/ParityInteractiveCopiesModes.lean) also rules out larger answer alphabets. Every optimal conversation, however long, [compresses to two messages](../Rati/Condensation/ParityInteractiveCopiesRecords.lean) with the very same partition. Every optimal private slot is determined by that reader's own report and the public record, even on an extension of the source.

Each cutoff is the unique equality between the entropy in the table and the allowance. For `bit` and `heavy` this simplifies to $p=(1-p)q$ and $p=q$, respectively. Lean proves [uniqueness and rational brackets](../Rati/Condensation/ParityInteractiveCopiesCutoffs.lean) and [which endpoint is included](../Rati/Condensation/ParityInteractiveCopiesPhase.lean). The decimal values here are rounded.

## How many different optima?

Count two transcripts as the same partition if they separate exactly the same pairs of worlds. To compare their information, average out the coins conditional on the hidden bits. Call two resulting experiments equivalent if each can simulate the other by stochastic postprocessing. A maximal class is one that no other optimum strictly improves in this order.

| Disagreement | Partitions | Experiment classes | Maximal classes |
|---|---:|---:|---:|
| $0<p<p_C$ | 4 | 4 | 4 |
| $p=p_C$ | 26 | 22 | 8 |
| $p_C<p\le p_S$ | 22 | 18 | 4 |
| $p_S<p\le p_B$ | 18 | 18 | 4 |
| $p_B<p\le p_H$ | 14 | 14 | 6 |
| $p_H<p<1/2$ | 10 | 10 | 6 |

The [partition count](../Rati/Condensation/ParityInteractiveCopiesCount.lean) includes both first speakers and both marked bits. Swapping speakers duplicates `both`. The [class count](../Rati/Condensation/ParityInteractiveCopiesProfiles.lean) also identifies `split` with `bit`. Losing `split` changes only the partition count. Losing `bit` increases the number of maximal classes because two incomparable replies become competitive.

The [complete comparison](../Rati/Condensation/ParityInteractiveCopiesBlackwell.lean) has a short test. To simulate a target, the source must mark the same bit.

* With the same speaker first, the source must give a full answer on a miss if the target does. On a hit it must offer at least as much information. Silence is weakest, `heavy` improves on `rare`, and `bit` and `split` can simulate all hit answers. `both` is incomparable with `rare` and `heavy`.
* With opposite speakers first, the source must be `both`, `bit` or `split` and the target must be `both` or `stop`.

These comparisons concern all decisions about the **bits**. A question about the coin faces can tell `split` and `bit` apart.

## A common prediction

An observer must give one binary guess, scored separately against both bits in speaking order. For `full` the [unique undominated error pair](../Rati/Condensation/ParityInteractiveCopiesPrediction.lean) is $(p-pq/2,pq/2)$. For all the other replies put
$$
e=\frac{1-(1-p)q(2-q)}2,\qquad \delta=\frac{pq}2,\qquad c=q\delta,\qquad d=(1-q)\delta.
$$
The undominated errors are exactly $(e+u,e-u)$. Each distinguished disagreement label lets the observer move its mass from one error to the other.

| Answer | Possible $u$ for a deterministic guess |
|---|---|
| `stop` or `both` | $0$ |
| `rare` | $0,c$ |
| `heavy` | $0,d$ |
| `bit` | $0,\delta$ |
| `split` | $0,c,d,\delta$ |

This explains why the timing of a choice matters. With a **fixed** transcript, [`split` satisfies some simultaneous error caps that `bit` cannot](../Rati/Condensation/ParityInteractiveCopiesChoice.lean). A randomized guess fills the interval from zero to the largest listed shift. If the **protocol** can be chosen after the error caps are announced, [the union](../Rati/Condensation/ParityInteractiveCopiesMixtures.lean) of `rare`, `heavy` and `bit` already gives every deterministic compromise in `split`. All three are available whenever `split` is.

The general [decision frontier](../Rati/Condensation/DecisionFrontier.lean) works for any family of binary targets. A cap vector is feasible when it lies above a frontier point. With [randomized guesses](../Rati/Condensation/RandomizedFrontier.lean), use the convex hull of the frontier.

## Committing before the task is known

Fix the first speaker, marked bit and repeat-on-miss rule, with $p\ge p_C$. Commit to **one** allowed hit answer. Later an observer chooses the best action for a task with any finite action set and rewards in $[0,1]$. Regret is the worst loss of expected reward against someone who could choose the answer after seeing the task. Both sides pay the optimum compression price. At $p_C$ this comparison keeps the repeat-on-miss rule, so `full` is outside the comparison.

| Noise | Best with unknown prior | Worst loss | Best for the noisy pair | Worst loss |
|---|---|---:|---|---:|
| $p_C\le p\le p_B$ | `bit` or available `split` | $0$ | Same | $0$ |
| $p_B<p\le p_H$ | `heavy` | $q^3/(1+q)$ | `heavy` | $pq^3/2$ |
| $p_H<p<1/2$ | `rare` or `both` | $q^2(1-q)/(2-q)$ | `rare` | $pq^2(1-q)/2$ |

The [unknown-prior result](../Rati/Condensation/ParityInteractiveCopiesMinimax.lean) allows every prior on the two bits at evaluation time. The [specified-prior result](../Rati/Condensation/ParityInteractiveCopiesPriorMinimax.lean) fixes that prior before the reply is chosen. In both cases the allowable replies still come from the original noisy source.

For any specified prior let $a,b$ be its **unconditional masses** of agreement and disagreement on the row where the first bit is the marked bit. If either is zero every allowed hit answer ties. Otherwise the first two recommendations stand and the middle loss is $q^2\min(a,bq)$. In the last phase mark the less likely state, `rare` for $b\le a$ and `both` for $a\le b$, with loss $q^2(1-q)\min(a,b)$. The noisy pair has $a=(1-p)/2$ and $b=p/2$.

The [comparison theorem](LEARNING_COMPARISON.md#one-binary-question) explains the calculation. A hit reveals the first bit. The reply then reveals the second bit or stays silent, with silence probabilities in agreement and disagreement order
$$
(1,1),\quad (1-q,1),\quad (1,1-q),\quad (1,q),\quad (0,0),\quad (0,0)
$$
in the order of the first table. Use the [loss formula](../Rati/Condensation/ParityInteractiveCopiesPenalty.lean) on these two states and multiply by $q$, the hit probability conditional on the marked bit. For a specified prior use the [weighted version](../Rati/Condensation/ParityInteractiveCopiesPrior.lean) with $a,b$ above.

## Reproduce the checks

`lake build examples.CondensationAudit` checks the [worked examples](../examples/Condensation.lean) including 14% and 15% disagreement. `python3 -B examples/parity_public_masks.py` independently enumerates the optimal partitions and common guesses at sample laws. Add `--lp` with NumPy and SciPy installed to solve for the best stochastic conversions between the actual transcript channels. For each fixed opening it also optimizes the reward table independently. The numerical checks include both speaker orders, the cutoffs, and priors with missing states. The classifications and formulas above are Lean theorems.
