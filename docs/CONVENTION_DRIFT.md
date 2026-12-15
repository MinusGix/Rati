# When the meaning of a stored bit drifts

A circuit writes a bit, waits, then reads back exactly what it wrote. During the wait the program setting may have changed. Can the circuit still tell what the bit means?

Consider the [three-report experiment](PULSE_LOSS.md). A switch sends three reports in sequence, at most one wrong. After two reports the circuit must compress its evidence to one writable bit. When the last report arrives it must answer with the original switch value. It knows the tick and can draw fresh private coins at both stages.

Give the writer a fair binary setting $i$, independent of the reports. The reader sees a setting $j$ which equals $i$ with probability $1-d$ and its complement with probability $d$. The flip is independent of the input, the setting and the fresh coins. We minimize the largest error probability over the eight possible report sequences. All probabilities in Lean are rational.

Here $d$ concerns the **convention**. The chance of a faulty **report** remains unspecified. The two-setting device starts at 25% worst-case error under perfect coordination. The earlier 20% optimum needed at least three persistent settings.

## Two equivalent programs come apart

Start with the old two-setting program. Store 1 if both reports equal the setting. On reading a 1, answer with the current setting. On reading a 0, answer with the opposite setting if the last report differs from the setting, and toss a fair coin otherwise.

Now invert the labels 0 and 1 for both writing and reading in setting 0. Here is the entire change to the writer.

| First two reports | Original, setting 0 | Original, setting 1 | Relabeled, setting 0 | Relabeled, setting 1 |
|---|---:|---:|---:|---:|
| 00 | 1 | 0 | 0 | 0 |
| 01 or 10 | 0 | 0 | 1 | 0 |
| 11 | 0 | 1 | 1 | 1 |

If the setting stays fixed, the two implementations give identical answer probabilities even when we condition on the setting. Now feed both circuits **000**. Suppose the writer sees setting 0 and the reader sees setting 1. The original program stored 1, which the reader takes to mean “both reports were 1”. The relabeled program stored 0, which agrees with the final report. It answers 0.

The change protects agreements. It concentrates the cost of drifting meaning on disagreements. [ConventionAlarm.lean](../Rati/Physics/ConventionAlarm.lean) proves the exact risks in `same_when_stable`, `original_iff` and `relabeled_iff`.

| Implementation | Clean words | Last report wrong | First two disagree | Worst case at $d=1/4$ |
|---|---:|---:|---:|---:|
| Original | $3d/4$ | $(1+3d)/4$ | $1/4$ | $7/16$ |
| Relabeled | $0$ | $1/4$ | $(1+d)/4$ | $5/16$ |

Ignoring the setting and using fresh coins gives $1/3$. The original reaches that error at $d=1/9$, the relabeled version at $d=1/3$. Neither threshold is a fundamental limit on useful coordination.

## The optimal way to read the bit

When $d>1/2$, reverse the interpretation of the read setting first. Write $e=\min(d,1-d)$ for the chance of guessing the writer's setting wrong. The smallest possible worst-case error is

$$
z=\frac{1}{4-2e}.
$$

Use the relabeled writer from the table. When the last report arrives, the reader applies three rules.

1. If the stored bit agrees with the last report, use that value.
2. If they conflict and the bit matches the estimated write setting, use the bit.
3. Otherwise use the bit with probability $1-2z$ and follow the last report with probability $2z$.

Why the distinction in step 2? On disagreement the writer always stores the opposite of its setting. A match is evidence that the first two reports agreed. Drift weakens that evidence.

At $d=1/4$, the reader trusts the bit with probability $3/7$ in step 3. The strategy is perfect on both clean words and errs with probability $2/7$ on **every** faulty word. At $d=1/2$ the optimum is $1/3$. At $d=1$ the flip is predictable, restoring the $1/4$ guarantee.

### Why no other one-bit strategy improves this

[ConventionDrift.lean](../Rati/Physics/ConventionDrift.lean) allows arbitrary probabilities of saving a 1 for each prefix and write setting. The reader can independently choose any probability of overriding the final report given the read setting, stored bit and last report. The lower bound even allows mistakes on clean words.

Here is the argument behind `Code.lower` for $0\le d\le 1/2$. Suppose some code achieved error $r$ strictly below $1/(4-2d)$.

- On a final 0, it must frequently override after 11 and rarely override after 00. On a final 1, the direction reverses. In each case the difference in override probabilities, summed over the two write settings, exceeds $1-d$.
- [DriftBounds.lean](../Rati/Physics/DriftBounds.lean) uses this separation twice. For each write setting, `aligned` forces opposite stored bits to maximize the two override probabilities. Then `peak` bounds each maximum below by $1-2(1-d)r$. These probabilities already average over the hidden flip.
- After 01 either stored bit therefore makes the reader likely to override on at least one final report. Averaging over the writer's coins and setting, the errors on 010 and 011 sum to at least $1-2(1-d)r$. Both overrides are mistakes. Their sum is at most $2r$.

Rearranging gives $r(4-2d)\ge 1$, a contradiction. The matching construction and `minimax_iff` are in [ConventionRisk.lean](../Rati/Physics/ConventionRisk.lean).

## How much does the reader need to know?

**Only a range of flip rates.** If $d$ lies in $[\ell,h]$, the reader must choose one program in advance. The theorem `robust_iff` gives the same formula with $e=\min(1/2,h,1-\ell)$. Tune to the largest rate below half, reverse and tune if the whole interval lies above half, or ignore the setting if the interval includes half. The bands $[0,0.1]$ and $[0.9,1]$ both give $5/19$. The band $[0.4,0.6]$ gives $1/3$.

**A visible change.** A perfect alarm at the last tick tells the reader whether the binary setting changed. It can reconstruct the original setting, so $1/4$ is achievable for every interval. Conversely, a stable reader with fresh coins can simulate the joint effect of drift and the alarm at any fixed rate. This proves optimality in `Alarm.robust_iff`. The alarm is an extra observation about the circuit's own history.

**A known delay.** Let the convention flip independently with probability $p<1/2$ at each of $n$ intervening ticks. An even number of flips restores the original setting. The mismatch probability $d_n$ obeys $1-2d_n=(1-2p)^n$. The theorems `read_succ`, `bias` and `finite_wait` give the optimal error

$$
\frac{1}{3+(1-2p)^n}.
$$

For $p=1/4$ the first five values are $1/4,\ 2/7,\ 4/13,\ 8/25,\ 16/49$. Every known finite delay retains some advantage over fresh coins alone. This comparison allows retuning to the delay and arbitrarily precise rational probabilities. It does not price the clock, the randomness or that precision.

## Can the reader supply its own alarm?

[Self-calibration](SELF_CALIBRATION.md) removes the explicit alarm and asks which later observations let the reader recover its old convention. A world change can conceal the answer, but the way the world responds to a probe can also reveal it.

## Run it

The [executable examples](../examples/ConventionDrift.lean) check the stable equivalence, the two failure thresholds, the interval guarantees and the delay sequence.

```sh
lake build Rati.Physics
lake env lean examples/ConventionDrift.lean
```
