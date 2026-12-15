# Did the world change, or did the meaning of memory change?

Today's reader interprets an archive as **0000**. It looks outside and sees **0011**. Two histories fit.

| Old meaning | Features that changed | Convention changed? | Current world |
|---|---|---|---|
| 0000 | Last two | No | 0011 |
| 1111 | First two | Yes | 0011 |

Both events can happen together. To diagnose the convention, ask **what evidence could have survived from each proposed past?**

## What the reader has access to

The physical archive is intact. One old setting governed all its bits. Under one setting a 1 meant on, under the other it meant off. The reader knows its current setting and has no independent copy of the old one. The world may also have changed. We specify which later observations each past could produce.

For an archive $r$ interpreted under today's convention, the two candidate pasts are $r$ and its bitwise complement $\bar r$. Let $F(x)$ be the possible evidence from past $x$. This can include a snapshot, a whole time series or the results of an experiment.

- A particular observation diagnoses the convention exactly when it belongs to just one of $F(r)$ and $F(\bar r)$. Membership in neither exposes a failed assumption.
- A reader can **always** diagnose the convention from the full archive exactly when $F(x)\cap F(\bar x)$ is empty for every past $x$.
- If only a summary survives, replace the last condition with $F(x)\cap F(\bar y)=\varnothing$ for every pair of raw archives $x,y$ given the same summary.

[SelfCalibration.lean](../Rati/Physics/SelfCalibration.lean) proves these criteria in `permits_iff`, `full_iff` and `calibrates_iff`. A successful diagnosis lets the reader reinterpret the entire surviving archive. It can also restore the old response table of the [drifting program](CONVENTION_DRIFT.md). The theorem `restore_iff` shows why the distinction matters when the two settings prescribe different responses.

**Equal snapshots need not mean equal physical states.** If both histories have merged into the same complete state available to future experiments, `after_merge` rules out even adaptive tests of that state. If a hidden connection still differs, the next experiment may separate the histories.

## No designated stable landmark

Suppose there are $n$ named binary features and we know the set $K$ of allowed numbers of genuine changes. Any locations can change. Count the $m$ mismatches between today's reading of memory and the current scene.

| Hypothesis | Number of physical changes required |
|---|---:|
| Stable convention | $m$ |
| Flipped convention | $n-m$ |

The executable `check` tests both counts against $K$. The theorem `changes_iff` in [WorldChanges.lean](../Rati/Physics/WorldChanges.lean) gives the uniform criterion. **No two allowed counts may sum to $n$**, including a count paired with itself.

| Assumption | When exact calibration is possible |
|---|---|
| At most $k$ changes | $2k<n$ |
| Exactly $k$ changes | $2k\ne n$ |

Knowing that a large majority changed can be just as useful as knowing that a small minority changed. With four features and at most two changes, one mismatch certifies stability, three certify drift, and two leave the reader uncertain. With at most one change, two mismatches instead make **both** explanations impossible.

### How much of the old archive must survive?

The circuit compresses the raw archive before seeing the new scene. It has no access to the old key during compression. The bound concerns storage across this delay. It excludes workspace for computing the summary or processing the later observation.

Under at most $k$ changes, two archives $x,y$ can share a memory state exactly when their Hamming distance satisfies

$$
d_H(x,y)+2k<n.
$$

Indeed, the distance from $x$ to the opposite reading of $y$ is $n-d_H(x,y)$. If that distance is at most $2k$, split the differing sites between the histories to construct a common future. Otherwise the two histories cannot meet within their change budgets. The condition must hold for every pair in each memory state.

[CalibrationMemory.lean](../Rati/Physics/CalibrationMemory.lean) proves two consequences.

- At $n=2k+1$ every raw archive needs its own state. The answer is one bit, yet producing it requires carrying **all $n$ bits** across the delay.
- For any $n$, allowing even one possible change rules out a single stored bit. With two states, pasts sharing a possible future would have to get the same state because the opposite reading needs the other one. A chain of single-feature edits connects every archive to its complement.

Now change the promise. With an odd number of features and known **parity** of the change count, one bit suffices. Save the parity of the raw archive. A global inversion flips that parity, and the known change parity accounts for what the world did. [CalibrationParity.lean](../Rati/Physics/CalibrationParity.lean) gives the decoder. With three landmarks, moving from “at most one changed” to “exactly one changed” cuts the required archive from three bits to one.

## Learn the convention by provoking a change

An old switch left a physical connection. The present signal has an arbitrary unknown baseline $b$. If the old switch was on, applying a pulse inverts the signal. Otherwise the pulse has no effect. Neither reading alone says anything conclusive about the old switch. Comparing them recovers it.

Suppose memory currently says the old switch was on. Read 0 before the pulse. Under a stable convention the predicted second reading is 1. If the signal stays at 0, the convention must have flipped.

The circuit can discard the apparent memory and first reading once it stores their XOR, the predicted second reading under stability. The theorem `Probe.works_iff` proves that *every* exact two-tick reader must keep different predictions apart. A single prediction bit is sufficient.

[CalibrationProbe.lean](../Rati/Physics/CalibrationProbe.lean) also covers a fixed schedule with at most $f$ corrupted readings. Exact diagnosis requires and suffices to have **at least $2f+1$ readings at each setting**. Opposite switch values disagree throughout the driven readings if the baselines match, or throughout the undriven readings if they differ. Arbitrarily many readings at only one setting cannot work. This result assumes one shared baseline for the run.

## When the alternatives overlap

Suppose the circuit knows a joint probability law $W$ for the physical change pattern, shared by both drift hypotheses. Each feature of a pattern $s$ indicates whether that site changed. Under stability a discrepancy pattern $s$ has probability $W(s)$. Under drift it has probability $W(\bar s)$.

Compare the two probabilities and break ties with a fair coin. This rule minimizes the worse of the two conditional error rates, without assigning prior odds to drift. [CalibrationRisk.lean](../Rati/Physics/CalibrationRisk.lean) proves the exact error over all randomized rules using rational probabilities.

$$
R^*=\frac12\sum_s\min\{W(s),W(\bar s)\}.
$$

The error is zero exactly when the two supports are disjoint. It is one half exactly when the law is invariant under complementation. Between those extremes, a reader can learn something even if no observation gives certainty.

**Three features can reveal what every pair hides.** Assign each even-parity change pattern probability $3/16$ and each odd pattern $1/16$. Every feature changes with probability one half. Every pair is uniform. Every pattern remains possible. Yet all three together give 75% accuracy under either convention because inversion reverses parity.

Now allow uncertainty about the world law itself. Its mirror exchanges the probability of each pattern with its complement. Stability under the original law and drift under the mirror produce identical evidence. If both laws are possible, `Law.mirror_iff` proves that the best uniform guarantee drops to 50% accuracy. Knowing the correlations is doing real work.

## What if the new observations are also suspect?

[Relative calibration](RELATIVE_CALIBRATION.md) lets the sensor use its own unknown labels and the physical dynamics vary across candidate explanations. A reader can sometimes learn how to translate observations and how actions work in the same experiment.

## Run it

The [examples](../examples/SelfCalibration.lean) check the diagnoses, all three-feature archives and scenes, recovery of the earlier program table, a noisy pulse and the correlated change law.

```sh
lake build Rati.Physics
lake env lean examples/SelfCalibration.lean
```
