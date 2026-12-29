# How many records buy an independent sample of coins?

An unknown state $x$ gives the distribution $P_x$ of an observation from a finite alphabet. A second instrument returns a coin of probability $t_x$. Can we manufacture data from the second instrument using only independent readings of the first?

The output should work for a reader who **has not yet chosen a test**. Use a randomized rule independent of $x$ and bound its total variation error on the entire output, uniformly in $x$. The requested number $N_i$ of independent coins tends to infinity. The supply $M_i$ of observations can change with $i$.

## One score is enough under a variance condition

Suppose $t_x(1-t_x)\ge v>0$ for every $x$. Find a score $f$ on one reading such that

$$
\mathbb E_x f=t_x,\qquad
\operatorname{Var}_x f\le r\,t_x(1-t_x)
$$

for every $x$, where $r>0$. [`SampleConversion.coins`](../Rati/Learning/CoinConversion.lean) proves that the following condition **suffices**, including equality,

$$
\liminf_i M_i/N_i\ \ge r.
$$

The score can be negative or greater than one. The theorem assumes neither a parametric form for $x$ nor a common support for the input laws. It is an existence result with a finite randomized construction. The constants in the general bound can be large.

In Lean, [`AtLeast M N r`](../Rati/Learning/SampleConversion.lean) says $cN_i<M_i$ eventually for each $0\le c<r$. In the same file `Vanishing K L M N` requires every positive tolerance to work eventually. It is equivalent to a single sequence of tolerances tending to zero with eventual simulations.

For families closed under joint mixing of the two instruments, there is a [necessary test on every pair](PARITY_STREAM.md#a-test-that-works-on-other-instruments). If the target discrimination divided by the input discrimination approaches $r$ on some pairs, these two results match. The [optimal parity records](PARITY_STREAM.md) give two examples after accounting for marked erasures. In fact for a binary target with variance bounded below, [the test alone suffices](LEARNING_PAIR_CONVERSION.md) under this mixture assumption. The pilot can also select the score. A single fixed score can give a strictly worse variance bound.

## Why generating coins at the sample mean wastes data

Estimating $t$ and generating $N$ coins at that estimate works for fixed positive tolerance. It can leave the simulated count too variable. In the absence of clipping, a random probability $Z$ of mean $t$ gives count variance

$$
N t(1-t) + N(N-1)\operatorname{Var}(Z).
$$

At proportional sample sizes the extra variance can be comparable to the original variance. Instead **use the noise in the estimate as part of the randomness in the output**.

Take $n$ groups of $a$ observations each, plus $n$ extra pairs of observations as a pilot. The target length is $nb$. A group supplies the real estimate $b\bar f$ for its count. It already has mean $bt$. Its variance falls short of that of a true count by

$$
D=b\,t(1-t)-\frac{b^2}{a}\operatorname{Var}(f).
$$

The pilot can estimate this without knowing $x$. For a pair with scores $U,V$, take

$$
H=b(U-UV)-\frac{b^2}{a}(U^2-UV).
$$

Its mean is $D$. Compute $\bar H$ over the pilot pairs. In each group independently add a fair random sign times $\sqrt{\max(\bar H,0)}$. The adjusted estimates remain unbiased conditional on the pilot. When $D\ge-b\delta$ the mean absolute discrepancy in their conditional second moments from the true block second moment is at most

$$
\sqrt{\mathbb E[H^2]/n}+b\delta .
$$

See [CountVariance](../Rati/Learning/CountVariance.lean) and [CountPilot](../Rati/Learning/CountPilot.lean). The proof uses a uniform bound on $H^2$.

Sum the adjusted estimates. Add three independent uniforms on $[0,h]$ and round to either neighboring integer with weights that preserve the fractional part in expectation. Draw a uniformly shuffled binary string with that many successes. Outside the possible range, output all misses. The Lean [protocol](../Rati/Learning/CountProtocol.lean) gives a finite probability kernel by integrating the rounding probabilities, so the continuous uniforms need never be recorded.

## Why every test works

When $nb$ genuine tosses are given, the positions of the successes are uniform conditional on the count. This [reconstructs the whole law](../Rati/Learning/CountShuffle.lean). Fix any test on strings with values in $[0,1]$. Average it over the shuffles and linearly interpolate across adjacent counts. We have a continuous function $F$ on the real line, bounded between zero and one.

1. **The cost of smoothing genuine counts.** Write $S_j$ for the number of hits in $j$ tosses. Symmetry gives
   $$
   (j+1)t(1-t)\,\mathbb E[F(S_j)-F(S_j+1)]
   =\mathbb E[((j+1)t-S_{j+1})F(S_{j+1})].
   $$
   Thus [a unit shift](../Rati/Learning/CountShift.lean) costs at most $1/\sqrt{jv}$. [Interpolation](../Rati/Learning/CountSmoothing.lean) extends this to a shift by any nonnegative real multiple. The total cost of the three averages on the true sample is at most $3h/\sqrt{nbv}$.
2. **Replacing an entire group.** [Three moving averages](../Rati/Math/MovingAverage.lean) give a smooth test with quadratic coefficient bounded by $2/h^2$ and Taylor remainder at displacements up to $R$ bounded by $8R^3/h^3$, uniformly over the original test and the expansion point. Condition on the pilot. Replace [one block at a time](../Rati/Learning/CountReplacement.lean). The constant and linear terms cancel, and only the second-moment mismatch and the two remainders remain.
3. **Adding the costs.** The blocks and pilot are independent by [regrouping the original readings](../Rati/Learning/CountBlocks.lean). Let $R$ bound the absolute size of either kind of count, including the adjustment, and let $C$ bound $|H|$. The joint error is at most
   $$
   \frac{3h}{\sqrt{nbv}} + n\left[
     \frac{2}{h^2}\left(\sqrt{C^2/n}+b\delta\right)
     +\frac{16R^3}{h^3}\right].
   $$
   The Lean choices for $C$ and $R$ use sums of absolute table entries. They ensure finiteness without optimizing sample sizes.

## Why equality in the rate works

Choose $\tau>0$ small, take $\delta=\tau^3$ and $h=\tau\sqrt{nb}$. For fixed $a,b$, the displayed upper bound [tends to](../Rati/Learning/CountLimit.lean) $(3/\sqrt v+2)\tau$. The block sizes can be chosen with

$$
\frac{r}{1+\delta}\le\frac ab,\qquad \frac{a+2}{b}<r.
$$

The first inequality gives $D\ge-b\delta$. The second buys the pilot and pays for rounding up the number of blocks, even if the actual sample ratio approaches $r$ from below. For each tolerance, fix $\tau$ and then the two block sizes before taking the limit. This order avoids any implicit bound on the growth of the score tables.

## What if the target sometimes reports nothing?

If each output is independently needed with probability $p>0$ and otherwise a known symbol is emitted, rate $pr$ suffices. First draw the mask of requested positions. A supply of $\lceil pN+c\sqrt N\rceil$ positions overflows with probability at most $1/c^2$. See [ThinnedSample](../Rati/Learning/ThinnedSample.lean) and [ThinnedRate](../Rati/Learning/ThinnedRate.lean). The mask and the added random signs are internal to the simulator.

There is a useful connection to [Matsumoto's analysis of classical cloning](https://arxiv.org/abs/1107.1090) and the [sample amplification problem studied by Axelrod and coauthors](https://arxiv.org/abs/2201.04315). Those questions include making more data from the same family. Here the input and output instruments can differ. The argument above works directly with finite tests and moments, without a Gaussian approximation.

```sh
lake build Rati.Learning.CoinConversion Rati.Learning.ThinnedRate
lake build Rati.Condensation.ParityFrozenCycle examples.Condensation examples.CondensationAudit
```
