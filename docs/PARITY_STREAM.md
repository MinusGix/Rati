# What does it cost to imitate a whole stream?

Freeze the two equally cheap [one-pair codes](PARITY_FROZEN.md) at $p_\star$. Let a later scientist see $m$ independent public labels at an unknown test noise $0<p<1/2$. Can they make a data set that looks like $n$ independent labels from the other code?

There is one randomized rule for all test noises. Its error is the largest total variation distance from the target **joint** law, taking a supremum over the noise. It must fool a reader who can examine the entire output. Getting all $n$ marginals right would allow copying the same simulated bit $n$ times.

* **Zero error.** Gates can simulate ordered labels exactly if and only if $m\ge n$, for $n>0$. No finite number of ordered labels can produce even one gate exactly.
* **One percent.** To simulate $n\ge250$ gates we need **more than $600n$ ordered records**. For 250 simulated hits or misses this means more than 150,000 input records. A fixed multiple of $n$ also suffices. The explicit estimate below uses a much larger constant.
* **Vanishing error.** As $n$ grows the [necessary and sufficient rates](#why-both-rates-suffice) are
  $$
    \liminf m/n\ge R(1/2)\quad\text{for making gates},\qquad
    \liminf m/n\ge 1/R(0)\quad\text{for making ordered labels}.
  $$
  Here $978.73<R(1/2)<978.75$ and $688.06<R(0)<688.08$. Thus **979 ordered labels per gate suffice, 978 fail**. One gate per **688 ordered labels** suffices, one per **689** fails. Even a [round trip](#why-a-round-trip-loses-almost-thirty-percent) through the other archive comes with a sharp cost.

These are sample counts for learning the test noise. The two labs that reconstruct their own reports have their private files as well. Their storage cost and reconstruction guarantees at the design noise are unchanged.

A [different choice of target](PARITY_DISAGREEMENTS.md) changes even the power of $n$. To generate fresh disagreement bits, every optimal one-pair archive needs $m/n^2\to\infty$. A small alteration to the gate reduces this to a fixed linear rate.

## A test that works on other instruments

For two populations $x,y$, put

$$
\Delta(P,Q)=\sum_j\frac{(P_j-Q_j)^2}{P_j+Q_j},
$$

with zero for two missing cells. For independent observations add these numbers to obtain a budget $D$. The observations may use different instruments. The discrimination between the full product laws satisfies

$$
\frac{D}{1+D/2}\ \le\ \Delta_{\rm joint}\ \le\ D.
$$

For the [lower bound](../Rati/Learning/TriangularEvidence.lean), add the scores $(P_j-Q_j)/(P_j+Q_j)$ of the observations. Under the two populations their sum has means $D/2$ and $-D/2$, and the two variances add to at most $D$. Compare the optimally rescaled sum with the best quadratic prediction from the entire data. [Subadditivity](../Rati/Learning/TriangularLaw.lean) supplies the upper bound.

A [simulator with error $\epsilon$](../Rati/Learning/TriangularComparison.lean) cannot increase joint discrimination by more than $8\epsilon$. Indeed, the best quadratic test predicts a sign in $[-1,1]$ and each squared loss lies between zero and four. This gives a test on the source and target budgets $S,D$,

$$
  D/(1+D/2)\le S+8\epsilon .
$$

For a large target this test alone would lose nearly all the information. **Change the populations.** Mix each population towards the other by the same amount. When response laws respect mixtures, both budgets shrink by the same factor $s$, which can be any number between zero and one. Use $sD=2\delta/(1-\delta)$, where $0<\delta<1$ and $4\epsilon\le\delta^2$. We get

$$
 D\ge 2\delta/(1-\delta)\quad\Longrightarrow\quad S\ge(1-\delta)^2 D.
$$

At one percent take $\delta=0.2$. The input must preserve at least 64% of **every** target budget of at least $1/2$. For simulations with vanishing error the required fraction approaches one on every fixed pair with growing target budget. See [MixtureBudget](../Rati/Learning/MixtureBudget.lean) for repeated samples and [PanelSimulation](../Rati/Learning/PanelSimulation.lean) for surveys with different instruments and headcounts. The same additive budget controls [regret on two actions](SLT_BALANCED_MARGIN.md).

For a **binary target whose variance stays bounded away from zero**, the [one-reading comparison on all pairs](LEARNING_PAIR_CONVERSION.md) gives the exact asymptotic cost under joint mixing. This includes instruments with a different support at each population. The proof works even when no single score meets the optimal variance ratio.

A [second family of payoff tests](LEARNING_RARE_EVENTS.md) covers binary outputs whose probabilities approach zero or one at a finite limiting rate. It matters when the new user wants to count an event whose frequency can vanish.

## Why the endpoint appears

For the gate and ordered laws at $u,v$, put $x=(u+v)/2$ and $a(x)=r-qr+qr\,x$, where $q,r$ are the two fixed mark probabilities. [Direct calculation](../Rati/Condensation/ParityFrozenDistance.lean) gives

$$
R(x)=\frac{\Delta(G_u,G_v)}{\Delta(F_u,F_v)}
=\frac{2a(x)(2-q-a(x))}{(qr)^2(2-q)(1-x^2)}
$$

for distinct noises. The midpoint suffices because moving the two noises apart changes both numerators quadratically and keeps each pair of cell probabilities' sum fixed.

At $u=0.442,v=0.498$, $R(0.47)>938$ and 250 gates carry more than $1/2$ unit of discrimination budget. Thus $0.64 R(0.47)>600$. [`Device.six_hundred`](../Rati/Condensation/ParityFrozenBudget.lean) checks the numerical comparison, including the enclosures for the mark probabilities.

Each interior midpoint is available with two distinct test noises. For vanishing error, take a fixed midpoint arbitrarily close to $1/2$ to obtain the bound for making gates, or close to zero to obtain the reverse bound. [`necessary_flags` and `necessary_gates`](../Rati/Condensation/ParityFrozenRate.lean) use continuity. The endpoints themselves need never be tested.

## Why both rates suffice

The [general conversion theorem](LEARNING_COIN_CONVERSION.md) says that if a score on one input has the right mean for the target coin and at most $r$ times its variance, then $r$ inputs per output suffice asymptotically. This assumes the target coin variance stays bounded away from zero. It includes equality.

### Ordered labels to gates

Write $s=q/2$, $A=1-s$, $k=qr$ and $d(p)=a(p)/2$. The indicators $Y,Z$ of the first and second announcements have means $s,d(p)$. They cannot both be one. With $t=(1-p)/2$ we have $d(p)=r/2-kt$. The first announcement has **constant probability**, yet it is useful. Set

$$
u=\frac{d(1/2)}{A},\qquad
f=\frac{r/2-Z-u(Y-s)}{k}.
$$

The mean is $t$. At $p=1/2$, the chosen coefficient $u$ minimizes the variance over all corrections of this form. At that endpoint

$$
\operatorname{Var}(f)=\frac{d(1/2)(A-d(1/2))}{A k^2}
=R(1/2)\cdot\frac{3}{16}.
$$

Over the entire test interval the variance of $f$ is at most this large, while the variance of a gate is at least $3/16$. This **one fixed score** gives the upper bound at the same endpoint as the lower bound. See [`Device.make_gates`](../Rati/Condensation/ParityFrozenControl.lean).

### Gates to ordered labels

First choose each position for a first announcement with probability $s$, independently. At every remaining position the problem is to make a coin of probability $d(p)/A$. On a genuine gate $G$, the score $(r/2-kG)/A$ has exactly that mean. Its variance is greatest at $p=0$, where the variance of the desired coin is smallest. Their ratio there is $1/(A R(0))$. Only a fraction $A$ of the positions need this coin. [Independent thinning](../Rati/Learning/ThinnedRate.lean) cancels that factor, giving [`Device.make_flags`](../Rati/Condensation/ParityFrozenReverse.lean).

This explains three quite different costs for making ordered records from gates. Exact simulation with a fixed supply needs one gate per record. With independent marked erasures the exact retention threshold is $k\approx0.018654$. Allow vanishing joint error at growing lengths and a fixed budget of about $1/688.07$ per record suffices.

## Why a round trip loses almost thirty percent

Start with gates. Produce a faithful ordered sample of any length, then produce gates from that sample. The second rule also works on a real ordered sample. The total variation errors add. The largest asymptotic fraction of gates that can return is

$$
\eta=\frac{R(0)}{R(1/2)},\qquad 0.70301<\eta<0.70302.
$$

[`Device.cycle`](../Rati/Condensation/ParityFrozenCycle.lean) allows the intermediate length to be any function of the horizon. Thus **1,000 gates per block can return 703 gates per block, but cannot return 704**, as the number of blocks grows. Each stage has to work at every noise. Its most demanding test settings are near the opposite end of the interval from those of the other stage. The two worst rates multiply.

This conclusion concerns preserving a specified intermediate statistical experiment. Copying the input gates outright would of course keep all of them. Likewise, the existence of a good simulation in the limit gives no finite length at which its optimal ratio is practical.

## A simple simulator for a fixed tolerance

Use the fraction $\bar Z$ of second announcements to form $\widehat t=(r/2-\bar Z)/(qr)$. It estimates the gate probability $t=(1-p)/2$ without bias and with mean squared error at most $186/m$. Move it to the nearest point $z$ in $[1/4,1/2]$. Generate $n$ independent coins **given** $z$.

For a coin of probability $t$ and one of probability $z$ the discrimination is at most $\tfrac83(t-z)^2$. Twice squared total variation is at most discrimination. Using subadditivity and [averaging over the estimated law](../Rati/Learning/SampleSimulation.lean) bounds the joint simulation error by

$$
\sqrt{248\,n/m}.
$$

[`Device.stream_bound`](../Rati/Condensation/ParityFrozenStream.lean) proves this uniformly. For one output the [exponential bound](PARITY_FROZEN.md#how-much-does-a-tolerance-change) is much better. For a whole stream, sharing one estimate induces correlations. The sharper procedure above accounts for those correlations by targeting the distribution of the count itself.

The [worked examples](../examples/Condensation.lean) are in `CondensationExamples.PrivateMasks.FrozenRecords`.

```sh
lake build Rati.Learning.PanelSimulation Rati.Condensation.ParityFrozenCycle
lake build examples.Condensation examples.CondensationAudit
```
