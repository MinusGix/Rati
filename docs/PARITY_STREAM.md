# What does it cost to imitate a whole stream?

Freeze the two equally cheap [one-pair codes](PARITY_FROZEN.md) at $p_\star$. Let a later scientist see $m$ independent public labels at an unknown test noise $0<p<1/2$. Can they make a data set that looks like $n$ independent labels from the other code?

There is one randomized rule for all test noises. Its error is the largest total variation distance from the target **joint** law, taking a supremum over the noise. It must fool a reader who can examine the entire output. Getting all $n$ marginals right would allow copying the same simulated bit $n$ times.

* **Zero error.** Gates can simulate ordered labels exactly if and only if $m\ge n$, for $n>0$. No finite number of ordered labels can produce even one gate exactly.
* **One percent.** To simulate $n\ge250$ gates we need **more than $600n$ ordered records**. For 250 simulated hits or misses this means more than 150,000 input records. A fixed multiple of $n$ also suffices. The explicit estimate below uses a much larger constant.
* **Vanishing error.** As $n$ grows, the lower limit of the number of ordered records per simulated gate must be at least $R(1/2)$, between **978.73 and 978.75**. In the other direction the lower limit of the number of gates per ordered record must be at least $1/R(0)$, where $688.06<R(0)<688.08$.

These are sample counts for learning the test noise. The two labs that reconstruct their own reports have their private files as well. Their storage cost and reconstruction guarantees at the design noise are unchanged.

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

## Why the endpoint appears

For the gate and ordered laws at $u,v$, put $x=(u+v)/2$ and $a(x)=r-qr+qr\,x$, where $q,r$ are the two fixed mark probabilities. [Direct calculation](../Rati/Condensation/ParityFrozenDistance.lean) gives

$$
R(x)=\frac{\Delta(G_u,G_v)}{\Delta(F_u,F_v)}
=\frac{2a(x)(2-q-a(x))}{(qr)^2(2-q)(1-x^2)}
$$

for distinct noises. The midpoint suffices because moving the two noises apart changes both numerators quadratically and keeps each pair of cell probabilities' sum fixed.

At $u=0.442,v=0.498$, $R(0.47)>938$ and 250 gates carry more than $1/2$ unit of discrimination budget. Thus $0.64 R(0.47)>600$. [`Device.six_hundred`](../Rati/Condensation/ParityFrozenBudget.lean) checks the numerical comparison, including the enclosures for the mark probabilities.

Each interior midpoint is available with two distinct test noises. For vanishing error, take a fixed midpoint arbitrarily close to $1/2$ to obtain the bound for making gates, or close to zero to obtain the reverse bound. [`necessary_flags` and `necessary_gates`](../Rati/Condensation/ParityFrozenRate.lean) use continuity. The endpoints themselves need never be tested.

## A simple simulator for a fixed tolerance

Use the fraction $\bar Z$ of second announcements to form $\widehat t=(r/2-\bar Z)/(qr)$. It estimates the gate probability $t=(1-p)/2$ without bias and with mean squared error at most $186/m$. Move it to the nearest point $z$ in $[1/4,1/2]$. Generate $n$ independent coins **given** $z$.

For a coin of probability $t$ and one of probability $z$ the discrimination is at most $\tfrac83(t-z)^2$. Twice squared total variation is at most discrimination. Using subadditivity and [averaging over the estimated law](../Rati/Learning/SampleSimulation.lean) bounds the joint simulation error by

$$
\sqrt{248\,n/m}.
$$

[`Device.stream_bound`](../Rati/Condensation/ParityFrozenStream.lean) proves this uniformly. For one output the [exponential bound](PARITY_FROZEN.md#how-much-does-a-tolerance-change) is much better. For a whole stream, sharing one estimate induces correlations. Matching the variance of the number of hits is a promising route to a smaller overhead.

The [worked examples](../examples/Condensation.lean) are in `CondensationExamples.PrivateMasks.FrozenRecords`.

```sh
lake build Rati.Learning.PanelSimulation Rati.Condensation.ParityFrozenStream
lake build examples.Condensation examples.CondensationAudit
```
