# What can we still learn if the noise changes?

Two instruments report fair bits that disagree with probability $p$. Each report also contains an independent private draw. Design an [optimal lossless code](PARITY_SOLUTION.md) once, at noise $p_0$. Now keep the code fixed. A later scientist gets only the shared labels of fresh independent pairs at an unknown noise $0<p<1/2$.

**All the optimal one-pair codes are ordered by how useful those labels are for learning the new noise.** To compare two of them, choose any two distinct test noises. Compute how much each label law changes between the tests. The code with the larger change can simulate the other at *every* noise. Even extra samples cannot reverse a strict inequality if simulation has to be exact.

At the [crossing](PARITY_PEAK.md) $p_\star\approx0.15895568$, the two kinds of record minimize the same entropy cost on the **same experiment**. For the later scientist they differ dramatically.

| What must the later scientist do? | Checked result |
|---|---|
| Simulate $n$ ordered records using independent random retention of $n$ gates | A retention probability of **1.86539…%** is necessary and sufficient |
| Simulate the same outputs from a fixed number of gates | Must have **at least $n$** gates |
| Simulate one gate exactly from ordered records | Impossible at every finite sample size |
| Simulate one gate within total variation $0.00017$ | An explicit randomized rule suffices with $60{,}000$ ordered records |
| [Simulate 250 gates within 1% total variation](PARITY_STREAM.md) for the entire stream | More than 150,000 ordered records are necessary |
| [Convert growing streams with vanishing error](PARITY_STREAM.md#why-both-rates-suffice) | 979 ordered records suffice per gate. One gate suffices per 688 ordered records. Both integer comparisons are tight |
| [Return to gates after a faithful conversion to ordered records](PARITY_STREAM.md#why-a-round-trip-loses-almost-thirty-percent) | The sharp fraction of gates that can return is between 70.301% and 70.302% |
| Decide on which side of the crossing the new noise lies | A gate rule beats every ordered rule with up to **43 times** the data in worst-case regret, for at least 169 gate records |

The [worked examples](../examples/Condensation.lean) are in `CondensationExamples.PrivateMasks.FrozenRecords`. The last row charges the distance from the crossing for a mistake. The sample comparisons in the table start with the public labels alone. Neither private file, the realized bits, nor the underlying masks are available.

## A comparison from two test settings

Let $K_p,L_p$ be the one-record laws. For any distinct $u,v$ in the noise interval write

$$
D_K(u,v)=\tfrac12\sum_y |K_u(y)-K_v(y)|.
$$

For $m\ge0$ and $n\ge1$,

$$
\boxed{\quad K^{\otimes m}\succeq L^{\otimes n}
\quad\Longleftrightarrow\quad
m\ge n\ \text{ and }\ D_K(u,v)\ge D_L(u,v).\quad}
$$

Here $\succeq$ means there is a single randomized rule from the input sample to the output sample whose law is exactly right simultaneously for every $p$. It can process the whole sample at once. This is [Blackwell comparison](LEARNING_COMPARISON.md) with the *noise* as unknown. A simulation lets the scientist use any downstream decision rule. The theorem presumes the two test **laws** are known. Two data points would give very little evidence about their probabilities.

[`Device.classify`](../Rati/Condensation/ParityFrozenLabels.lean) and [`Fitted.exchange`](../Rati/Condensation/ParityFrozenExchange.lean) prove this for arbitrary finite independent private masks and finite extensions. Each code can have a different design noise, law and alphabet. The shared label and projection from its finite extension to the reports stay fixed. At each new noise the extension must give the specified report distribution under that projection. Its other randomness can vary. Optimality is required only at the design noise. The theorem uses the unrestricted optimum over masks. An optimum subject to a particular mask budget can have another shape.

### Why the codes are ordered

The [equality theorem](PARITY_EQUALITY.md) reduces every optimum to one of two partitions. Fixed relabelings work for every new noise. Write $t=(1-p)/2$ for the chance of a gate hit, meaning that both bits have the selected value. The selected value can be zero or one and either reader can have priority.

* A gate reports that hit. Its change between the test settings is $|u-v|/2$.
* With ordered announcements, let $q,r$ be the two fixed [mark probabilities](PARITY_PINNING.md) at the design noise. The first reader announces a marked bit. If the first reader is silent, the second gets a turn. The probabilities of first announcement, second announcement and silence are

$$
  \left(q/2,\quad r/2-qr\,t,\quad 1-q/2-r/2+qr\,t\right).
$$

The first probability is constant. A change in $t$ moves mass only between the second announcement and silence. Hence the change between the tests is **$qr\,|u-v|/2$**. A gate can simulate these labels just by inserting its hit indicator in place of $t$. This reproduces the marginal public law at each $p$. It need not reproduce the coupling with the original bits.

Both mark rates [fall strictly](../Rati/Condensation/ParityPeak.lean) with the design noise on the ordered branch. To go from $(q,r)$ to smaller $(q',r')$, keep the earlier label with probability $d=q'r'/(qr)$. Otherwise generate a label from the fixed residual probabilities obtained by subtracting $d$ times the earlier law from the later law and dividing by $1-d$. For distinct designs these probabilities are nonnegative and all terms in $t$ cancel. [`Design.dilute_post`](../Rati/Condensation/ParityFrozenDesign.lean) checks the construction. Thus every earlier design can serve every strictly later one. Two gate designs are equivalent. At the same crossing noise the gate is strictly better for this use.

### Why more samples cannot reverse the order exactly

For an ordered design the formula is still a probability vector all the way up to $t=1/(2q)$. An earlier ordered design has larger $q$, so its second probability is **negative** there. In the comparison with a gate, use $t=-1$ instead. The ordered law still makes sense, while the gate would have negative hit probability.

The test at an impossible value of $t$ is justified by a polynomial identity. For $m$ inputs a randomized simulator's probability of each output is a polynomial of degree at most $m$. Exactness on the true interval forces the polynomial identity everywhere. A stochastic rule acting on genuine probabilities at the extrapolated value cannot produce a negative entry. The same reasoning shows why a varying product of $n$ outputs needs at least $n$ inputs. Some output word has degree exactly $n$.

## A theorem for other experiments

The interpolation argument also works for **any two finite instruments measuring a fresh hidden bit per observation**. Conditional on the bit, instrument $A$ has two fixed output laws $A_0,A_1$, and likewise for $B$. The population draws each bit independently with a common unknown chance $t$. Write $A(t)=(1-t)A_0+tA_1$.

Take $n>0$. If one joint simulator takes $A(t)^{\otimes n}$ to $B(t)^{\otimes n}$ at just **$n+1$ distinct proportions**, then there is a single one-observation rule that sends $A_0$ to $B_0$ and $A_1$ to $B_1$. Conversely, that rule works on every sample by processing its entries independently. The grid can miss both pure populations. This result concerns a new hidden bit on each draw. Repeating measurements of one fixed hidden bit gives a different experiment.

[`BinaryMixture.dominates_iff`](../Rati/Learning/MixtureComparison.lean) proves the result. [Interpolation](../Rati/Learning/MixturePolynomial.lean) extends the identity to signed rows for every real $t$. A stochastic matrix contracts the sum of absolute values. On a product that sum is a power, so we can cancel the common exponent $n$. For a prior weight $x\ne 1/2$, put $t=(x-1)/(2x-1)$ and multiply the inequality by $|2x-1|$. This compares

$$
\sum_y |x A_0(y)-(1-x)A_1(y)|
$$

for the two instruments. Continuity gives the missing midpoint. These are exactly the [binary testing inequalities](../Rati/Learning/TwoStateLimit.lean) for one-observation simulation.

In particular, independently keep each original bit with probability $a$ and mark every erasure. This can simulate $n$ outputs of $B$ exactly if and only if $a\ge \operatorname{TV}(B_0,B_1)$. The shared mass of the rows can be produced when the bit is missing. For ordered records the threshold is $qr$. At the crossing [the product lies between 0.01865390 and 0.01865392](../Rati/Condensation/ParityFrozenNumbers.lean). All $n$ gates can survive with positive probability. This is how a small average number of gates is compatible with the exact lower bound on a fixed supply.

## How much does a tolerance change?

At the crossing write $k=q_\star r_\star$. The indicator $Z$ of the second announcement has mean $r_\star/2-kt$. On $m$ independent ordered records, compute

$$
\widehat t=\frac{r_\star/2-\overline Z}{k}.
$$

Clip this number to $[0,1]$ and use it as the chance of outputting a hit. The output law depends only on the **expectation** of that clipped number. Before clipping the estimate has mean exactly $t$. Since $1/4<t<1/2$, the two tails where clipping changes it are exponentially small. A guarantee for the distribution of one artificial bit is much easier than an equally precise numerical estimate of $p$.

For the infimum $\epsilon_m$ of uniform total variation error in simulating **one gate**, [`approximate_gate` and `gate_lower`](../Rati/Condensation/ParityFrozenRecovery.lean) give, for $m\ge 1$,

$$
\frac{1}{96\cdot 6^m}\ \le\ \epsilon_m\
\le\ \frac{1500}{m}\exp(-m/12000).
$$

The upper proof [bounds the mean overshoots](../Rati/Learning/ClippedCoin.lean) directly. For the lower bound consider the simulated hit probability minus $t$. It is a polynomial of degree at most $m$. At $t=-1/96$ it must be at least $1/96$. After rescaling the observed interval to $[-1,1]$, this test point becomes $(6+1/6)/2$. The [Chebyshev extrapolation bound](../Rati/Math/ChebyshevOutside.lean) limits the growth to a factor of $6^m$. [The simulation lemma](../Rati/Learning/MixtureExtrapolation.lean) links the two. The estimates establish exponential decay. The best exponent is open here.

For a [growing sample of gates](PARITY_STREAM.md) the problem changes. The reader may check dependencies across outputs. At fixed tolerance a constant number of input records per output suffices. The [sharp rates for vanishing error](PARITY_STREAM.md#why-both-rates-suffice) use the same discrimination budget that controls decisions on independent survey data. The upper bound recovers a subtle use for the first announcement. It helps remove some of the sampling variation in the frequency of second announcements.

## A decision that separates the two records

Guess whether $p$ is above $p_\star$. Charge $|p-p_\star|$ for being wrong and zero otherwise. This is a decision about the side of the transition. Its loss is measured in probability units, separate from the cost of storing a suboptimal code.

Use $n\ge169$ gates. Say high when $1-2\overline G\ge p_\star$, where $G$ is the hit indicator. Its signed estimate of the payoff difference is unbiased and has variance $(1-p^2)/n$. The [one-sided second-moment argument](../Rati/Learning/UnbiasedThreshold.lean) bounds the regret by $1/(2\sqrt n)$ uniformly over the true noise.

Now give a competitor $m\le43n$ ordered records. Put equal prior weight on the two noises

$$
p_\pm=p_\star\pm \frac{2.01}{\sqrt n}.
$$

Both are admissible. [`Device.beats`](../Rati/Condensation/ParityFrozenTask.lean) proves that **every randomized rule** on the ordered records has average regret here at least $2.01/(4\sqrt n)$, strictly above the uniform gate bound. The pair depends on the sample size and is the same for every rule.

The proof uses triangular discrimination $\Delta(P,Q)=\sum_i(P_i-Q_i)^2/(P_i+Q_i)$, with zero for a missing cell. At symmetric noises $p_\star\pm h$ the flag discrimination is at most $2h^2/702$. [Subadditivity](../Rati/Learning/TriangularLaw.lean) gives at most $1/2$ on the entire sample, hence at least half overlap. This forces the regret. Across *any* two distinct noises the [one-observation ratio](../Rati/Condensation/ParityFrozenDistance.lean) $\Delta_{\text{gate}}/\Delta_{\text{ordered}}$ lies between 688 and 979. This ratio describes one-observation geometry. The factor 43 is a certified decision separation. Neither figure is claimed as an exact ratio of optimal sample sizes.

For a wider perspective, see [the synthesis](CONDENSATION_SYNTHESIS.md) and [the sharp bound for two actions](SLT_BALANCED_MARGIN.md). A next design problem is to minimize the storage charge subject to the desired future decision error, allowing near-optimal codes as well as exact optimizers.

```sh
lake build Rati.Condensation.ParityFrozenExchange Rati.Condensation.ParityFrozenRecovery Rati.Condensation.ParityFrozenTask Rati.Condensation.ParityFrozenCycle
lake build examples.Condensation examples.CondensationAudit
```
