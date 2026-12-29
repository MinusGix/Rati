# Which moments survive vanishing mismatch?

Suppose $N$ people independently draw signals $x\in[-1,1]$ from
a population $\mu$. Each supplies $m$ actions from that same signal.
All actions in this batch have the same small, known mismatch $d>0$.
Conditional on a person's signal the actions are independent signs with

$$
     \Pr(a\mid x)=\frac{\exp(a d x)}{2\cosh(d x)}.
$$

In the [discount example](SLT_VANISHING.md) the signal is the reward
coefficient for known mismatch. With an additional unknown amplitude
the signal is their product. Each stage uses a fresh panel. An
estimator only sees that stage's records. This differs from
[retaining the early actions](SLT_PANELS.md) of each person.

## Accuracy of a population moment

Write $B=m d^2$ for the Fisher information of one person's record at
signal zero, and $M_k=\int x^k\,d\mu(x)$. With $1\le k\le m$ and
$N>0$, [BatchRate](../RatiSLT/BatchRate.lean) constructs a table
of scores to average across people. Its mean squared error satisfies

$$
 \mathbb E_\mu(\widehat M_k-M_k)^2
   \le \frac{(1+2k)^k}{N\min(1,B)^k}+k^2d^4.
$$

This holds simultaneously for all population laws. In a sequence of
designs with $d\to0$ and eventually at least $k$ actions per person,
[BatchEstimation](../RatiSLT/BatchEstimation.lean) proves uniform
consistency in probability when $N\min(1,B)^k\to\infty$. The exact
constant in the bound is conservative. Even when $B$ is very large,
the estimator still has only $N$ people from which to estimate $\mu$.

## Constructing the score

Split a person's actions into $k$ disjoint blocks of size
$s=\lfloor m/k\rfloor$. Ignore the leftover actions. For each block
average the signed actions divided by $d$. Multiply these $k$ averages.
Use the same procedure for every person, then average the products.

* The [independent block calculation](../Rati/Learning/SampleBlocks.lean)
  gives conditional expectation $(\tanh(dx)/d)^k$. Reusing one noisy
  average $k$ times would introduce extra terms from repeated indices.
* [BatchMoments](../RatiSLT/BatchMoments.lean) bounds the difference
  from $x^k$ by $k d^2$, uniformly even at zero. It also bounds the
  conditional second moment by $(1+1/(s d^2))^k$.
* The [sample variance calculation](../Rati/Learning/SampleVariance.lean)
  gives the displayed panel bound using $m\le 2 k s$.

This estimate uses second moments of the table. A bound based only
on its [full score range](SLT_PANEL_MEANS.md) would miss the benefit
of averaging within a person.

Run `lake build RatiSLT.BatchEstimation` or `bash tools/check_slt.sh`
for the combined axiom audit.
