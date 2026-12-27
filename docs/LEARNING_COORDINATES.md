# How many noisy coordinate samples are needed?

A hidden vector $\theta$ has one independent fair bit per index. Each draw picks a fresh index $i$ with probability $\alpha_i$, reveals $i$, then gives the result of passing $\theta_i$ through a finite channel $K$. The indices need not be uniform. The learner sees $N$ independent draws, can pool them in any way and can randomize. How well can it reconstruct the vector?

This is a general question in [Rati.Learning](../Rati/Learning.lean). Its application here is to [recovering two partitions from a sample](PARITY_SAMPLING.md). The answer explains the different prices of getting *every* bit right and getting *most* bits right.

## A product bound

Put
$$
a=\left(\sum_y\sqrt{K(y\mid0)K(y\mid1)}\right)^2,\qquad
r_i=\tfrac14(1-\alpha_i(1-a))^N.
$$
The first number is the square of the Bhattacharyya coefficient. It is zero for disjoint output laws and one for identical output laws. The second is a lower bound on the error probability of estimating bit $i$.

For any vector estimate $\widehat\theta$ and any $q_i\in[0,1]$,
$$
\mathbb E\prod_i\left(1-q_i\,\mathbf 1_{\widehat\theta_i\ne\theta_i}\right)
\ \le\ \prod_i(1-q_i r_i).
$$
The average includes the draw of the hidden vector, all observations and any private randomness in the learner. [`Coordinate.product_bound`](../Rati/Learning/Coordinate.lean) allows any finite action space and any map from actions to vector estimates. Several choices of the discounts are worth keeping.

| Discounts | Consequence |
|---|---|
| All one | Probability of an entirely correct answer at most $\prod_i(1-r_i)$ |
| One at a single specified index, zero elsewhere | Mistake probability at least $r_i$ for that bit |
| $q_i=1-\exp(-d_i)$ with $d_i\ge0$ | Upper bound on the expectation of $\exp(-\sum_i d_i\mathbf 1_{\widehat\theta_i\ne\theta_i})$ |

Summing the individual lower bounds with weights gives the expected loss bound. The last row also bounds the probability of unusually small loss. The estimates can be conservative. For example, with no observations the optimal error of any one bit is $1/2$, while the displayed lower bound is $1/4$.

## How much information survives?

Let $z=\sqrt a$ be the Bhattacharyya coefficient. For **one fair bit** observed through $T$ independent uses of $K$, write $I_T$ for the mutual information in nats. [`Coordinate.information_interval`](../Rati/Learning/CoordinateBit.lean) gives
$$
(\log 2)(1-z^T)\le I_T\le (\log 2)(1-z^{2T}).
$$
This is a bound for a fixed number of uses of one channel. The coordinate experiment above also randomizes how many observations each bit receives.

For $T>0$ the [lower bound is exact](../Rati/Learning/FiniteSample.lean) precisely when at every output $y$ at least one likelihood vanishes or both likelihoods agree. An erasure channel has exactly this property. An observed output either identifies the bit or leaves it fair. The chance that every observation leaves it fair is $z^T$.

The two estimates share a [binary entropy inequality](../Rati/Learning/BinaryEntropy.lean),
$$
4(\log 2)t(1-t)\le h(t)\le 2(\log 2)\sqrt{t(1-t)}.
$$
The upper bound sums over outputs using the geometric mean of the two joint masses. The lower bound uses posterior variance, exactly the quantity in the recovery proof below. The same inequalities [pin a pair of local marks](PARITY_BINARY.md) in the condensation problem and bound their prediction margins.

## The same uncertainty as a decision loss

When $u,v$ are in $[0,1]$, interpret them as probabilities that a signal stays silent on bit zero and bit one, revealing the bit otherwise. The quantity $uv/(u+v)$ below is then the [exact worst decision loss](LEARNING_COMPARISON.md#one-binary-question) against perfect information. A prior that makes the bit fair after silence witnesses it. This also measures the value of a [reply in the parity problem](PARITY_REPLIES.md).

## Why the factors multiply

For a single bit, let $u,v$ be its two current nonnegative likelihood weights, including the prior. The mass discounted for a wrong guess is at most
$$
V_q(u,v)=u+v-q\,\frac{uv}{u+v}.
$$
The fraction is zero when both weights vanish. It is at most $\min(u,v)$ and equals the posterior variance of the bit times the total mass. After observing $y$, replace the weights by $u_y=u K(y\mid0)$ and $v_y=v K(y\mid1)$. Cauchy–Schwarz gives
$$
\sum_y\frac{u_yv_y}{u_y+v_y}
\ \ge\ \frac{(\sum_y\sqrt{u_yv_y})^2}{u+v}
= a\,\frac{uv}{u+v}.
$$
Thus the sum of the new bounds over $y$ is at most $V_{qa}(u,v)$. [CoordinateBit](../Rati/Learning/CoordinateBit.lean) includes zero-probability outcomes.

For the vector write $x_i=V_{q_i}(u_i,v_i)$ and $d_i=V_{q_i a}(u_i,v_i)-x_i\ge0$. An observation changes only the selected factor. The average of the resulting bounds is at most
$$
\prod_i x_i+\sum_i\alpha_i d_i\prod_{j\ne i}x_j
\ \le\ \prod_i(x_i+\alpha_i d_i).
$$
[CoordinateProduct](../Rati/Learning/CoordinateProduct.lean) proves this inequality by keeping the constant and linear terms. It accounts for the dependence between the numbers of visits to different indices. Iterating the inequality [for exactly $N$ draws](../Rati/Learning/CoordinateIteration.lean) replaces $q_i$ by $q_i(1-\alpha_i(1-a))^N$. At the uniform prior $u_i=v_i=1/2$ the product gives the result.

## From conventions to parity

In [the indexed experiment](../Rati/Condensation/ParityIndexed.lean), the first report is $(i,l)$ and the second is a bit $r$ with a fixed extra name. Conditional on $i$,
$$
\Pr(l,r\mid i)=
\begin{cases}
(1-p)/2 & l\oplus\theta_i=r,\\
p/2 & l\oplus\theta_i\ne r.
\end{cases}
$$
The true local bits are $l\oplus\theta_i$ and $r$. The index carries only private detail. Each choice of the convention vector $\theta$ is a genuine noisy parity experiment. With $\rho=1-2p$ the channel above has $a=4p(1-p)=1-\rho^2$, so $r_i=(1-\alpha_i\rho^2)^N/4$.

Let $f(i,l)$ and $g(r)$ be the estimated bits. On either displayed value $l$, form $\widehat\theta_i^{(l)}=f(i,l)\oplus g(l)$. A common reversal of the two assignments cancels. Exact recovery of the partitions recovers $\theta$. Moreover the average of the two weighted error rates of $\widehat\theta^{(0)}$ and $\widehat\theta^{(1)}$, with weights $\alpha_i$, is at most the sum $s$ of the two true bit error probabilities after the best common reversal. [ParityConvention](../Rati/Condensation/ParityConvention.lean) proves both statements.

The resulting [lower bounds](../Rati/Condensation/ParityLowerRisk.lean) allow the estimator to know the noise, index frequencies and form of the experiment. They average over uniform conventions, hence apply to worst-case performance too. The right reader uses two occupied names. For a common alphabet of size $2D$, that leaves $2D-2$ names unused on the right.

### Every label correct

Take $D\ge2$ equally likely indices. For failure probability at most $0<\delta\le1/2$, [ParitySampleCost](../Rati/Condensation/ParitySampleCost.lean) gives
$$
\underbrace{\tfrac D2\log\frac{D}{8\delta}}_{\text{necessary}}\ \le\ N\rho^2,\qquad
N\rho^2\ \ge\ \underbrace{512D\log\frac{40D}{\delta}}_{\text{sufficient}}.
$$
The necessary inequality holds even for average success. The sufficient inequality applies to every maximizing covariance fit at every convention. The first bound can be vacuous for small $D$ and large $\delta$. The order matches, while the constants differ substantially.

### Most labels correct

With $D\ge1$ rare indices and one frequent index, give each rare one mass $1/[2(D+N\rho^2)]$. Let $v=D/(D+N\rho^2)$. [`Indexed.difficult`](../Rati/Condensation/ParityRareIndex.lean) shows that for any estimator
$$
\mathbb E[s]\ge v/16,\qquad \Pr(s\le v/64)\le e^{-D/32}.
$$
The hard law can depend on sample size. On a fixed finite alphabet with fixed positive marginal masses the chance of any mistake can instead fall exponentially.

There is also a confidence cost when the alphabet is small. For every $0<t\le1/4$, assign one of just two indices probability $2t$. [`Indexed.high_confidence`](../Rati/Condensation/ParityErrorTail.lean) gives
$$
\Pr(s\ge t)\ \ge\ \tfrac14\exp(-4N\rho^2 t).
$$
Together these bounds account for the alphabet size and the logarithm of inverse failure probability in the [upper bound](PARITY_SAMPLING.md#learning-the-two-partitions). They address statistical accuracy. They do not give a lower bound on computation time.
