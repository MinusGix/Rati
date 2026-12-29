# What changes at the third label?

Consider a sensor with two possible inputs. On false it prints a label with law $P$, on true with law $Q$. A printed label certifies **true** if it is impossible on false. We want to estimate the probability of getting such proof on a true input,

$$
C=\sum_{i:P_i=0} Q_i .
$$

This is one of the two quantities that set the [price of a fresh sample](LEARNING_BINARY_RECOVERY.md) for biases between zero and one half. We have $m$ examples with known false inputs and $n>0$ with known true inputs. All examples are independent. The sensor has $k\ge2$ possible labels. Each positive $P_i$ is at least a known $d$ with $0<d\le1/2$. The true row $Q$ is unrestricted.

Take $d=1/2$ and 100 true examples. On two labels, [nine false examples](LEARNING_CERTIFICATE_CALIBRATION.md) suffice to achieve the same worst-case mean squared error as knowing $P$ exactly, namely $1/484$. Allow three labels. Now **no finite number** of false examples suffices. This compares the difficulty of calibrating two classes of sensors. It gives no reason to discard a reading on a given sensor.

## The same data can force opposite answers

Suppose the false examples all read $x$ and the true examples all read $y$. Consider these two families of sensors, with $0\le t\le1$.

| False row | True row | Certificate probability | What would all $y$ mean? |
|---|---|---:|---|
| Always $x$ | $x$ or $y$, with probability $t$ of $y$ | $t$ | Every true example certified |
| $x$ or $y$, with probability $d$ of $y$ | $y$ or $z$, with probability $t$ of $z$ | $t$ | No true example certified |

For each family the true examples are coin tosses of bias $t$. The false sample gives no information about $t$. In both families it can be all $x$.

Knowing the false row gives the [optimal coin error](LEARNING_CERTIFICATE_CALIBRATION.md#if-the-false-input-law-is-known) $R_+=1/[4(1+\sqrt n)^2]$. To equal it at **every** bias, any estimate averaged over the false examples must be the unique optimal coin rule. That rule already spends the entire error allowance at every bias. Variation on the all-$x$ false sample would cost extra. Hence the answer on our data is forced to be $1-\beta$ in the first family and $\beta$ in the second, with $\beta=1/[2(1+\sqrt n)]$.

[This contradiction](../Rati/Learning/CertificateStrict.lean) rules out the guarantee. To obtain a strict gap even for the infimum, [clip every answer](../Rati/Learning/CertificateAttain.lean) to $[0,1]$. There are finitely many data words, and for each fixed sensor the risk is continuous in these answers. Compactness then gives a rule attaining the optimum. Thus the best worst-case error $R_k$ satisfies $R_k>R_+$ for all $k\ge3$, $n>0$ and finite $m$.

## A formula that works even as the alphabet grows

Put $q=(1-d)^m$, the largest probability of missing one possible false label, and $s=nq$. Let $D$ be the fraction of true examples whose label never appeared on false. Here are guarantees $U$ for estimating $C$.

| When | Estimate | Worst-case error at most $U$ |
|---|---|---:|
| $s\ge 1/2$, any $k$ | $D/(1+\sqrt q)$ | $q/(1+\sqrt q)^2$ |
| $s<1/2$, two labels | $D$ | $\max\{q,1/(4n)\}$ |
| $s<1/2$, three or more labels | $D$ | $1/[4n(1-s)]$ |

The first line is [exactly optimal](../Rati/Learning/CertificatePlateau.lean). In the other two lines the optimum can be smaller. [The finite bounds and uniform limit](../Rati/Learning/CertificateUniform.lean) give

$$
\frac{U}{(1+1/\sqrt n)^2(1+8/\sqrt n)}
\ \le\ R_k\ \le\ U,\qquad
\frac{R_k}{U}\longrightarrow 1.
$$

Only $n$ has to tend to infinity. The number of false examples, probability floor and even the label set may change each time. For two labels the factor $1+8/\sqrt n$ can be omitted. An exact finite formula for every design is open.

**How large is the effect?** Compare the two guarantees at the same $d,m,n$. The larger is at most $4/3$ times the smaller. At $s=1/4$ the ratio is exactly $4/3$. Set $d=1/2$, $m=j+2$ and $n=2^j$. The [ratio of the actual minimax errors](../Rati/Learning/CertificateContrast.lean) on three and two labels tends to $4/3$. This is a sharp statement about the leading errors. A finite experiment can have a different ratio.

## Why two errors can add

In the case $s<1/2$ there is at least one false example. With two labels, either both are possible on false and $C=0$, or one is possible and the first false example already exhibits it. The error from missing a possible label and the error from estimating a coin bias have [different worst cases](../Rati/Learning/CertificateTwo.lean).

With three labels, examine the second sensor in the first table. When all the false examples are $x$, every true example looks conclusive. Once even one false example reads $y$, the fraction of $z$ measures $t$ because the true row never produces $x$. The risk of $D$ on this family is

$$
(1-q)\frac{t(1-t)}{n}+q(1-t)^2 .
$$

Both costs occur on one sensor. On **any** sensor with $C=t$, condition on the false sample and write $Z$ for the true probability of a label absent from that sample. We have $t\le Z\le1$ almost surely and $\mathbb E(Z-t)\le q(1-t)$. The conditional error of $D$ is $(Z-t)^2+Z(1-Z)/n$. A [linear upper bound in $Z$](../Rati/Learning/CertificateProfile.lean) gives

$$
n\,\mathbb E(D-t)^2\le t(1-t)+s(1-t)^2.
$$

For $s<1/2$ the right side peaks at $u=(1-2s)/(2(1-s))$ and its value there is $1/[4(1-s)]$.

### Why a more elaborate rule cannot avoid the sum

Keep the true row on $y,z$ and compare the second sensor to one that always prints $x$ on false. The latter has $C=1$. On the shared all-$x$ sample, a successful rule has to answer near one. Average its output over the second sensor's false examples to obtain an estimate $g$ from the true examples alone. The [variance on the shared sample](../Rati/Learning/CertificateAtom.lean) gives, for any achievable uniform error $r$,

$$
\mathrm{MSE}_t(g)+q(1-t)^2\le r+4q\sqrt r
$$

[simultaneously at every $t$](../Rati/Learning/CertificateThird.lean). The ordinary coin lower bound might put the error at the wrong $t$. Use a tangent instead. The [Rolle argument](../Rati/Learning/CoinTangent.lean) with extra counts $\sqrt n\,u$ and $\sqrt n(1-u)$ gives some $t$ with

$$
(1+\sqrt n)^2\,\mathrm{MSE}_t(g)\ge u^2+(1-2u)t.
$$

Adding $s(1-t)^2$ to this tangent gives exactly $1/[4(1-s)]+s(t-u)^2$. Wherever the hard bias falls, it pays at least the peak. [Controlling the remaining factors](../Rati/Learning/CertificateRich.lean) gives the stated finite guarantee.

See the [worked examples](../examples/Condensation.lean) and the [broader overview](CONDENSATION_SYNTHESIS.md).

```sh
lake build Rati.Learning.CertificateContrast Rati.Learning.CertificateStrict
lake build examples.Condensation examples.CondensationAudit
```
