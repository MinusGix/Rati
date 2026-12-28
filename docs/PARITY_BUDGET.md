# Three bits per budget query

At any fixed flip probability $0<p<1/2$, one number suffices to compute the [unrestricted noisy-parity minimum](PARITY_SOLUTION.md). Start with the old cost $b$, the better of the agreement gate and silence. Give **each** singleton this budget, then ask how much joint cost remains. If it falls below $b$, the difference measures how much independent private masks can save.

**One query and a final choice of marks capture at least three quarters of the best possible saving.** Each extra query cuts the uncertainty in the minimum at least eightfold. Every upper endpoint is achievable with binary masks. The noise stays fixed throughout. For finding the threshold itself, see the [simultaneous update for the peak](PARITY_PEAK.md#one-evaluation-per-decimal-place).

The [finite mask search](PARITY_SEARCH.md) implements a complementary approach. Give it the noise and a mask size $N$. It works entirely in rational arithmetic and returns a code with a guaranteed loss of at most $1/N$ nats.

## One number returned

Use binary entropy $h$ in nats and put

$$I=\log 2-h(p),\qquad b=\min\{h(p)/2,I\},\qquad \kappa=\min\{1/3,1.3I\}.$$

A query at $0\le t\le b$ uses the [same inverse twice](PARITY_PINNING.md#one-inverse-used-twice) to choose the first and second marks $q,r$. Announce the first marked reader whose bit is positive, or announce neither. The three possible announcements have law

$$\pi_p(t)=\left(q/2,\ (1-(1-p)q)r/2,\ 1-q/2-(1-(1-p)q)r/2\right).$$

Both singleton costs are $t$. Return the joint cost capped at the old minimum.

$$\boxed{T(t)=\min\{b,I+2t-H_3(\pi_p(t))\},\qquad V=T(V).}$$

The fixed point is unique. It equals the minimum over all finite independent mask laws, all finite extensions and all decodable records. At and below the [crossing](PARITY_THRESHOLD.md), $T$ is constant at $b$. Above it, the fixed point is where all three costs agree. There is no need to know the crossing numerically to run this calculation.

The useful quantitative fact is that **the capped joint cost falls slowly**. For $0\le t\le u\le b$,

$$0\le T(t)-T(u)\le \kappa(u-t).$$

For a simple sequence start at $t_0=b$ and iterate

$$t_{k+1}=\frac{t_k+6T(t_k)}7,\qquad |t_k-V|\le 7^{-k}(b-V).$$

Indeed the update turns the slope interval $[-1/3,0]$ into $[-1/7,1/7]$. More generally a weight $\kappa/(2+\kappa)$ on $t$ minimizes the largest absolute value of the two extreme slopes. These iterates can lie on either side of the solution. The interval version below keeps an achievable upper bound.

## An achievable upper bound at every round

First evaluate $T(b)$. Put $g=b-T(b)$ and initialize

$$[L_0,U_0]=\left[T(b),\ b-\frac{g}{1+\kappa}\right].$$

The first gap vanishes exactly when masks cannot help. Indeed, $T(V)=V$ and $0\le V-T(b)\le\kappa(b-V)$ give

$$b-V\le g\le(1+\kappa)(b-V).$$

For each subsequent query use the midpoint $m=(L_k+U_k)/2$. Clip the reply to the current interval, then go partway back towards $m$.

$$
\begin{aligned}
y&=\max\{L_k,\min\{U_k,T(m)\}\},\\
z&=y+\frac{\kappa}{1+\kappa}(m-y),\\
[L_{k+1},U_{k+1}]&=[\min\{y,z\},\max\{y,z\}].
\end{aligned}
$$

Why keep just this part? If $m\ge V$, the reply is at or below $V$. Clipping can only move it closer. Thus $0\le V-y\le\kappa(m-V)$ and $y\le V\le z$. The inequalities reverse when $m\le V$. Since $y$ is at most half the old width from $m$, the new width is at most $\kappa/(2+2\kappa)\le 1/8$ times the old one.

The midpoint is optimal **given only the enclosing interval and the slope bounds**. Query anywhere and let the reply be the farther endpoint. The constant function through the reply and the line of slope $-\kappa$ through it agree at the query. Their fixed points are separated by $\kappa/(1+\kappa)$ times the distance to that endpoint. This forces at least the midpoint's worst-case uncertainty. The argument makes no claim that these functions occur as entropy curves, or that $1/3$ is the least possible slope bound for noisy parity.

**To realize $U_k$**, use the old construction if $U_k=b$. Otherwise fill both marks at budget $U_k$. The joint cost is at most $V$ and both singleton costs are exactly $U_k$. Take independent binary masks with these biases, keep the private reports intact and use the priority announcement. This last filling uses two more scalar inversions.

The initial width is $\kappa(b-U_0)$. Nesting gives $U_k-V\le 8^{-k}\kappa(b-U_k)$, hence

$$\boxed{b-U_k\ \ge\ \frac{b-V}{1+\kappa\,8^{-k}}\ \ge\ \frac{3\cdot8^k}{1+3\cdot8^k}(b-V).}$$

The first three guaranteed shares are $3/4$, $24/25$ and $192/193$. Even with no midpoint queries, the noise-dependent bound $1/(1+\kappa)$ tends to one as $p$ approaches $1/2$. The laws depend on $p$. A [fixed finite pair](PARITY_HIGH_NOISE.md) eventually stops helping near independence.

## Rounded marks

The same argument gives a useful check **without evaluating either inverse**. Take a pair of proposed marks with singleton costs $A,B$ and joint cost $J$, all in $[0,b]$. Set $D=\min(A,B,J)$ and $C=\max(A,B,J)$. Then

$$\boxed{\frac{3J+D}{4}\le V\le\frac{3J+C}{4}.}$$

This interval is a quarter of the width of the [ordinary trial interval](PARITY_PINNING.md#two-bounds-from-one-trial). Its upper end estimates the minimum. The actual trial costs $C$, which can be larger. To verify that these particular masks capture a fraction $f\ge0$ of the available saving, check

$$f\left(b-\frac{3J+D}{4}\right)\le b-C.$$

For an interval update, suppose both singleton costs fall between budgets $t$ and $u$ in the current interval. The filled pairs at those budgets bound both marks from below and above. Thus $T(u)\le\min(b,J)\le T(t)$. Clip $\min(b,J)$ to the current interval to get $y$. Keep

$$\left[\frac{3y+\min(t,y)}4,\ \frac{3y+\max(u,y)}4\right].$$

This always shrinks the interval at least fourfold. If $t,u$ are within $\varepsilon$ of its midpoint, the width falls from $W$ to at most $W/8+\varepsilon/4$. The bounds concern the true costs of the rounded marks. Use outward entropy bounds to check the comparisons.

### Example at 20 percent noise

At $p=1/5$ the old score is about $0.192745$ nats and the optimum is about $0.174127$ nats. After $k$ midpoint queries the [example script](../examples/parity_pinning.py) fills the upper budget and rounds each mark to $4+k$ decimal places. Each row uses independent binary masks with the displayed probabilities **exactly**.

| $k$ | First mark | Second mark | Cost at most (nats) | Share of the best saving at least |
|---:|---:|---:|---:|---:|
| 0 | 0.0907 | 0.0997 | 0.175461 | 91% |
| 1 | 0.08986 | 0.09874 | 0.174267 | 99.1% |
| 2 | 0.089764 | 0.098625 | 0.1741301 | 99.97% |
| 3 | 0.0897619 | 0.0986225 | 0.17412704 | 99.998% |
| 4 | 0.08976172 | 0.09862229 | 0.174126785 | 99.9999% |

Lean verifies all five cost and saving guarantees directly on the rational inputs. The script uses floating point to propose the marks, then checks them independently with rational log bounds on the full finite tables. The accuracy of floating point and the choice of how many digits to keep are outside the proof.

## What Lean proves

The results live in `Rati.Condensation.NoisyParity.Masks.Priority.Budget`.

* [ParityReturnBounds](../Rati/Condensation/ParityReturnBounds.lean) bounds the total change in the two marks by $2.14$ times the budget change on the priority branch. The range $b\le\log(2)/3$ bounds the marks by $0.138$ and $0.162$. Lower bounds on the two singleton slopes also account for the first flag preempting the second.
* [ParityReturnStep](../Rati/Condensation/ParityReturnStep.lean) bounds the fall in joint cost by $0.606 I$ times the total mark change, using [joint variation](../Rati/Condensation/ParityJointVariation.lean). Since $0.606\cdot2.14<1.3$ and $I\le0.256$ on this branch, `drop` follows. On the other branch the cap makes the feedback constant.
* [ParityReturn](../Rati/Condensation/ParityReturn.lean) connects this feedback to the unrestricted optimum in `optimum_iff`, `error` and `limit`. It proves the first saving guarantee and constructs the binary laws in `filled_binary`.
* [ParityReturnInterval](../Rati/Condensation/ParityReturnInterval.lean) proves the midpoint bound and its precise optimality in `Segment.best_center`. [ParityReturnSearch](../Rati/Condensation/ParityReturnSearch.lean) proves nesting, `eight`, `upper_binary`, `retained`, `search_limit` and `retained_limit`.
* [ParityReturnTrial](../Rati/Condensation/ParityReturnTrial.lean) proves the rounded bounds in `refined`, `trial` and `quarter_error`. [ParityReturnCertificate](../Rati/Condensation/ParityReturnCertificate.lean) proves `Capture.binary` for any passing check and `Capture.offers_spec` for the table.

Run the [Lean examples](../examples/Condensation.lean) and the separate calculation with

```sh
lake build Rati.Condensation.ParityReturnCertificate examples.CondensationAudit
python3 -B examples/parity_pinning.py
```
