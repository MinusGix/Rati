# How much can one more action change a posterior?

A striking feature of [repeated reversals](SLT_ENDPOINTS.md) is
that the reward estimate can travel back and forth across a whole
interval, even though a single observation eventually moves it by
very little. The small-step result holds for **every action history**.
It requires no probability law for how the data were generated.

## A bound for an arbitrary record

Use a finite nonzero prior on parameters $w$. The scalar signal
$f(w)$ has support $[-R,R]$, where $0\le R\le1$. For a finite
record of signs $a_i$ and multipliers $|d_i|\le1$ the learner uses

$$
 L(v)=\prod_i\frac{\exp(a_i d_i v)}{2\cosh(d_i v)},\qquad
 B=\sum_i d_i^2.
$$

Let $z$ maximize $L$ on the signal interval. For each $r>0$ choose
$m>0$ so that every window $[v-r,v+r]$ centered in that interval
has prior probability at least $m$. A finite cover guarantees such a
floor even for a singular prior. Then

$$
 \mathbb E[\,|f(w)-z|\mid a\,]
 \le 4r + \frac{2}{m}\exp(-\kappa r^2 B),
 \qquad \kappa=\frac{1}{2\cosh^2(1)}.
$$

The bound is uniform in the record. Fix a small window first and let
$B$ grow. Then shrink the window. The posterior tracks the empirical
fit even if that fit keeps moving. The dependence on $m$ matters.
Very thin tails can make a given accuracy expensive.

To see why, take a candidate $v$ more than $4r$ from $z$. Every
point $s$ in the radius-$r$ window around $(v+z)/2$ lies between
$v$ and $z$ and satisfies $|s-v|\ge r$. The score at $s$ points
toward the optimum. The lower curvature bound gives

$$
 L(v)\le e^{-\kappa r^2B}L(s).
$$

Integrate this comparison over the window. The prior probability
floor bounds each far candidate's likelihood relative to the
evidence. Near candidates contribute at most $4r$ to the mean error.

## One further action

Let $P_n$ be the current posterior and $G$ any measurable payoff
with $|G|\le1$. Set $c=1/(1+e^2)$. For either next action and any
reference signal $s\in[-1,1]$,

$$
 |P_{n+1}G-P_nG|
 \le \frac{|d_n|}{c}\,P_n|f-s|.
$$

The action probability is at least $c$ and changes by at most
$|d_n|\,|f-s|/2$ between the two signals. Replacing it by its value
at $s$ rescales the evidence by a constant and leaves the posterior
unchanged. The integrated likelihood error controls both numerator
and denominator in the update.

For predictable probes, if $\sum_i d_i^2=\infty$ on this path,
take $s=z_n$ and apply tracking. Otherwise $d_n\to0$, so take
$s=0$. Either way the bound goes to zero uniformly over payoffs.
This implies vanishing total variation distance between consecutive
posteriors. It places no bound on how far the posterior can travel
over a long block.

## Where is the fit?

When the score at $u\in[-1,1]$ is small relative to $B$, the fit
is close to $p=\max(-R,\min(R,u))$. In fact,

$$
 2\kappa B\,|z-p|\le |(\log L)'(u)|.
$$

Thus the product $xy$ in the [latent discount model](SLT_VANISHING.md)
can be learned to the best feasible accuracy even when the reward
$x$ has several posterior limits. The uniform amplitude gives full
signal support as soon as one supported reward has magnitude $R$.
[Prior tail balance](SLT_TAIL_BALANCE.md) explains which reward
reports can continue to move.

## Lean results

| Result | Source |
| --- | --- |
| Constrained fit and likelihood separation | [SignalFit](../RatiSLT/SignalFit.lean) |
| Common mass floor for all windows | [SignalWindows](../RatiSLT/SignalWindows.lean) |
| Finite bound and tracking over arbitrary rows | [SignalTracking](../RatiSLT/SignalTracking.lean) |
| One-action inequality | [PosteriorUpdate](../RatiSLT/PosteriorUpdate.lean) |
| Uniform vanishing updates on every adaptive history | [AdaptiveSteps](../RatiSLT/AdaptiveSteps.lean) |
| Feasible product interval and projection | [JointSupport](../RatiSLT/JointSupport.lean), [ProjectedSignal](../RatiSLT/ProjectedSignal.lean) |
| Consequences for reward reports | [PosteriorSteps](../RatiSLT/PosteriorSteps.lean) |
