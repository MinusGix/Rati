# What can ten labels save?

A laboratory tests which of two states is true. Its instrument has a million possible readings. The lab wants to send just **one of ten labels** before knowing the recipient's prior or what they will be paid to do. The lab knows the two rows of the instrument's probability table.

For **every** such instrument a deterministic record loses at most **0.923 percentage points** on any decision with rewards in $[0,1]$. With an independent uniform three-way draw the guarantee improves to **0.647 points**. With one coin whose bias can depend on the reading it improves to **0.5 points**. Each bound below is sharp. In each case an instrument with just **eleven** readings suffices for the lower bound.

## The exact guarantee

Let $K$ be the instrument and $G$ the encoder. The recipient sees the label alone. Write

$$
D(K,G)=\delta(G\circ K,K).
$$

This is the least worst-state total variation error when simulating the original observation from the label. By the [finite comparison theorem](LEARNING_COMPARISON.md) it is also the largest loss of optimal expected payoff over all priors and bounded finite decisions. A decoder may always randomize. The restriction in the next table is on the **encoder**.

For $m\ge 1$ labels, put

$$
L_m(r)=\frac{r}{(m-1+\sqrt{2r})^2},\qquad \frac12\le r\le1.
$$

| What the encoder may do | Smallest uniform upper bound on $D$ |
|---|---:|
| Save one deterministic function of the reading | $L_m(1)$ |
| For each reading choose some preferred label with probability at least $r$ | $L_m(r)$ |
| Use at most $h(r)$ nats of entropy in the label distribution at **each** reading | $L_m(r)$ |
| Use one independent uniform draw with an odd number $n$ of possible results | $L_m((n+1)/(2n))$ |
| Any randomized encoding | $L_m(1/2)=1/(2m^2)$ |

Here $h(r)=-r\log r-(1-r)\log(1-r)$. The middle two restrictions on the rows need different proofs. They give the same minimax value. The uniform draw is a separate resource fixed before seeing the instrument. For **even** $n$ the displayed expression for that row is still an upper bound. The central gap used in the lower bound is absent.

The quantifiers matter. For every instrument the lab may design its own encoder. That one encoder must serve every recipient. The lower bound uses one instrument for each $(m,r)$ and allows the best encoder for that instrument. We count possible labels in a single report. The entropy of the complete shared and private files in [two-reader condensation](CONDENSATION_SYNTHESIS.md) measures a different cost.

## How the lab does it

Give a reading $y$ weight $w_y=K(y\mid0)+K(y\mid1)$ and location $x_y=K(y\mid1)/w_y$. Ignore zero weights. Under a uniform prior $x_y$ is the posterior probability of state 1. Define

$$
P(x)=x+\frac12\sum_{x_y<x}w_y.
$$

Each distinct posterior occupies an interval starting at $P(x)$ and as wide as its probability under the uniform prior. The entire scale runs from 0 to 2. If every reading is concentrated at one posterior the interval has width 1. This extra room for the probability of a reading is why a grid in posterior probability alone misses the sharp rate.

1. Set $s=1/(m-1+\sqrt{2r})$. The $m-1$ report boundaries are at $(\sqrt{2r}+1+2j)s$ for $j=0,\ldots,m-2$. Include the two constant decisions at 0 and 2.
2. Select a boundary closest to the midpoint of the reading's interval. The [implementation](../Rati/Learning/TwoStateMesh.lean) also allows an extra index at the right where the two candidate labels both equal the last label. For a single label just use it.
3. Let $p$ be the fraction of the interval to the left of the selected boundary. Send the label on the left with probability $q$ and the label on the right otherwise. Choose an available $q$ satisfying

$$
q\le2rp,\qquad 1-q\le2r(1-p).
$$

Unrestricted randomization can use $q=p$. For a preferred label, round a probability in $(1-r,r)$ to the nearer endpoint. For $r=1$ this gives a deterministic choice. A uniform $n$-way draw implements $q=\min(n,\lfloor(n+1)p\rfloor)/n$.

Why can each reading use **just two adjacent labels**? At prior $t$ on state 0, the optimal full-data guess chooses state 0 when $x_y<t$. A reader uses the boundary closest to $P(t)$ among the interior tests when $P(t)$ is in their covered range. At readings assigned to a different boundary both possible labels already give an optimal guess. Only the retained split incurs a rounding cost. The [proof](../Rati/Learning/TwoStateRecord.lean) includes ties and atoms that span several grid intervals.

## One inequality controls all priors

The gain from an optimal guess over always answering state 1 is

$$
C(t)=\sum_y w_y(t-x_y)_+ .
$$

At position $u$, take the fraction $p_y$ of every interval to the left of $u$. This is a threshold decision with possible randomization at a tie. It is optimal at $v=u-\tfrac12\sum_y w_y p_y$. For $A$ the difference of the selected weights at $t$ and $v$, the [tangent inequality](../Rati/Learning/TwoStateTangent.lean) gives

$$
C(t)-\sum_y w_y(t-x_y)p_y
\ \le\ (t-v)A
\ \le\ \tfrac12\big(P(t)-u\big)^2.
$$

The second inequality is a completed square since $P(t)-u=t-v+A/2$. Within distance $\sqrt{2r}\,s$ of an endpoint use the corresponding constant decision. Else an interior boundary is within $s$. Rounding multiplies the latter regret by at most $2r$. Both bounds equal $rs^2$. [Two-state comparison](../Rati/Learning/TwoStateCrossover.lean) makes this a guarantee for **all** decisions at once.

## Why no instrument-independent improvement is possible

The [extremal instrument](../Rati/Learning/TwoStateExtremal.lean) puts weight $\sqrt{2r}\,s$ at each endpoint and weight $2s$ at each of the $m-1$ interior locations $(j+(1+\sqrt{2r})/2)s$. These are weights summing to 2. The two probability rows are $w_y(1-x_y)$ and $w_y x_y$.

Try to beat $rs^2$ at the $m$ priors $t_i=(i+\sqrt{2r}/2)s$ for $0\le i<m$. The label sets on which it is optimal to guess state 0 are nested as $i$ increases.

* The first set must be nonempty and the last must omit a label. The endpoint readings force this.
* If two consecutive sets coincide, consider the interior reading between their priors. Write $q$ for its probability of sending a label in that set. At the first prior this reading alone contributes $qs^2$ of regret. At the next it contributes $(1-q)s^2$. Beating the bound at both requires $1-r<q<r$.
* For $r=1/2$ the interval is empty. If some label has probability at least $r$, every event either contains it or has probability at most $1-r$. If the row entropy is bounded by $h(r)$, the entropy of any event indicator is also bounded by $h(r)$, ruling out the same interval. With an odd uniform source the two grid points around $1/2$ leave exactly this gap.

The sets must therefore increase strictly at every step. That would require $m$ nonempty proper nested sets of $m$ labels. The [counting argument](../Rati/Learning/TwoStateObstruction.lean) only needs the single intervening reading at each step.

## Scope and checks

The exact results are [`deterministic_iff`, `randomized_iff` and `preferred_iff`](../Rati/Learning/TwoStateMinimax.lean), [`entropy_iff`](../Rati/Learning/TwoStateCoinEntropy.lean), and [`uniform_bound` and `odd_iff`](../Rati/Learning/TwoStateUniformSeed.lean). [`seeded_iff`](../Rati/Learning/TwoStateSeed.lean) gives a sufficient matching criterion for any finite seed law in terms of its event probabilities, a useful connection with [private masks](PARITY_COMMON_MASK.md). Run `lake build Rati.Learning.TwoStateCoinEntropy Rati.Learning.TwoStateUniformSeed examples.Condensation`.

This is one way of quantizing a statistical experiment. [Raginsky](https://maxim.ece.illinois.edu/pubs/raginsky_ISIT11.pdf) relates channel comparison to Blackwell and Le Cam. [Kurkoski and Yagi](https://arxiv.org/abs/1107.5637) optimize mutual information for binary inputs. [Kartowsky and Tal](https://arxiv.org/abs/1703.04923) give power-law bounds for information lost by merging outputs. The objective here takes the worst decision loss across priors. The [quadratic forecast objective](LEARNING_FORECAST_MEMORY.md) also leads to a different optimization, where a deterministic encoder always attains the minimum.
