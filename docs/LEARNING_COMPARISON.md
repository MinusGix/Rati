# How much does an observation buy?

A learner sees an observation, then chooses an action. Can a smaller signal support all the same decisions? If one can sometimes do better with the original, what is the largest possible improvement?

Take finite nonempty state, observation and action spaces. A channel $K$ gives an observation $y$ with probability $K(y\mid x)$ in state $x$. A prior $\pi$ and rewards $0\le u(x,a)\le1$ define the optimal expected value
$$
V(K,\pi,u)=\sum_y\max_a\sum_x \pi(x)K(y\mid x)u(x,a).
$$
[Optimizing separately at each observation](../Rati/Learning/Payoff.lean) avoids division by zero on impossible signals. A deterministic rule attains this value. A randomized rule can be useful when several constraints have to hold at once.

## Simulation is the worst decision loss

Let $K$ be the available signal and $L$ the desired one. A simulator $G$ reads the output of $K$ and randomly generates an output in the alphabet of $L$. Set $\mathrm{TV}(p,q)=\tfrac12\sum_i|p_i-q_i|$. The **directed deficiency** is
$$
\delta(K,L)
=\min_G\max_x\mathrm{TV}\big((G\circ K)_x,L_x\big)
=\max_{\pi,u}\big[V(L,\pi,u)-V(K,\pi,u)\big].
$$

The direction matters. A perfect signal can simulate a constant one for free. In the reverse direction a binary state can cost $1/2$, witnessed by guessing a fair bit.

This is the finite randomization criterion of [Le Cam](https://doi.org/10.1214/aoms/1177700372). At zero it gives [Blackwell's comparison of experiments](https://doi.org/10.1214/aoms/1177729032). [`best_simulation` and `worst_problem`](../Rati/Learning/Deficiency.lean) prove attainment of **both** extrema. The worst case only needs as many actions as $L$ has outputs. The upper bound covers every finite action space. Deficiency satisfies the directed triangle inequality, so losses add along a series of replacements.

Here are four ways to use the result.

* **Exact simulation.** [`decisions_le`](../Rati/Learning/Decisions.lean) compares the sets of conditional action distributions for every finite action space. Inclusion is equivalent to a single stochastic simulator.
* **One objective at a time.** [`blackwell_optimum_iff`](../Rati/Learning/Randomization.lean) compares optimal deterministic payoffs. Each task can use a different rule.
* **Approximate simulation.** [`bayes_iff`](../Rati/Learning/BayesComparison.lean) compares bounded rewards for every prior up to an additive tolerance.
* **One specified prior.** [`gains_iff`](../Rati/Learning/Gains.lean) describes exactly the attainable value differences. It absorbs the prior into the payoffs, so row $x$ ranges from $0$ to $\pi(x)$. This also works with unnormalized weights on part of an experiment.

### Why the quantifiers can be reversed

A simulator with error at most $\varepsilon$ in each state loses at most $\varepsilon$ in expected reward. Randomly choosing a rule cannot beat the best deterministic one for that reward. Conversely, fix a real test table $v$. Its total row range is
$$
R(v)=\sum_x\left(\max_a v(x,a)-\min_a v(x,a)\right).
$$
Subtract row minima and divide the row ranges by their total to get a prior. Thus the decision inequalities allow a loss of $\varepsilon R(v)$ for this test. Constant rows need no weight.

The [convex certificate](../Rati/Learning/SimulationHull.lean) starts with each deterministic conversion of $K$. In each state it allows moving $\varepsilon$ units of mass between two actions. Intermediate tables can be signed. The best such move adds exactly $\varepsilon R(v)$. If every test scores $L$ below some such table, [finite separation](../Rati/Math/FiniteSeparation.lean) puts $L$ in their convex hull. Mixing the deterministic conversions gives one stochastic simulator. This proof uses ordinary real finite-dimensional convexity.

## When a fixed list of bets suffices

Suppose the $m$ columns of $K$ are linearly independent as vectors on the $n$ states. This is [statistical completeness](../Rati/Learning/Complete.lean). Knowing the expectation of a function of the signal in every state determines that function.

Choose the following bets **before** seeing the rival table $L$ or its alphabet. Declining always pays zero. Accepting pays a signed amount depending on the hidden state. For an event $S$ in the rival output let $v_x=L(S\mid x)$. A rule accepting exactly on $S$ earns a linear functional of $v$, summing rewards over states with the prior absorbed into the stakes.

* Choose a left inverse $R$ with $RK=I_m$. The first $m$ bets pay $-(Rv)_y$ for the event. If none is profitable, applying them to singleton events proves every entry of $RL$ is nonnegative. The row sums are already one.
* The residual $v-KRv$ belongs to the kernel of $R$, of dimension $n-m$. Test each independent coordinate of this residual. Replacing $S$ by its complement reverses the sign, so a zero optimum forces the coordinate to vanish. Scale the stakes to control the error back in the original states.

Thus **$n$ fixed yes-or-no bets suffice** for exact simulation of any finite rival. Each has optimum zero under $K$. If the optimal values under $L$ are at most $\varepsilon\ge0$, then $\delta(K,L)\le2\varepsilon$ with the specified stakes. [Repairing signed rows](../Rati/Learning/Reconstruction.lean) by normalizing their positive parts costs at most $\varepsilon$, and the residuals cost at most another $\varepsilon$. The bets can have large stakes. The bound uses those stakes, before any normalization to unit rewards.

[`state_tests` and `state_tests_iff`](../Rati/Learning/ResidualTests.lean) prove the count. [`binary_tests`](../Rati/Learning/BinaryTests.lean) gives a version with one residual test for each state and no choice of coordinates. The [fair bit for long parity messages](CONDENSATION_DECISIONS.md#one-simulator-for-every-decision) has two independent columns over four states, so four bets suffice there.

## One binary question

Suppose a binary signal $D_s$ reveals the true bit or says nothing. Put $s_i=\Pr[\text{silent}\mid i]$. For a target $T$ with **any finite output alphabet**, define
$$
O_s(T)=\sum_z\min\{s_1 T(z\mid0),s_0 T(z\mid1)\},\qquad
D=[s_0s_1-O_s(T)]_+ .
$$
Then
$$
\delta(D_s,T)=\frac{D}{s_0+s_1},\qquad
\max_u [V(T,\pi,u)-V(D_s,\pi,u)]
=D\min\left\{\frac{\pi_0}{s_1},\frac{\pi_1}{s_0}\right\}.
$$
Both losses are zero if either silence rate vanishes, because even silence then identifies the bit. All formulas use zero for division by zero in Lean.

The [uniform](../Rati/Learning/DisclosureGap.lean) and [specified-prior](../Rati/Learning/DisclosureGains.lean) results use the same guessing task. When both rates are positive, use
$$
\pi_*=\frac{(s_1,s_0)}{s_0+s_1}.
$$
**After silence the bit is fair.** For this one prior the gain in correct guessing probability is $(s_0s_1-O_s(T))/(s_0+s_1)$. If it is negative, a constant reward gives zero. The [regret bound](../Rati/Learning/SilentRegret.lean) shows that no other decision problem can do better. The prior works simultaneously against all targets. For a specified prior, scale the rewards for the two correct guesses to equalize their weighted contributions after silence.

* If $T$ is perfect, $O_s(T)=0$. The worst loss is $s_0s_1/(s_0+s_1)$, exactly the uncertainty term in [coordinate recovery](LEARNING_COORDINATES.md#why-the-factors-multiply).
* If $T=D_t$, the overlap reduces to $\min(s_1t_0,s_0t_1)$. In any finite state space [exact simulation of another disclosure](../Rati/Learning/DisclosureOrder.lean) requires $s_i\le t_i$ for every state, except when silence already identifies at most one state.
* [Noisy-parity replies](PARITY_REPLIES.md#committing-before-the-task-is-known) turn into these binary signals after the first mark. The comparison concerns the hidden bits, with the private coins averaged out.

## Partial information about the prior

Suppose the prior belongs to a nonempty compact convex family $W$. One simulator must handle all those priors. The [family comparison](../Rati/Learning/PriorFamily.lean) gives
$$
\min_G\,\max_{\pi\in W}\sum_x\pi(x)\,\mathrm{TV}\big((G\circ K)_x,L_x\big)
=\max_{\pi\in W,\,0\le u\le1}\big[V(L,\pi,u)-V(K,\pi,u)\big].
$$
Both sides attain their optima. Taking the full simplex gives uniform error and a singleton gives average error at a known prior. The theorem also works for unnormalized nonnegative weights. The [tolerance equivalence](../Rati/Learning/WeightedSimulation.lean) needs convexity alone.

**Why mixtures matter.** A constant observation and a perfect bit have identical decision value under either point mass. A single simulator that must match both point masses still has worst error $1/2$. The fair prior witnesses this gap. [`endpoint_gap`](../Rati/Learning/DisclosureBand.lean) checks the counterexample. For any collection of priors the simulator can be tested just on that collection, but the general decision test must include its convex hull.

The family of weighted payoff tables is convex. For each table, list the payoff margins of all deterministic rules relative to the target plus the allowed tolerance. If some coordinate is nonnegative in each list, [finite minimax](../Rati/Math/FiniteSeparation.lean) gives one probability vector with nonnegative average on every list. This [lottery over decision rules](../Rati/Learning/ConvexTests.lean) implements the simulator.

For a binary disclosure, fix $\pi_0\in[l,h]$ and $\pi_0+\pi_1=t$, where $0\le l\le h\le t$. The [exact answer](../Rati/Learning/DisclosureBand.lean) for positive silence rates is
$$
D\min\left\{\frac{t}{s_0+s_1},\frac{h}{s_1},\frac{t-l}{s_0}\right\}.
$$
Project $t s_1/(s_0+s_1)$ onto $[l,h]$ to obtain a maximizing mass for state zero. The same choice works for every target. In the [parity example](PARITY_REPLIES.md#how-much-can-the-prior-be-wrong) this determines exactly how far the prior can move before two replies tie.

## One changed branch

Draw $i$ from a first channel $A$ on state $x$. Run $B_i$ on a second state $y$ and keep both the tag $i$ and its answer. Replace $B_i$ with $C_i$ on just one tag $i$. The resulting [exact formula](../Rati/Learning/TaggedDeficiency.lean) is
$$
\delta(A\mathbin{\triangleright} B,A\mathbin{\triangleright} C)
=\max_x A(i\mid x)\,\delta(B_i,C_i).
$$
The upper bound keeps every other answer. The matching lower bound fixes a maximizing $x$ and uses a worst task on $y$. The simulator is free to change the tag.

For a specified joint prior $w(x,y)$, use the unnormalized weights $w_i(y)=\sum_x A(i\mid x)w(x,y)$. [`tagged_gains`](../Rati/Learning/TaggedGains.lean) identifies the **whole set** of achievable gains with that for the changed branch under $w_i$. Correlation between $x$ and $y$ is allowed. If several branches change, the sum of the branch bounds is an upper bound. One task need not simultaneously witness each branch's worst case.

Two other cancellation results are useful at zero loss. [`branch_iff`](../Rati/Learning/Cancellation.lean) allows an arbitrary common miss signal, provided every relevant hit state occurs on some positive-probability hit. [`tagged_iff`](../Rati/Learning/Tagged.lean) compares all branches at once when the first experiment is complete, meaning that the expectations of a function in all states determine the function on the output alphabet.

## Choosing the experiment in advance

There is a third occurrence of $ab/(a+b)$. Suppose an observer can publicly choose a rule before learning a task. The task is fixed independently of the draw and the observer knows the selected rule when acting. Measure regret against someone who knows the task when choosing the rule.

Suppose $X$ can replace every rule except $Y$ without loss on any task. Let $a>0$ be the largest advantage of $Y$ over $X$ and $b>0$ that of $X$ over $Y$. A lottery assigning probability $w$ to $Y$ has worst loss at least
$$
\max\{(1-w)a,wb\}.
$$
The bound is attained by putting the remaining probability on $X$. Balance the terms to get $w=a/(a+b)$ and loss $ab/(a+b)$. Thus the same quantity describes the hardest prior after silence and the easiest lottery before a task.

[The general lower bound](../Rati/Learning/AdvanceChoice.lean) also handles lotteries on the other rules. The [uniqueness theorem](../Rati/Learning/BalancedChoice.lean) applies when the other substitutes are strictly worse on a task witnessing $b$. See [what this implies for the choice of a parity reply](PARITY_REPLIES.md#choosing-the-reply-by-lottery).

## Rounding a lottery to a schedule

If one common task is scored on $n$ rounds, the average payoff of a [fixed schedule](../Rati/Learning/Schedule.lean) equals the lottery payoff at its empirical frequencies. Each round uses the rule assigned in advance for that position. With $k$ uses of $Y$ and $n-k$ uses of $X$, the worst loss is
$$
L_n(k)=\max\{(1-k/n)a,kb/n\}.
$$
Any schedule using $Y$ exactly $k$ times has loss at least this large, even if it includes other rules.

Write $w=a/(a+b)$ and $L=ab/(a+b)$. The [optimal count](../Rati/Learning/Rounding.lean) is $\lfloor(n+1)w\rfloor$. If $(n+1)w$ is an integer, one less ties. This is asymmetric rounding. For example at $w=0.14$ and $n=4$, rounding $nw=0.56$ to the nearest integer gives one use of $Y$, but zero is strictly better.

To see where the extra one comes from, ask which counts meet the bound $L_n(k)\le(1+1/n)L$. The two inequalities reduce to
$$
k\le(n+1)w\le k+1.
$$
There is always such a count. Any two solutions tie at the bound, and all other counts are strictly worse. The schedule matches the ideal lottery exactly when $nw$ is an integer. For $a\le b$, a strict improvement on $X$ is possible exactly when $n>b/a$. In that case even using $Y$ just once helps.

The task must be common to the rounds. Here the reward of a rule is optimized separately on each round. No claim is made about arbitrary joint encoders or about an adversary who picks a new task for each position.

## Checks

Run `lake build Rati.Learning examples.CondensationAudit`. The [worked examples](../examples/Condensation.lean) include optimal replies that tie on randomized decisions and differ on deterministic error caps. The [numerical comparison](../examples/parity_public_masks.py) uses `--lp` to optimize both sides separately on small transcript tables.
