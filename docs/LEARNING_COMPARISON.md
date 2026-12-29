# How much does an observation buy?

A learner sees an observation, then chooses an action. Can a smaller signal support all the same decisions? If one can sometimes do better with the original, what is the largest possible improvement?

Take finite nonempty state, observation and action spaces. A channel $K$ gives an observation $y$ with probability $K(y\mid x)$ in state $x$. A prior $\pi$ and rewards $0\le u(x,a)\le1$ define the optimal expected value
$$
V(K,\pi,u)=\sum_y\max_a\sum_x \pi(x)K(y\mid x)u(x,a).
$$
[Optimizing separately at each observation](../Rati/Learning/Payoff.lean) avoids division by zero on impossible signals. A deterministic rule attains this value. A randomized rule can be useful when several constraints have to hold at once.

To compare a proposed replacement to a fixed reference, [one task can certify a summary](LEARNING_DECISION_TESTS.md). For a complete reference, two suffice even for arbitrary replacements. Try the [two scores on noisy parity](CONDENSATION_TRANSFER.md).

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
* **Equality under one prior.** For finite experiments with a common full-support prior, [`decisions_iff_posterior`](../Rati/Condensation/DecisionPosterior.lean) identifies equality of decision sets with equality in distribution of the random posterior. If one experiment can already simulate the other, `recover_iff` reduces the reverse check to a single equality of conditional state entropies. The [exact subword theorem](CONDENSATION_ORDER.md#one-entropy-test-per-tuple) applies this to whole messages.
* **One objective at a time.** [`blackwell_optimum_iff`](../Rati/Learning/Randomization.lean) compares optimal deterministic payoffs. Each task can use a different rule.
* **Approximate simulation.** [`bayes_iff`](../Rati/Learning/BayesComparison.lean) compares bounded rewards for every prior up to an additive tolerance.
* **One specified prior.** [`gains_iff`](../Rati/Learning/Gains.lean) describes exactly the attainable value differences. It absorbs the prior into the payoffs, so row $x$ ranges from $0$ to $\pi(x)$. This also works with unnormalized weights on part of an experiment.

### What if we can redesign the observation?

In the [two-reader storage problem](CONDENSATION_MINIMAX.md), the smallest possible deficiency at a given storage budget has a single decision witness against the entire class of affordable experiments. This gives the same limiting loss whether the designer sees the task before or after choosing the archive. The [finite argument](../Rati/Learning/DesignPrices.lean) also produces prices for each resource when there is a strictly affordable design.

### When the prior changes

An alternative input to decision comparison is a bound $b$ on the **mean relative entropy** from the target to a particular simulation, under prior $\pi$. [`SimulatesKL.control` and `bayes_change`](../Rati/Learning/SimulationKL.lean) give, for a new prior $\rho$ supported on $\pi$ and any unit reward,
$$
V(L,\rho,u)-V(K,\rho,u)
 \le \sqrt{\frac b2\sum_{\pi(x)>0}\frac{\rho(x)^2}{\pi(x)}}.
$$
The single simulator works for every such prior. Pinsker's inequality bounds its mean squared row error by $b/2$. Cauchy–Schwarz gives the displayed change of measure. Keeping the original prior avoids the small-mass penalty of a uniform guarantee. This matters for [rare disagreements in a finite parity code](CONDENSATION_FINITE.md#what-the-extra-information-is-worth).

### Why the quantifiers can be reversed

A simulator with error at most $\varepsilon$ in each state loses at most $\varepsilon$ in expected reward. Randomly choosing a rule cannot beat the best deterministic one for that reward. Conversely, fix a real test table $v$. Its total row range is
$$
R(v)=\sum_x\left(\max_a v(x,a)-\min_a v(x,a)\right).
$$
Subtract row minima and divide the row ranges by their total to get a prior. Thus the decision inequalities allow a loss of $\varepsilon R(v)$ for this test. Constant rows need no weight.

The [convex certificate](../Rati/Learning/SimulationHull.lean) starts with each deterministic conversion of $K$. In each state it allows moving $\varepsilon$ units of mass between two actions. Intermediate tables can be signed. The best such move adds exactly $\varepsilon R(v)$. If every test scores $L$ below some such table, [finite separation](../Rati/Math/FiniteSeparation.lean) puts $L$ in their convex hull. Mixing the deterministic conversions gives one stochastic simulator. This proof uses ordinary real finite-dimensional convexity.

## Fixing the tests before seeing the rival

**Every finite reference $K$ admits a fixed finite list of decision problems.** For every finite rival $L$, the largest of their value differences equals $\delta(K,L)$ exactly. One can choose all the priors, actions and unit rewards before knowing even the size of the rival alphabet. [`finite_tests`](../Rati/Learning/UniversalTests.lean) is an existence result with a large bound.

Here is the argument for $n$ states and $m$ reference outputs. Start from a worst task, multiply each reward by its prior weight and cap the score at each reference output by its current optimum $b_y$. Each action is now a column $v$ obeying $r=2n+m$ inequalities
$$
0\le v_x\le\pi_x,\qquad \sum_x K(y\mid x)v_x\le b_y.
$$

1. [Replace the actions](../Rati/Learning/MenuActions.lean) by one feasible column for each possible pattern of tight inequalities, padding unused patterns by duplicates. This preserves the reference optimum and can only improve the payoff of every rival. There are at most $2^r$ actions.
2. Now let [the prior, caps and all columns vary together](../Rati/Learning/MenuTables.lean). For a fixed rival rule the margin over $\sum_y b_y$ is affine. The same argument gives at most $2^{2m+2+r2^r}$ tasks for all rivals and rules at once. The optimal rival rule is among the rules considered.

Both steps use the same [polytope lemma](../Rati/Math/ActiveConstraints.lean). If a linear objective is maximized at a point, any feasible point satisfying all the same tight constraints is also optimal. Otherwise moving a little beyond the maximizer, away from that point, would increase the objective. The next two cases give much smaller lists.

### Independent columns

Suppose the $m$ columns of $K$ are linearly independent as vectors on the $n$ states. This is [statistical completeness](../Rati/Learning/Complete.lean). Knowing the expectation of a function of the signal in every state determines that function.

Choose the following bets **before** seeing the rival table $L$ or its alphabet. Declining always pays zero. Accepting pays a signed amount depending on the hidden state. For an event $S$ in the rival output let $v_x=L(S\mid x)$. A rule accepting exactly on $S$ earns a linear functional of $v$, summing rewards over states with the prior absorbed into the stakes.

* Choose a left inverse $R$ with $RK=I_m$. The first $m$ bets pay $-(Rv)_y$ for the event. If none is profitable, applying them to singleton events proves every entry of $RL$ is nonnegative. The row sums are already one.
* The residual $v-KRv$ belongs to the kernel of $R$, of dimension $n-m$. Test each independent coordinate of this residual. Replacing $S$ by its complement reverses the sign, so a zero optimum forces the coordinate to vanish. Scale the stakes to control the error back in the original states.

Thus **$n$ fixed yes-or-no bets suffice** for exact simulation of any finite rival. Each has optimum zero under $K$. If the optimal values under $L$ are at most $\varepsilon\ge0$, then $\delta(K,L)\le2\varepsilon$ with the specified stakes. [Repairing signed rows](../Rati/Learning/Reconstruction.lean) by normalizing their positive parts costs at most $\varepsilon$, and the residuals cost at most another $\varepsilon$. The bets can have large stakes. The bound uses those stakes, before any normalization to unit rewards.

[`state_tests` and `state_tests_iff`](../Rati/Learning/ResidualTests.lean) prove the count. [`binary_tests`](../Rati/Learning/BinaryTests.lean) gives a version with one residual test for each state and no choice of coordinates. The [fair bit for long parity messages](CONDENSATION_DECISIONS.md#one-simulator-for-every-decision) has two independent columns over four states, so four bets suffice there.

## Two states and any number of observations

Write $t$ for the prior on state zero and $G(t)$ for the improvement in optimal **guessing accuracy** from switching from $K$ to $L$. It is the difference of two piecewise linear curves
$$
G(t)=C_L(t)-C_K(t),\qquad
C_K(t)=\sum_y [tK(y\mid 0)-(1-t)K(y\mid 1)]_+.
$$
The common term $1-t$ cancels. This is the same information as in a binary testing risk curve. For the relation with optimal ROC curves see [Reid and Williamson, Section 6.3](https://arxiv.org/pdf/0901.0356#page=40).

For each output $y$ choose the prior $t_y$ that makes the states tie at that output
$$
t_y=\frac{K(y\mid1)}{K(y\mid0)+K(y\mid1)}.
$$
Use zero for a null column. A **single** simulator can meet the two [row errors](../Rati/Learning/RowErrors.lean) $d,e\ge0$ exactly when
$$
G(t_y)\le t_y d+(1-t_y)e\quad\text{for all }y.
$$
Thus $\delta(K,L)=\max\{0,\max_y G(t_y)\}$. Only $m$ ordinary guesses are needed. The [proof](../Rati/Learning/TwoStateComparison.lean) uses two facts. [Every two-state decision](../Rati/Learning/TwoStateHull.lean) can be decomposed into scaled binary bets and a common baseline. Between consecutive reference knots $C_K$ is affine and $C_L$ is convex, so the endpoint bounds suffice.

The same guessing curve gives an exact storage theorem. For $m$ labels, the [sharp worst loss over all two-state instruments](LEARNING_TWO_STATE_RECORDS.md) is $1/(m-1+\sqrt2)^2$ for deterministic encoders or $1/(2m^2)$ for randomized encoders.

**What changes when the prior is fixed?** Add $(0,0)$ and $(1,0)$ to the points $(t_y,G(t_y))$. At the specified prior $t$, the largest possible decision gain is the height of their [upper concave envelope](../Rati/Learning/TwoStatePrior.lean). Draw the highest chord through that vertical line. Its two endpoints ask for two guesses at different odds. In likelihood order the optimal decisions switch at those two thresholds, so there are only **three** relevant actions. [`sharp_three`](../Rati/Learning/TwoStateThreeActions.lean) works for any nonempty compact convex family of priors. One simulator must serve the entire family.

With only two actions and $0<t<1$, the best gain instead equals the largest of zero and
$$
G(s)\min\left\{\frac{t}{s},\frac{1-t}{1-s}\right\},\qquad s\in\{t\}\cup\{t_y\}.
$$
Null denominators impose no constraint. This follows by [subtracting a common baseline](../Rati/Learning/TwoStateBinary.lean) and [checking the knots and $t$](../Rati/Learning/TwoStateBinaryTests.lean). At a point mass all gains vanish.

For example, observe a fair bit with a flip probability $1/4$, or with erasure probability $1/2$. Both give $75\%$ accuracy. The [erasure can simulate the flip](../Rati/Learning/TwoStateSymmetric.lean) by filling the blanks with fair guesses. In the other direction the best two-action advantage is $1/12$. Add an option to decline for $3/4$ credit. The flip still earns $3/4$, while the erasure now earns $7/8$, achieving the [full advantage](../Rati/Learning/TwoStateSeparation.lean) of $1/8$.

## Many states seen through one bit

Suppose the two observations are $K\circ C$ and $L\circ C$ where $C$ produces one bit from a possibly large state. With an unrestricted prior [just two original states suffice](../Rati/Learning/IntermediateExtremes.lean). Choose the states with the smallest and largest chances of bit one. Every other pair of rows is the same mixture of these two pairs. If the two extremal chances are $c$ and $1-c$ with $c\le1/2$, then [the exact answer](../Rati/Learning/TwoStateCrossover.lean) is
$$
\delta(K\circ C,L\circ C)=(1-2c)\,\delta(K,L).
$$

For a restricted prior, form a new family of nonnegative weights on the bit. For each permitted original prior $\pi$, take all $z_x\in[-\pi_x,\pi_x]$ giving
$$
a=\sum_x C(0\mid x)z_x\ge0,\qquad b=-\sum_x C(1\mid x)z_x\ge0.
$$
Use $(a,b)$ as **unnormalized** weights. The [whole set of value differences](../Rati/Learning/IntermediateBit.lean) is unchanged, even for a prescribed number of actions. In particular three actions suffice under any fixed original prior.

To see why, take two actions with weighted payoff difference $z$. Their projected rewards differ by $(a,-b)$. Every point of the [rectangle between the two reward pairs](../Rati/Learning/RewardRectangle.lean) is achievable, by interpolating with zero and full reward. This [lifts any table](../Rati/Learning/RewardWidths.lean) with row budgets $a,b$, up to irrelevant row constants. Conversely choose a best action for each projected state. [Raise low rewards](../Rati/Learning/RewardTrim.lean) to the floor set by the other state's best action. Every changed action is still dominated by one of these two. Subtracting the floors leaves exactly the two permitted row ranges.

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

### A shortcut for two states

For any two-state experiment and a prior restricted to an interval, start with a knot where the guessing gain is largest, including $0,1$ among the knots. Clip that prior to the permitted interval. [The best chord at that single prior](../Rati/Learning/TwoStateProjection.lean) gives the worst loss for the entire interval. The [geometric reason](../Rati/Learning/TwoStateRoof.lean) is that the upper concave envelope is largest at any highest knot. Moving along either side away from that knot cannot increase its height.

With two actions and a prior band strictly inside $(0,1)$, one [rescaled guess per reference column plus the two ends of the band](../Rati/Learning/TwoStateBinaryBand.lean) suffices. The [optimal parity readouts](CONDENSATION_ACTIONS.md) illustrate both computations. Their prior band arises from the disagreement states even though the original prior is fixed.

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
