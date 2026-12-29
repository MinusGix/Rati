# Recovering a signed reward prior from choices

[Squared costs](SLT_DECISION_STREAM.md) give exactly the same answers
for rewards $x$ and $-x$. Add one more type of decision. Does the
learner prefer taking the reward immediately to a guaranteed payoff?
In the latent discount model the two kinds of decisions together
identify **every probability prior on $[-1,1]$**, including the
probability of a zero reward and the sign distribution at each atom.
For example, a [perturbation near the largest magnitude](SLT_ENDPOINTS.md)
can leave every squared cost unchanged while making the immediate
choice reverse infinitely often.

The [joint experiment](../RatiSLT/RewardIdentification.lean) uses one
reported bit per step. Its upper error threshold is exactly $1/2$.
The result holds almost surely for all priors simultaneously.

## What is observed

Use the same histories as in the [magnitude experiment](SLT_DECISION_STREAM.md).
Each positive rational signal $q<1$ has a row of demonstrations under
a bounded predictable plan, with diverging sum of squared probes. Rows
may be dependent. The learner uses the same prior $\mu$ across rows
and the same model with a shared uniform latent amplitude within a row.

Enumerate [both types of queries](../RatiSLT/SignedQueries.lean)
together and use the factorial block schedule. The queries are

* Deploy at price $p$ if the posterior mean of $x^2$ is below $p$,
  using either the empty history or the first $n$ actions in row $q$.
* Take the reward if its posterior mean given the first $n$ actions
  in row $q$ is above the signed quote $1-2p$.

Here $p$ is rational in $(0,1)$. Both comparisons are strict. The
observer has the schedule and the reported answers. The answers may be
altered arbitrarily subject to the prefix error bound. The demonstration
histories obey the model. **The information about the prior comes from
the learner's decisions**. The data law at a fixed signal is unchanged
if we replace the learner's prior.

## Why the second comparison works

For $r>0$ with positive mass at magnitudes strictly above $r$, put

$$
 M(r)=\int_{|x|>r}|x|^{-1}\,d\mu,\qquad
 A(r)=\frac{1}{M(r)}\int_{|x|>r}\frac{x}{|x|}\,d\mu .
$$

Both $M(r)$ and the ordinary mass beyond $r$ are known from the
magnitude law. The [signed numerator](../RatiSLT/SignedTails.lean)
counts positive rewards with weight $1$ and negative ones with weight
$-1$. Consequently

$$
 \mu(x>r)=\frac{\mu(|x|>r)+M(r) A(r)}{2}.
$$

If there is no mass beyond $r$, the positive tail is zero. These tails
determine the restriction to positive rewards. [The magnitude law
then determines the rest](../RatiSLT/RewardLaw.lean).

It remains to read $A(r)$ from decisions. At an atom, the posterior
can [keep moving](SLT_REWARD_EDGE.md). Also, the signed tail mean can
increase or decrease as the threshold rises. We therefore look at
rational signals **arbitrarily close to $r$ from above**. At $s>r$
with $M(s)>0$, let $A_s(t)$ be the reciprocal-weighted mean including
a fraction $t$ of the atom at magnitude $s$. Then

$$
 |A_s(t)-A(r)| \le 2\frac{M(r)-M(s)}{M(r)},\qquad 0\le t\le1 .
$$

The [bound](../RatiSLT/RightReports.lean) holds for every measurable
payoff bounded in absolute value by one, with the same payoff in both
means. Its right side tends to zero. For any given tolerance, all
sufficiently close rows above $r$ [eventually stay within it](../RatiSLT/SignedSamples.lean)
of the strict tail mean. The required sample size can vary by row.

## Reading the stream and the sharp error rate

[Prefix votes](../Rati/Learning/QueryAnswers.lean) at the ends of
blocks recover every eventually stable answer when the upper fraction
of altered reports is below $1/2$. Vote on the combined stream so the
bound applies to **total errors**. An affirmative answer means that
affirmative votes recur for some index listing that query.

For each $r$, collect the prices $p$ for which the immediate reward
is accepted at rational signals arbitrarily close above $r$. Include
$1$ as a fallback. [The infimum](../RatiSLT/PreferenceRecovery.lean)
is $(1-A(r))/2$. Every quote strictly below $A(r)$ is accepted near
$r$ and every quote strictly above it fails the test. A tie has no
effect on the infimum.

[`decode_reward`](../RatiSLT/PreferenceStream.lean) proves that a
candidate prior matches the decoded quantities exactly when it is
the original prior. If two priors differ but their magnitudes agree,
a [single signed quote](../RatiSLT/SignedSeparation.lean) gives
eventually opposite answers on an interval of signals. Thus even
on different qualifying histories a common corrupted stream requires
the two upper error rates to sum to at least one. At rate $1/2$ each,
alternating the streams always works.

[`critical_recovers_rewards`](../RatiSLTExamples/RewardStream.lean)
instantiates the theorem on an explicit probability space with probes
$d_i=1/\sqrt{i+1}$. The more general `power_recovers_rewards` allows
different exponents in $[0,1/2]$ for different rows. The reconstruction
uses an infinite stream, countably many histories, and known queries.
It supplies no finite stopping time or uniform rate.

Run `lake build RatiSLTExamples.RewardStream` to check the example.
