# Which decisions can an action history settle?

Suppose the action log odds at age $i=1,2,\ldots$ are $2x i^{-b}$
with $|x|\le1$ and $b\ge0$. Actions are independent. A hidden state
$\theta$ determines the pair $p(\theta)=(x,b)$ and the desired answer
$g(\theta)$. The answer can be a real number, a discrete action or
a point in any metric space. There is no prior on the hidden states.

* At a nonzero signal, one can eventually tell whether the speed is
  **exactly** $1/2$, even allowing all faster and slower speeds.
* Even knowing $x=1$, one cannot consistently tell whether $b$ is
  **rational** at every speed in $[0,1/2]$.
* Both statements allow the learner to change its mind indefinitely
  before converging. They concern accuracy at each fixed truth.
  [Worst-case accuracy](SLT_SPEED_RESOLUTION.md) is a separate question.

## The criterion

Replace each pair by its representative

$$
q(x,b)=
\begin{cases}
(x,b) & x\ne0,\quad b\le1/2,\\
(0,0) & x=0\ \text{or}\ b>1/2.
\end{cases}
$$

Write $D$ for the set of representatives attained by the model.
[Lean proves](../RatiSLTExamples/JointRandomized.lean) that the
following conditions are equivalent.

1. A learner with the full record can recover $g$ in probability
   at every state. It may randomize using any probability distribution
   on reports given each record.
2. A deterministic learner can recover $g$ almost surely at every
   state using only the [same two integer counts](SLT_HISTORY_SPEED.md#what-actually-has-to-be-stored)
   at horizon $n$. The possible messages number $(2n+3)^2$.
3. $g(\theta)=f(q(p(\theta)))$ for some $f$ on $D$ with separable
   image. For every open set of answers, its preimage under $f$ is a
   countable union of relatively closed subsets of $D$.

The last property is called the first Lebesgue class. Separability
is automatic for real-valued answers. For discrete answers it means
that only countably many different answers occur. In that case it
suffices to check the preimages of individual answers.

The encoder is common to all targets. The decoder may depend on the
model and the target, and its existence proof uses classical choice.
We use one pair of counts computed for each horizon. This does not
give an online update from the previous pair alone, a finite-time
stopping certificate or equality of the full and compressed
experiments. Almost sure statements use a probability-one event
for each fixed state.

## Why these pairs merge

For general independent binary actions with log odds $2u_i$ and
$2v_i$, put $D_n=\sum_{i=1}^n(v_i-u_i)^2$. If $D_\infty<\infty$,
then for every measurable event $A$ of the entire stream,

$$
P_u(A)\le e^{D_\infty/2}\sqrt{P_v(A)}.
$$

[Reflection of the finite likelihood](../RatiSLT/BinaryComparison.lean)
and [approximation by prefix events](../Rati/Learning/StreamComparison.lean)
give this bound in either direction. The laws have the same null
events, although they can assign different probabilities to an
individual observation. If $|u_i|,|v_i|\le1$ and $D_n\to\infty$,
the [log likelihood ratio](../RatiSLT/BinaryDichotomy.lean) in favor
of $u$ eventually exceeds a positive constant times $D_n$ almost
surely under $u$. The two laws are mutually singular.

[For powers](../RatiSLTExamples/SignalClasses.lean), finite squared
difference is exactly equality of representatives. Thus each pair
of distinct representatives can be separated. The rationality
example shows why testing each pair separately does not settle the
existence of a single learner.

## From probabilities to almost sure decisions

The [finite observation lemma](../Rati/Learning/DecisionLimit.lean)
applies to any sequence of finite alphabets with probabilities
continuous in the parameter. To recognize membership of $f(w)$ in
an open set $U$, ask whether, for some fixed positive radius and
all sufficiently large $n$, at least half the probability goes to
reports whose whole ball of that radius lies in $U$. At a fixed
radius and horizon this is a closed condition. The countable choices
of radius and starting time give the required preimage description.
[Majority balls](../Rati/Learning/RandomizedLimit.lean) remove
randomization without knowing the observation law.

For the other direction [fit both coordinates](../RatiSLTExamples/JointFit.lean).
With $L=\log(n+1)$ and $H_n$ the harmonic sum, put
$r_n=\sqrt{2+H_n}\log(2+H_n)/(\kappa L/6)$, where $\kappa>0$ is
the uniform curvature constant. At every true pair in the critical
rectangle the [joint error](../RatiSLTExamples/JointStrong.lean)

$$
\max\{|\widehat x-x|,\ L\min(|x|,|\widehat x|)
               |\widehat b-b|\}
$$

is $o(r_n)$ almost surely. [Return zero in both coordinates](../RatiSLTExamples/JointPoint.lean)
when $|\widehat x|\le r_n$. The resulting estimate is eventually
within $r_n$ of the correct representative, including at every
faster speed by the stream comparison.

Finally, [enumerate closed sets](../Rati/Learning/ClosedDecision.lean)
that resolve the answer to arbitrarily small tolerances. If the
current error ball meets a set, require the selected parameter to
belong to it. Use the longest feasible initial list among the first
$n$ tests. At any fixed finite length the truth eventually satisfies
all these requirements. Every closed set containing the truth
eventually constrains the selected parameter. Its answer converges.

[Exact criticality](../RatiSLTExamples/JointTests.lean) uses the
closed set with second coordinate $1/2$. For rationality, the
irrational speeds would have to be covered by countably many closed
sets avoiding every rational. Each has empty interior. Adding the
rational singletons contradicts the Baire category theorem.

See also Rati's [classification for repeated IID draws](LEARNING_CLASSIFICATION.md#pointwise-success)
and its distinction between [revisable answers and safe stopping](LEARNING_STOPPING.md).
The retained experiment here has a different law at each age.
[Safe stopping for this history](SLT_STOPPING.md) depends on
where competing answers approach its class of equivalent laws.

## Posterior recovery of signed reward

Consider the [direct and latent posteriors](SLT_NONZERO.md) with
uniform reward $R$ on $[-1,1]$ and independent nonnegative speed
prior $\nu$. In the latent model the multiplier $Y$ is independently
uniform on the same interval. Measure recovery by the posterior
mean of $(R-r)^2$ about the true reward $r$.

| Signal | When does the error tend to zero almost surely? |
| --- | --- |
| Direct $x=r$ | $r\ne0$ and $b\le1/2$, or $r=0$ and $\nu((1/2,\infty))=0$ |
| Latent $x=ry$ | $r=0$ and $\nu((1/2,\infty))=0$ |

The [direct criterion](../RatiSLTExamples/SignalTruth.lean) assumes
polynomial local speed mass at $b$ when $r\ne0$ and $b\le1/2$.
The [latent criterion](../RatiSLTExamples/SignalLoss.lean) requires
no such assumption. For every record, sign symmetry gives posterior
mean reward zero and posterior squared error exactly $r^2+E[R^2\mid\text{data}]$.

At a true speed $b>1/2$, even a nonzero reward is in the same
stream class as fair actions. With a prior supported through $1/2$,
[all three squared-cost rules](../RatiSLTExamples/SignalTransfer.lean)
eventually deploy at any fixed positive safety price, for any fixed
positive latent-to-direct prior odds. This can be wrong whenever the
price is below the true $r^2$.
