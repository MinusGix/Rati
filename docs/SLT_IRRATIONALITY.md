# When discount mismatch reveals the reward

The [discount probe](../RatiSLTExamples/Irrationality.lean) extends Rati's
[discrete shaping example](../Rati/Irrationality/Identifiability.lean) to a
continuous family. It asks how quickly a learner can recover a reward
coefficient from noisy actions when the demonstrator uses the wrong discount.

## Which decision needs this coefficient?

Action $a\in\{-1,1\}$ takes the agent to state $a$. The environment discounts
by $1/2$ and has zero baseline reward. Shape it with potential $\Phi_x(s)=4xs$,
so the new reward is $r_x(s,a)=2xa-4xs$. At the original discount, shaping
preserves every policy's regret by `MDP.policyRegret_pbrs`. Learning $x$ has no
value for selecting a policy in that problem.

Now suppose we must predict the immediate reward gap for a one-step task.
That gap is $r_x(s,1)-r_x(s,-1)=4x$. At the true coefficient $x=0$,
the posterior mean of $x^2$ measures the expected squared error of a
posterior draw of the gap, divided by 16. The squared error of the posterior
mean is a different quantity.
[Signed transfer decisions](SLT_SIGNED.md) use the expected gap to
choose one of the two actions.
[Mirrored priors](SLT_IMBALANCE.md) separate those actions even
when the posterior distributions of absolute reward coincide.

## The demonstrator

The demonstrator plans at discount $1/2-y/4$ with $|y|\le 1$ and then samples
a Boltzmann action with inverse temperature 1. Positive $y$ means myopia.
At the Bellman fixed point, $V(s)+\Phi_x(s)$ is constant in $s$. The action
values therefore differ from $axy$ by a common shift. The exact law proved in
`fixedPointPolicy_eq_choice` is independent of the current state.

$$
p(a\mid x,y)=\frac{e^{axy}}{2\cosh(xy)}.
$$

Under the fair action law at $x=0$, the KL loss is $K=\log\cosh(xy)$.
On the parameter square it lies between $(xy)^2/3$ and $(xy)^2/2$.
The second moment of the log density ratio is exactly $K^2+(xy)^2$.
Consequently it is at most $4K$ even on approach to either axis
(`second_moment`, `rfv_choice`).

## Knowing the bias changes the rate

Take independent uniform priors on the unknown coordinates in $[-1,1]$.
With a known discount, the second coordinate in the proof is unused and
integrates out. The [decision rate theorem](../RatiSLT/Decision.lean) compares
the exponents for the ordinary prior and the same prior weighted by $x^2$.

| Discount mismatch | Ordinary exponents | Weighted exponents | Population Gibbs mean of $x^2$ |
| --- | --- | --- | --- |
| Known zero | Flat loss | Flat loss | Prior mean $1/3$ |
| Known fixed $y\ne0$ | $(1/2,1)$ | $(3/2,1)$ | $\Theta(1/n)$ |
| Unknown $y$ | $(1/2,2)$ | $(1/2,1)$ | $\Theta(1/\log n)$ |

The last two rows are `known_rate` and `unknown_rate`. For the first row
`matched` proves that every reward induces the fair law, so the likelihood
leaves the prior unchanged.

The [empirical examples](../RatiSLTExamples/EmpiricalProbes.lean) prove the
same orders in probability for the actual product of random action
likelihoods. See `known_empirical_rate` and `unknown_empirical_rate`.
The [IID result](../RatiSLT/IID.lean) controls the fluctuations of the
action counts using the second moment bound above.

For an unknown discount, the action law identifies only $xy$. Both axes explain
fair actions. Their intersection attracts posterior mass slowly under this
prior. This behavior cannot imply consistent recovery for all true rewards,
since a nonzero $x$ paired with $y=0$ generates the very same data. For a
known nonzero mismatch the rate constants can deteriorate as $y$ approaches
zero. A natural experimental design question is how much data a learner needs
from a demonstrator with a known, deliberately varied discount.

## An intervention that reveals less about the reward

For a second independent demonstration, we can set the mismatch to one
while keeping the original reward, or set the reward coefficient to one
while keeping the original mismatch. The second action then has signal
$x$ or $y$, respectively. In each case we also keep the original action
with signal $xy$.

At the origin the direct reward probe yields $\Theta_P(1/n)$ posterior
mean cost. Calibration yields $\Theta_P(1)$. Learning that the mismatch
is near zero lets the learner explain the original actions over a broad
range of rewards. [The decision comparison](SLT_DECISIONS.md#a-decision-separation)
makes this precise and records what is held fixed across the experiments.

[Vanishing mismatch](SLT_VANISHING.md) allows the discount to change
from one action to the next. It gives the exact threshold for learning at
zero and shows when retaining earlier actions changes the answer.
