# What does it cost to learn the source while storing it?

Two laboratories want to store the actual words produced by their instruments. They know the possible readings and the sample length. They have no list of plausible laws. Can they choose a single code now and pay only logarithmically more than the ideal cost for whichever law turns out to be true?

**Yes, for every fixed finite iid source.** The whole sequence of encoders can be chosen before seeing the law. Each encoder is deterministic. Each lab recovers its own word exactly using the shared file and its private file. From the shared file alone a single randomized decoder reproduces the law of the entire sample for every law on the design alphabet.

Let $d$ be the size of the design alphabet of joint readings. Let $V_n(P)$ be the largest of the two individual and one joint entropy excesses under law $P$. Write $r(P)$ for the [least asymptotic excess per trial](CONDENSATION_BLOCKS.md#the-many-pair-limit). In nats, for all $n\ge 1$,

$$
0\le V_n(P)-n r(P)
\le (d^2+4d+1)\log(n+1)+C_P.
$$

The [theorem in Lean](../Rati/Condensation/LogarithmicArchive.lean) puts the choice of all encoders **before** the choice of $P$, then chooses $C_P$ **before** the length. Hidden refinements and missing letters are allowed. For an alphabet $X$ of individual readings use `logarithmic_archive` with $d=|X|^2$. With a smaller list of possible pairs use `tables` and `Chosen.pointwise` on that list.

The [fair count example](CONDENSATION_UNIVERSAL.md#what-the-labs-pay) forces logarithmic overhead even at a fixed law. Thus the order is sharp in general. The coefficient above is an upper bound. The same files also give [total overhead uniformly smaller than square-root order](CONDENSATION_UNIFORM.md). In the other direction, [the source mixture inequality](CONDENSATION_WEIGHTS.md#what-this-says-about-the-empirical-optimum) shows that $n\,\mathbb E r(\widehat P)$ can undershoot $nr(P)$ by at most the alphabet size minus one. Thus the total bias is bounded on both sides at each fixed source.

## Two estimates with different quantifiers

Let $\widehat P$ be the empirical joint law of one sample. Separate the price of coding from the cost of fitting a distribution.

| Estimate | Scope |
| --- | --- |
| $V_n(P)\le\mathbb E_P[nr(\widehat P)]+A_d(n)$ | One deterministic table for the entire alphabet. The bound holds simultaneously for all $P$. |
| $\mathbb E_P[nr(\widehat P)]\le nr(P)+C'_P$ | A finite constant for each fixed source. The empirical law may lose letters. |

Here

$$
A_d(n)=(d^2+4d)\log(n+1)+1+\log\log(1+(d+2)^n)+\log 3.
$$

See [`Selects.image`](../Rati/Condensation/HistogramEstimate.lean) and [`empirical_rate`](../Rati/Condensation/EmpiricalRate.lean). A separate [linear approximation](CONDENSATION_UNIFORM.md#what-fluctuates-in-a-sample) predicts the fluctuations with bounded expected absolute error at every fixed source.

## Coding a whole histogram

Every word with a given histogram has the same probability under any iid law assigning it positive mass. Minimize the actual two-reader objective under the uniform law on each such class. Send the chosen label and the histogram. [`Selects`](../Rati/Condensation/HistogramChoice.lean) allows us to compare against a different code inside every class.

The key fact about a class is particularly weak. A uniformly chosen position has law $\widehat P$. The following coding argument works on **any** distribution of words with that average letter law, even if different positions have different marginal distributions.

1. Take a one-letter auxiliary $Q$ for the average letter $Z$. At each position draw its conditional label independently given the input word. The conditional entropy of the label word given the input is $nH(Q\mid Z)$. Its entropy is at most $nH(Q)$. [Conditional transport](../Rati/Condensation/ConditionalTransport.lean) and [average letter laws](../Rati/Condensation/MeanLetters.lean) give both estimates.
2. [Reassign compatible labels](../Rati/Condensation/MeanCover.lean) while keeping the input word and the histogram of the extended letters fixed. This brings the shared cost down to $nI(Z;Q)$ plus the cover cost. Each reader's private conditional entropy stays at most $nH(X_i\mid Q)$. All additive scores of the resulting randomized label word have their prescribed averages.
3. [Remove randomization](../Rati/Condensation/DeterministicFile.lean). Keep the two expected reference log losses fixed while selecting a sparse set of rows and bounding the shared entropy. Each input needs at least one row, and at most two extra rows are needed overall. Announce any ambiguous input by name and keep the old label everywhere else. This costs at most $\log 3$ extra. On such an input each reader already knows the answer.
4. For each of the three original reports, the entropy inside a class of probability $m$ is at least the empirical one-letter entropy times $n$ plus $\log m$. This follows by scoring the report word under the original iid law. Thus the comparison loses at most one class surprise. Recording the class costs another copy of its entropy. See [`type_cost`](../Rati/Condensation/HistogramCompetitor.lean).

The argument for removing randomization is independent of histograms. A family of $j$ private reports and $k$ decision tasks costs at most $\log(1+j+k)$ extra shared entropy. Each task can have its own loss, actions and decoder. The guarantee concerns that finite list under the specified law. To serve **all** bounded tasks relative to one finite experiment, preserve its joint probabilities with the state instead. The [deterministic experiment theorem](CONDENSATION_MINIMAX.md#the-file-can-be-deterministic) also allows an independent query after storage.

## Why the first-order fluctuations cancel

Write $X_0,X_1$ for the reports. Let $P$ have positive mass on its actual finite state space. At an optimal experiment with joint law $\nu$ of an extension and projection $p$ to the state, the [pinning theorem](../Rati/Condensation/BlockPinning.lean) gives

$$
H_\nu(X_i\mid Q)=H_P(X_i\mid X_{1-i})\quad(i=0,1).
$$

The three bills are equal in expectation. They can still respond differently to a change in frequencies. Bounding the maximum of three random sums directly can cost order $\sqrt n$.

The stronger fact is that we can balance both private **reference charges** at each state, using signed weights on the extension. Write

$$
b_i(w)=-\log P_\nu(X_i=X_i(pw)\mid Q=Q(w)),\qquad
t_i(z)=-\log P(X_i=X_i(z)\mid X_{1-i}=X_{1-i}(z)).
$$

There is a matrix $K$ whose rows project to point masses on the corresponding states, with

$$
PK=\nu,\qquad \sum_w K(z,w)b_i(w)=t_i(z)
\quad\text{for both readers and every state }z.
$$

[`optimal_lift`](../Rati/Condensation/OptimalLift.lean) proves this. At price zero ordinary conditional draws already work. The interesting step is the positive-price case.

### Why each reader can be adjusted independently

Join states that give either reader the same report. [Each optimal label occurs on exactly one connected component](../Rati/Condensation/OptimalComponent.lean), throughout that component. Pick two states with the same second report and two labels available at both. Transfer a small amount of mass from one label to the other in the first state and make the reverse transfer in the second.

The state law stays fixed. The joint law of the second report and the label also stays fixed. The change in the first reader's expected reference charge is the difference between the two states' charge differences.

Suppose **all** such differences vanished. For any two labels in one component, the difference of the first reader's log charges would be constant on every edge of the graph. On edges sharing the first report this is automatic. On edges sharing the second report it follows from the supposition. It is therefore constant across the component. The two conditional distributions would be proportional there, hence [equal by normalization](../Rati/Condensation/ChargeOffset.lean).

The label would teach this reader no more about its own report than the common component does. By pinning, the component would account for all the mutual information between the reports. This makes the optimum zero, contradicting the positive price. [`optimal_exchange`](../Rati/Condensation/OptimalExchange.lean) proves that a nonzero adjustment exists for each reader. [`Push.signed_lift`](../Rati/Condensation/SignedLift.lean) turns independent adjustments into a linear rule.

### From signed weights to an expected bound

For a changed law $R$, use $RK$ on the extension while its entries remain positive. Conditional entropy is bounded above by the corresponding expected reference charge. Its error is bounded by [a chi-squared discrepancy](../Rati/Condensation/ChargeRemainder.lean). Substituting both charge identities gives the same first-order term in all three bills. For example, writing $s_0,s_1,s_{01}$ for the original individual and joint surprises, the three terms after subtracting the original entropies are

$$
t_0-s_0=t_1-s_1=t_0+t_1-s_{01}=s_{01}-s_0-s_1.
$$

If an entry of $RK$ becomes nonpositive, the [same quadratic bound](../Rati/Condensation/LiftStability.lean) controls the price of falling back on a crude finite upper bound. The signed weights are only a proof device. The result is [`rate_tangent`](../Rati/Condensation/RateTangent.lean). For some score $\ell$ with $\mathbb E_P\ell=r(P)$ and some $B_P\ge0$, every $R$ supported on the original states satisfies

$$
r(R)\le\mathbb E_R\ell + B_P\sum_z\frac{(R(z)-P(z))^2}{P(z)}.
$$

No uniqueness or differentiability of the minimizing auxiliary is assumed. Now $\mathbb E\widehat P=P$ and the expected sum on the right is exactly $(|\operatorname{supp}P|-1)/n$. This gives the constant total bias bound.

## Where uniformity can fail in this proof

The exchange construction divides by a nonzero change of log charges. The [positivity estimate](../Rati/Condensation/LiftStability.lean) also uses the reference extension's atom masses. These quantities can enter $C_P$. The argument supplies no common bound on $C_P$ as the law varies. [Uniform agreement of near-optimal scores](CONDENSATION_UNIFORM.md#why-the-result-survives-disappearing-letters) does give a uniform $o(\sqrt n)$ estimate even along laws with vanishing probabilities. A uniform $O(\log(n+1))$ upper bound on the upward bias of $nr(\widehat P)$ would suffice for a uniform logarithmic archive. Even a large bias would only obstruct this comparison, since an archive can trade costs between different histograms.
