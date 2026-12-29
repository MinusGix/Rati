# Is the square root in the file or in the estimate?

Suppose we know how to optimize a record for any given law. We can count letters in a sample, solve that problem for the observed proportions and charge the resulting price. **When can fitting the price itself cost order $\sqrt n$? Does this force the file to be that much more expensive?**

The first question has an exact test. The answer to the second is no. Both results apply beyond any particular alphabet.

## An example with no storage penalty

Require the public file to reveal the state $Z$ at a uniformly sampled position. The labs need reports $X_0,X_1$ that are functions of $Z$. By the [disclosure formula](CONDENSATION_DISCLOSURE.md#when-is-the-instrument-itself-optimal) the optimum per sample is

$$
m(P)=H_P(Z)-\min\{H_P(X_0),H_P(X_1)\}.
$$

Keep the entire word. This single rule works at every law, retains the original statistical experiment, and pays **exactly** $nm(P)$ at every positive length. It has no adaptation penalty.

Now let $Z$ consist of two independent draws from an arbitrary positive law $p$ on a finite set. The two readers get the two projections. Let $\widehat P$ be the empirical **joint** law, fitted without imposing independence or equal marginals. When $p$ is nonuniform, there are $c>0,C$ independent of length with

$$
n\mathbb E_P m(\widehat P)-nm(P)\ \ge\ c\sqrt n-C
\qquad(n\ge1).
$$

Both original entropies are equal, so the sample chooses which estimated entropy to subtract. The two conditional surprises at the letter $(a,b)$ are $-\log p(b)$ and $-\log p(a)$. They disagree at some letter exactly when $p$ is nonuniform. For uniform $p$ the upward error is bounded. See [`iid_pair_gap_iff`, `state_gap_iff` and `state_archive`](../Rati/Condensation/FittingSeparation.lean).

More generally, take any deterministic target $D=s(Z)$ that reveals one of the reports. The test at a positive law uses just two quantities.

* The conditional entropies $H(D\mid X_0)$ and $H(D\mid X_1)$ must tie.
* The conditional surprises $-\log P(D\mid X_i)$ evaluated at the actual output and reports must differ on some letter.

If both hold, there is a square-root lower bound. Otherwise the total upward bias is bounded independently of length. This is [`label_gap_iff` and `label_bounded_iff`](../Rati/Condensation/FittingLabelTest.lean). The fixed label word attains the exact price either way. Full statistical reuse in the first example follows because the output there is the entire state.

## The test for any finite target

Fix a finite alphabet, two reports, an experiment and a nonnegative tolerance. Write $f(P)=m_K(P,t)$ for the [worst-bill price](CONDENSATION_DESIGN.md), allowing zero probabilities. Define the total fitting bias

$$
B_n(P)=n\mathbb E_P f(\widehat P)-nf(P).
$$

A **contact score** at $P$ is a real function $g$ on letters with $\mathbb E_P g=f(P)$ and, for some $C\ge0$,

$$
\mathbb E_Q g\le f(Q)+C\sum_{z:P(z)>0}\frac{(Q(z)-P(z))^2}{P(z)}
\quad\text{whenever}\quad Q\le\tfrac32 P.
$$

The last inequality between laws is coordinatewise. It keeps the comparison on the same face of the probability simplex. A score is a first-order lower estimate with a quadratic allowance.

[`design_criterion` and `design_dichotomy`](../Rati/Condensation/DesignCriterion.lean) give two mutually exclusive possibilities.

| What happens to contact scores? | Consequence for the total bias |
|---|---|
| At every law all contact scores agree on every positive-probability letter | For every $\varepsilon>0$ a single constant gives $B_n(P)\le\varepsilon\sqrt n+C_\varepsilon$ for **all** laws and lengths |
| Two scores disagree at one supported letter of one law | That **same fixed law** satisfies $B_n(P)\ge c\sqrt n-C$ for **all** lengths, with $c>0$ |

Thus a sequence of changing laws approaching the boundary cannot be the only reason for a square-root bias. The [lower bound on downward bias](CONDENSATION_WEIGHTS.md#what-this-says-about-the-empirical-optimum) and [general upper bound](CONDENSATION_DESIGN.md#where-the-square-root-enters) put these statements on the scale of the whole estimation error **in expectation**. A realized price can fluctuate even when its bias vanishes.

## Why the test works

* **Disagreement.** For two contact scores $g,h$ the difference $g-h$ is centered and has positive variance. Its iid sum has expected absolute value at least $c\sqrt n$, by a [second and fourth moment argument](../Rati/Learning/IndependentFluctuation.lean). The maximum of the two sums gains half their absolute difference over their average. Each contact pays only a bounded expected error. The [comparison on the whole support](../Rati/Condensation/FittingComparison.lean) uses that outside the specified neighborhood the squared discrepancy is already bounded away from zero. [`conflict`](../Rati/Condensation/FittingGap.lean) combines the estimates.
* **Agreement.** Every finite instrument admits [comparison scores](../Rati/Condensation/FittingEnvelope.lean). A sequence of almost optimal scores, scaled by the square roots of the letter probabilities, can only limit to a [contact on the surviving support](../Rati/Condensation/FittingIdentification.lean). Agreement forces all such limits to coincide. The [compactness argument](../Rati/Condensation/FittingCriterion.lean) gives a uniform bound even across changing supports.
* **A finite maximum.** For the label example only two linear upper estimates are needed. When they agree at the optimum, each inactive score has a strictly positive gap there. Completing a square converts this gap to a quadratic error. See [`finite_upper`](../Rati/Condensation/FittingFinite.lean).

## What transfers to storage?

Under agreement, [`uniform_design`](../Rati/Condensation/DesignCriterion.lean) gives uniform $o(\sqrt n)$ total overhead for the same [deterministic archive](CONDENSATION_DESIGN.md), including the simulator for the marked state and hidden refinements. In particular [ordinary condensation](CONDENSATION_UNIFORM.md) passes the test. The converse concerns the empirical optimum. The full-disclosure example shows why an operational lower bound needs to control the three **expected bills of the actual file** before taking their maximum.
