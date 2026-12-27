# Exact public observations for any finite source

Suppose that for one randomly selected position, you can make the public record and a desired signal simulate each other with errors tending to zero. **You can make both simulations exact, simultaneously on every small group of positions, at the same limiting price.** This holds for any two reports. Some transitions of the signal may be impossible. The state can contain features neither reader sees.

A striking case is silence. Whatever the reports, you can approach the unconstrained price while keeping the whole public record exactly independent of every preselected $k=o(n)$ states. The readers still recover their reports exactly with their private records. [The three-row example](../examples/Condensation.lean) in `CondensationExamples.Words` does this on a source where even the unconstrained price is strictly above its limit at every positive finite length.

At any requested finite signal’s own minimum price, a [square-root bound](CONDENSATION_ROOT_GENERAL.md) controls the extra cost for **every** length and inspection size. On an imperfect source it is sharp from triples onward whenever the signal is itself a minimizing forecast.

## The test uses just one draw

Let $Z$ have finite support with law $\mu$. Give the readers the reports $X=x(Z)$ and $Y=y(Z)$. Fix a finite channel $K$ from $Z$ to a label $T$. Choose a finite forecast $Q$ of $Z$ by a randomized rule. Measure its cost in nats by
$$
P_Z(Q) = I(Z;Q) + \max\left\{
  H(X\mid Q)-H(X),\
  H(Y\mid Q)-H(Y),\
  H(X\mid Q)+H(Y\mid Q)-H(X,Y)
\right\}.
$$
The three terms charge for the left reader, the right reader and the pair. When $Z$ contains more than the reports, [an exact chain rule](CONDENSATION_PROJECTION.md) isolates the extra information charge.

[`exact_iff_dominated` and `exact_iff_attainable`](../Rati/Condensation/ExactAttainable.lean) identify three descriptions of the same set of prices $v$.

1. **One draw.** Some $Q$ with $P_Z(Q)\le v$ can simulate $K$. This means there is a stochastic rule from the forecast to the label giving the right distribution in every state.
2. **One random position.** At every positive allowance in price and simulation error, all sufficiently large lengths admit a code meeting those allowances. The observer sees the whole public message and a uniformly sampled index. Simulation is in both directions between this observation and $K$ at the indexed state.
3. **Every small tuple.** Given any $\varepsilon>0$, there is a $\delta>0$ such that for all $1\le k\le\delta n$ one code at length $n$ has total excess at most $n(v+\varepsilon)$ and gives the exact observations below.

The source word is iid. The code may use a finite extension of this law. Both readers must recover their own full report words. The objective is the largest of the three entropy excesses. The allowance $\varepsilon$ concerns the price. It permits no error in recovery.

The public message $S$ determines a word of labels $T^n$. For **each** ordered tuple $J$ of at most $k$ distinct positions chosen in advance,

* given $Z_J$, the labels $T_J$ have the product channel $K^{\otimes |J|}$,
* given just $T_J$, a randomized rule can simulate the entire message conditional on $Z_J$.

The rule can depend on $J$. Unexamined states have their original iid law. The theorem does not require independence across the whole label word. Choosing positions after reading the message can change the distribution of the chosen states.

[`Push.exact_iff_posterior`](../Rati/Condensation/ExactPosterior.lean) gives a useful way to certify a code. Check that each $T_J$ has the intended product marginal. Then at each realized message $s$, check
$$
\Pr[Z_J=z_J\mid S=s]
=\prod_{i\in J}\Pr[Z=z_i\mid T=T_i(s)] .
$$
The factors on the right come from one use of the requested channel. This is necessary and sufficient. For a constant label it says exactly that the selected states keep their original law.

[Information at the minimum](CONDENSATION_CUTOFF.md#what-a-loss-of-information-costs) identifies when the requested label itself is a minimizing forecast. On every imperfect source, a fixed loss of information costs at least order $k\log(en/k)$ extra nats for exact observations through $2\le k\le n$.

## A whole region, including its boundary

Allow a worst-row total variation error $a\ge 0$ in simulating $K$ from $Q$. You can select **one** channel $L$ on the original label alphabet with
$$
\max_z \operatorname{TV}(K_z,L_z)\le a
$$
and meet the exact tuple guarantee for $L$. You can hold $L$ fixed as the price allowance shrinks. In particular, at a uniform position both directions of simulation between the code and $K$ meet $a$ itself. The row bound compares one use of $K$ and $L$. A tuple has its own product channels.

* [`region_iff_exact` and `region_iff_sharp`](../Rati/Condensation/ExactRegion.lean) give both converses. [`exact_masks_iff` and `masked_iff_sharp`](../Rati/Condensation/ExactRegion.lean) allow independent private masks of arbitrary finite laws and sizes varying with length. The target is still about the original state.
* [`least_price`, `least_error` and `closest`](../Rati/Condensation/ExactFrontier.lean) show that the least limiting price at fixed tolerance and the least tolerance at any feasible budget are attained in the one-draw test. A closest $L$ attains the latter even if allowed another randomized rule to simulate $K$.
* [`floor_attained`](../Rati/Condensation/ExperimentFloor.lean) redraws the state within its report pair. This reaches the unrestricted [limiting price](CONDENSATION_BLOCKS.md) with no hidden information charge. [`exact_blank`](../Rati/Condensation/ExactFrontier.lean) then gives silence.

The [finite optimization](CONDENSATION_EXPERIMENTS.md#the-finite-optimization-behind-the-result) bounds the size of $Q$. The proof gives existence of finite codes. It makes no algorithmic efficiency claim.

## How to make a whole message safe to inspect

The converse follows already from one random position. Reveal the earlier states along with the message and position. The resulting forecast can do everything the message can do, and the chain rule bounds its price. [Compactness](../Rati/Condensation/ExperimentRegion.lean) takes care of limits. The work is in the other direction.

1. **Separate the information that has to be public.** Include the randomness of the readout in the forecast so that $T$ is determined by $Q$. Split the joint support into the [common parts of state and label](../Rati/Condensation/TapeComponents.lean). Both variables determine the component. Publishing its name agrees with the intended signal. Within each component any two states are linked by a path of states sharing possible labels.
2. **Represent each component by independent random inputs.** One input chooses the label. With the second, [redraw within the label and then within the resulting state](../Rati/Condensation/TapeBridge.lean). Keep the fine forecast from the first redraw. The public input gives exactly the desired state posterior. [The entropy charges](../Rati/Condensation/TapePresentation.lean) average to the original $I(Z;Q)$ and conditional report entropies, including the cost of the component.
3. **Keep the short marginals exact.** [Trim likelihoods](../Rati/Condensation/TapeTrim.lean) first for the public input, then conditionally for the private one. Use [short weighted lists](../Rati/Condensation/TapeSparse.lean) that satisfy the prescribed moment constraints. [Sample rows](../Rati/Condensation/TapePlan.lean) so the full state law has only a small error. All tests of at most $k$ positions already have zero error.
4. **Repair the full law.** [Decompose the remaining error](../Rati/Condensation/TapeInteraction.lean) into terms centered in at least $k+1$ positions. [Transfer mass along the paths](../Rati/Condensation/TapeTransfer.lean) inside each component. Each transfer stays within a possible label. Centering keeps every required short marginal unchanged even conditional on the public row. A [reserve](../Rati/Condensation/TapeReserve.lean) keeps the corrected weights nonnegative. This step handles zero transitions without introducing forbidden outputs.
5. **Reassemble the code.** Average over component words. Check [the posterior formula](../Rati/Condensation/TapeViews.lean) for every public row and [the entropy bounds](../Rati/Condensation/TapeCost.lean) for both readers. The [allowance](../Rati/Condensation/TapeBudget.lean) tends to zero as $k/n$ tends to zero.

[Noisy parity](CONDENSATION_EXACT.md) admits a particularly simple one-draw test at its limiting price. It also has [matching bounds on the extra price at finite length](CONDENSATION_PRICES.md). At the unconstrained price, the [sharp cutoff](CONDENSATION_CUTOFF.md) extends to **every imperfect source**. Even conditional independence alone through a fixed positive fraction of positions would cost strictly more per position. For a perfect source the common part itself works on the whole word at zero price. The [fixed-fraction test](CONDENSATION_LABELS.md) determines exactly which other labels work on a positive fraction. It also quantifies the cost of switching between informative signals of equal decision value.
