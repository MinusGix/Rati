# Many pairs and one shared description

Suppose the encoder sees $n$ independent copies of a finite pair $(X,Y)$. The two readers each want their entire word back, exactly. How large is the smallest worst excess $V_n$, **per pair**? All entropies use nats. Here $V_n$ denotes the total, so the quantity of interest is $V_n/n$.

For two fair bits disagreeing with probability $p$, the limit has a short expression,

$$
V_\infty(p)=h(p)-(1-p)h\!\left(\frac{p}{2(1-p)}\right)-p\log 2.
$$

At the [one-pair crossing](PARITY_PEAK.md) this is about $0.06465$ nats per pair, versus $0.21897$ even with the best independent masks for one pair. The saving comes from sharing a description across positions. The readers still recover every bit.

For this binary source and $0<p<1/2$, the [unrestricted total](CONDENSATION_LENGTH.md) satisfies $V_n=nV_\infty+\Theta_p(1+\log n)$. The same bounds work with arbitrarily large independent private masks.

What if the designer is never told $p$? [One table per length](PARITY_ARCHIVE.md#one-table-for-every-noise) works for every $p$ and all finite independent private mask laws. It stays within $5+\frac12\log2+\frac92\log(n+1)$ nats of $nV_\infty(p)$ in total, predicts either word at mean error at most $p$ and preserves every experiment about the unknown noise exactly.

**The general result.** Either a perfect model exists already for one pair, or the per-pair limit $r$ is positive and **strictly below the cost at every finite length**. Even if the two readers can choose their own arbitrarily large independent private masks for a fixed length, a sufficiently long unmasked block beats all those choices. This is a statement about eventual improvement. It leaves the order of adjacent lengths open.

**One table before the law is known.** For any fixed finite report alphabet, [a single deterministic encoder per length](CONDENSATION_UNIVERSAL.md) approaches $r$ uniformly over all joint laws, including those with missing pairs. Its shared record alone can reproduce the full sample law exactly. For every fixed law, the total excess above $nr$ is [at most logarithmic](CONDENSATION_ADAPTATION.md). The same table has a [uniform $o(\sqrt n)$ bound](CONDENSATION_UNIFORM.md) when the law can change with $n$. Both bounds include the cost of the histogram.

Already at [length two](CONDENSATION_TWO.md), an explicit code with identical, independent binary masks beats the unrestricted single-pair optimum in cost per pair and both forecasts.

For the [cost of improving prediction](CONDENSATION_PREDICTION.md), vary the desired bit error. The resulting curve includes the unconstrained limit here. It also describes the effect of capping conditional entropy and gives a positive gap at every fixed length and positive error budget.

**Verification boundary.** Lean checks the [limit](../Rati/Condensation/BlockLimit.lean), [finite covering bound](../Rati/Condensation/BlockUpper.lean), [pinning](../Rati/Condensation/BlockPinning.lean), [strictness](../Rati/Condensation/StrictBlock.lean) and [uniform mask comparison](../Rati/Condensation/BlockGap.lean) for all finite pairs. The [worked example](../examples/Condensation.lean) covers three rows with a missing corner and the original parity experiment. The [binary formula](#the-binary-formula), [peak](#the-maximum-moves) and [prediction interval](#what-can-be-predicted-from-the-message-alone) have direct Lean proofs. The connection with the operational Gray–Wyner region uses the external coding theorem cited below.

## The same charge in all three coordinates

For a shared label $S$ write

$$
T(X,Y;S)=\big(I(Y;S\mid X),\,I(X;S\mid Y),\,I(X;Y\mid S)\big).
$$

This is the tension vector of [Vinod M. Prabhakaran and Manoj M. Prabhakaran, Definition 2.2](https://arxiv.org/pdf/1206.1282#page=3). The [two-reader theorem](../Rati/Condensation/TwoReader.lean) makes it enough to use the original reports as private records. For this choice **the vector of excesses is exactly**

$$
T(X,Y;S)+H(S\mid X,Y)(1,1,1).
$$

The first two entries simplify to $H(S\mid X),H(S\mid Y)$. The third is their sum plus $I(X;Y)-H(S)$. These statements hold for a shared label on any finite extension. The charge vanishes exactly when the label is determined by the reports on the support. See `objective_eq_tension` and `tension_eq_iff`.

There is a second useful reading of the same identity. Set $i_X=I(S;X)$ and $i_Y=I(S;Y)$. Then the largest excess is

$$
H(S)-\min(i_X,i_Y)+[I(X;Y)-\max(i_X,i_Y)]_+.
$$

The least informed reader sets the first cost. A surcharge applies if even the better informed reader gets less than $I(X;Y)$. [`objective_eq_gained` and `tied_iff`](../Rati/Condensation/TwoReaderTension.lean) give this formula and the equal-information criterion for a three-way tie. Neither condition assumes binary observations.

## The many-pair limit

For a finite auxiliary $Q$ with any joint law extending the pair, put

$$
A=H(X\mid Q),\qquad B=H(Y\mid Q),\qquad C=I(X,Y;Q).
$$

Define $D(A,B,C)$ as the largest of $A+C-H(X)$, $B+C-H(Y)$ and $A+B+C-H(X,Y)$. These three gaps are precisely $T(X,Y;Q)$. Then

$$
\lim_{n\to\infty}\frac{V_n}{n}
=r=\min_Q \|T(X,Y;Q)\|_\infty
=R_0(H(X\mid Y),H(Y\mid X))-I(X;Y),
$$

where $R_0(a,b)$ is the smallest common rate in the lossless Gray–Wyner region at private rates $a,b$. The [Gray–Wyner region and its affine relation to tension](https://arxiv.org/pdf/1206.1282#page=12) give the rate interpretation. Here is a derivation for this particular objective.

**Lower bound.** For any block label $S$, choose $K$ uniformly from the $n$ positions, independently. Take $Q=(K,S,X_{<K},Y_{<K})$ and consider the pair at position $K$. The chain rule and independence give

$$
C=I(X^n,Y^n;S)/n\le H(S)/n,\qquad
A\le H(X^n\mid S)/n,\qquad B\le H(Y^n\mid S)/n.
$$

In [`tensor_lower`](../Rati/Condensation/BlockLower.lean), dropping the past of the other word can only increase conditional entropy. Each rate gap is therefore bounded by the corresponding excess per pair. This includes stochastic labels and arbitrary private records.

**Upper bound.** [A finite cover](#a-finite-covering-argument) attains the three entropy bounds $nA,nB,nC+O(\log n)$ simultaneously. The private records are the original words, so the error probability is exactly zero at every length. [`block_lower`](../Rati/Condensation/BlockLower.lean) and [`block_upper`](../Rati/Condensation/BlockUpper.lean) sandwich the optimum. Lean takes the limit directly from these estimates.

### Why the private rates are pinned

An optimizer exists. Let $N$ be the number of atoms in the positive source space. Each auxiliary value indexes a posterior law on that space. Keep the barycenter of these laws and the average conditional entropies of the two reports fixed, while maximizing the average joint conditional entropy. This weakly reduces every gap. [Sparsification](../Rati/Condensation/MixtureEntropy.lean) needs only $N+2$ posterior laws, because their total mass replaces one redundant probability. Optimize over the resulting compact probability table, then discard its zero entries. [`singleRate_attained`](../Rati/Condensation/AuxiliaryMinimum.lean) also bounds the number of positive rows of the extension by $N(N+2)$. The $N+2$ bound is on the auxiliary alphabet in the formula for $r$. A message for an entire word can have more values.

**Every minimizer ties all three coordinates.** To see why, consider the three elementary descriptions.

| Send | $I(Y;Q\mid X)$ | $I(X;Q\mid Y)$ | $I(X;Y\mid Q)$ |
| --- | --- | --- | --- |
| $Y$ | $H(Y\mid X)$ | 0 | 0 |
| $X$ | 0 | $H(X\mid Y)$ | 0 |
| Nothing | 0 | 0 | $I(X;Y)$ |

If one coordinate is below the maximum, occasionally use the corresponding row, including the independent choice in the auxiliary. The new coordinates are weighted averages. Every coordinate at the old maximum decreases, and the one with slack stays below it for a small enough change. When the maximum is zero, nonnegativity gives the tie directly.

Write $I=I(X;Y)$. [`pinned_iff`](../Rati/Condensation/BlockPinning.lean) gives the resulting formula

$$
r=\min_{Q:\ I(X;Q)=I(Y;Q)=I}\ I(X,Y;Q)-I.
$$

The same minimum results if we ask only for $H(X\mid Q)\le H(X\mid Y)$ and $H(Y\mid Q)\le H(Y\mid X)$. Indeed each gap is then at most $C-I$, and at a minimizer both inequalities bind. This proves the private-rate description directly. Identifying this finite information minimum with the operational Gray–Wyner region uses the cited coding theorem. The condensation proof does not require that identification.

### A positive limit or a perfect pair

If $r=0$, a minimizing $Q$ gives neither reader any new information about the other. Thus $P(Q\mid X,Y)=P(Q\mid X)=P(Q\mid Y)$ on the support. Each posterior probability is readable by both readers. [`given_part`](../Rati/Condensation/AgreementEntropy.lean) applies Rati's [agreement theorem](../Rati/Condensation/CommonKnowledge.lean) to each event $Q=q$. The common part $Z$ of the reports therefore has the same posterior.

Now $H(Z)\ge I(Z;Q)=I(X,Y;Q)=I(X;Y)$. Sending $Z$ gives zero excess on each reader and joint excess $I(X;Y)-H(Z)\le 0$. Conversely a perfect one-pair model forces $r=0$. [`vanishing_iff`](../Rati/Condensation/BlockZero.lean) makes the original [finite test for perfection](CONDENSATION.md) a test for vanishing block cost as well.

### Why every finite length loses when perfection fails

For any one-pair shared message, its objective exceeds its largest tension by precisely the hidden entropy. Suppose it attained $r>0$. It would have zero hidden entropy and all three coordinates would tie at $r$. The first reader could not determine the label, since $H(S\mid X)=r$.

Choose two atoms with the same $X$ and different labels. With probability $t$, change the second atom's label to the first one's. The original distribution of labels conditional on $X$ gives a finite log loss even for the changed atom, so $H(S'\mid X)$ increases by at most $O(t)$. Yet $H(S'\mid X,Y)$ is at least $m t\log(1/t)$, where $m>0$ is the mass of the changed atom. The first tension drops by that amount up to an $O(t)$ term. The second grows by at most $O(t)$ by conditioning on the independent switch. The joint coordinate also grows by at most $O(t)$ since $H(S')\ge(1-t)H(S)$.

Finally time-share with sending $Y$, for a sufficiently large constant times $t$ of the trials. Both of the last two coordinates fall below $r$, and the first still has a strict saving for small $t$. This contradicts optimality. [`randomize`](../Rati/Condensation/RandomizedLabel.lean) and [`improve_label`](../Rati/Condensation/StrictBlock.lean) give finite inequalities for the argument. The rate of a group of $n$ independent pairs is exactly $nr$ by `singleRate_words`. Applying strictness to the grouped pair proves $V_n>nr$ for every $n>0$.

### How much private masks can save

The [first length at which any saving is possible over silence](CONDENSATION_SILENCE.md) depends on the smallest report probability. Once a word beats silence, every longer word can too for fixed mask laws. At $p=0.499$ the first such length is 19 without masks and 18 with one fair private bit per reader per word.

Give each reader an extra finite mask independent of both words and the other mask. Let $W_n$ be the optimum with these masks. The encoder can ignore them and store them privately. Conversely removing them can only decrease the tension of any auxiliary. [`masked_limit`](../Rati/Condensation/BlockMasks.lean) therefore gives $W_n/n\to r$ even when both alphabets and both laws change with $n$. The [general result](../Rati/Condensation/BlockRefinement.lean) allows any finer observations revealing the original reports and sharing no extra mutual information.

There is a quantitative improvement. For $r>0$, put $D=H(X\mid Y)+H(Y\mid X)$. Then

$$
0 < \frac{r}{r+D}(V_n-nr) \le W_n-nr \le V_n-nr,\qquad n>0.
$$

The same calculation gives exact pinning and a stability estimate. Let $v$ bound the refined objective and $u$ be any tension coordinate of its label on the original pair. Let $c$ be the corresponding nonzero entry of the elementary descriptions table above, allowing $c=0$. Use the original label with weight $b<r/v$ and the elementary description otherwise. The other two coordinates fall strictly below $r$, so $bu+(1-b)c\ge r$. Taking $b$ up to $r/v$ gives

$$
r(v-u)\le(v-r)c.
$$

[`tension_slack`](../Rati/Condensation/BlockPinning.lean) proves this for all three coordinates, including $v=r$ and $r=0$. In particular, exact pinning follows at $v=r$.

Write $a,b$ for the two private tension coordinates. By the joint identity, $a+b+H(S\mid X,Y)=I(X;Y\mid S)-I(X;Y)+H(S)$. Refining the reports can only increase this quantity at fixed mutual information, and it is at most $2v$ after refinement. Thus the hidden entropy on the original reports is at most $(v-r)D/r$. Using the same label on the original pair costs at most $v$ plus this hidden entropy. Apply the resulting inequality to words, where $r$ and $D$ both scale by $n$.

[`masked_gap` and `eventually_beats_all_masks`](../Rati/Condensation/BlockGap.lean) give a cutoff for the long word that is independent of the shorter word's mask choices. Compare the quite different [one-pair threshold](PARITY_ONSET.md).

## A finite covering argument

One can get an explicit upper bound without taking a coding theorem as a black box. Here the only sampling in the encoder is an auxiliary on a finite extension.

**[Covering lemma](../Rati/Condensation/GreedyCover.lean).** Draw $w$ from a finite law $P$. Give each $w$ a nonempty set of acceptable labels of positive total probability $r_w$ under a reference law $\pi$ on $M$ labels. There is a deterministic acceptable choice $s(w)$ with

$$
H(s)\le \mathbb E[-\log r_w]+1+\log\log(1+M).
$$

Choose the label covering the greatest remaining mass $m_j$ at each step $j$. Assign it to those newly covered points. Let $R_j$ be the sum of $P(w)r_w$ over points still uncovered just before this step. Averaging over $\pi$ shows $m_j\ge R_j$. A used label cannot cover another point later. For any $\epsilon>0$,

$$
\mathbb E\frac{r_w}{P(s=s(w))+\epsilon}
=\sum_j\frac{R_j-R_{j+1}}{m_j+\epsilon}
\le\sum_j\log\frac{R_j+\epsilon}{R_{j+1}+\epsilon}
\le\log(1+1/\epsilon).
$$

Apply concavity of the logarithm. Replacing $m_j+\epsilon$ by $m_j$ in the expected negative log costs at most $\sum_j m_j\log(1+\epsilon/m_j)\le M\epsilon$. Take $\epsilon=1/M$.

**Apply it to the words.** Realize the reports and $Q$ on an extension with $m$ positive atoms and $k$ possible labels. Let $Z=(X^n,Y^n)$ and let $T$ count the occurrences of each of the $m$ atoms in the sampled word. A candidate label word is acceptable if some outcome with this same $(Z,T)$ uses it. Take the marginal law of $Q^n$ for the trials. If $r(Z,T)$ is the chance of an acceptable word, then

$$
\mathbb E[-\log r(Z,T)]\le I(Z,T;Q^n)\le nC+m\log(n+1).
$$

For the first inequality restrict the trial law to the acceptable set and normalize. The difference between the mutual information and the expected charge is the average relative entropy from the true conditional law to this normalized trial law. The second inequality counts possible histograms. See [`Cover.reassign`](../Rati/Condensation/CoverInformation.lean).

Use the covering lemma to choose $S$. For each label word $s$, predict $X^n$ with the product of the single-letter laws $P_{X\mid Q=s_i}$. The realized log loss agrees **exactly** with the log loss using $Q^n$ because the counts and the observation word agree. Its expectation is $nA$. Conditional entropy is at most this expected log loss. Likewise $H(Y^n\mid S)\le nB$. In fact [`word_cover`](../Rati/Condensation/WordCover.lean) does this simultaneously for every report determined by the pair. Keeping the raw words in the private slots gives

$$
V_n\le nD(A,B,C)+m\log(n+1)+1+\log\log(1+k^n).
$$

At a minimizer use $m\le N(N+2)$ and $k=N+2$ for a uniform bound. [`block_bounds` and `block_limit`](../Rati/Condensation/BlockLimit.lean) check both the finite estimate and convergence after division by $n$.

## The binary formula

For $0<p<1/2$, start with a fair bit $Q$. Given $Q=b$, put mass $1-3p/2$ on $(b,b)$ and $p/2$ on each other cell. The law of $(X,Y,Q)$ is symmetric under all permutations. Any pair consists of fair bits disagreeing with probability $p$. In the encoder direction the rule is simple.

* On disagreement choose a fair bit.
* On agreement copy the common bit, flipping it with probability $d=p/(2(1-p))$.

This already satisfies the pinning equations. Its cost in the limiting problem is $H(Q\mid X)-H(Q\mid X,Y)=h(p)-(1-p)h(d)-p\log 2$. Sending the bit literally would add back all of $H(Q\mid X,Y)$. The cover uses eight source atoms and two labels, so for every $n>0$ the [finite bounds](../Rati/Condensation/ParityBlockLink.lean) are

$$
0<V_n-nr(p)\le 8\log(n+1)+1+\log\log(1+2^n).
$$

### Why no other auxiliary does better

Here is the direct proof of [the binary rate and all equality cases](../Rati/Condensation/ParityBlockRate.lean). Put

$$
t=\frac{1-p}{p},\qquad \lambda=\frac{\log(2t-1)}{2\log t},\qquad
g=t^{-\lambda},\qquad C=2p^{2\lambda-1}.
$$

For any posterior law of the pair, let $u,v$ be its two marginals. The table
$D_{ij}=g^{[i\ne j]}u_i^\lambda v_j^\lambda/C$ has total mass at most one. To see this, the matrix with diagonal one and off-diagonal $g$ is positive definite. Thus [it suffices to bound the sum for equal marginals](../Rati/Condensation/ParityBlockKernel.lean). Write $z$ for their minority probability and $x=\tfrac12\log((1-z)/z)$. The derivative of the sum with respect to $z$ has the sign of

$$
g-\frac{\sinh((2\lambda-1)x)}{\sinh x}.
$$

[The ratio increases strictly with $z$](../Rati/Condensation/ParityBlockShape.lean). The derivative vanishes at $z=p$, where the sum equals one. Both the diagonal reduction and this maximization are strict away from their equality cases.

The [log loss of the table](../Rati/Condensation/ReferenceEntropy.lean) bounds joint entropy from above. Average this over the auxiliary to obtain

$$
H(X,Y\mid Q)\le\lambda\big(H(X\mid Q)+H(Y\mid Q)\big)+\log C-p\log g.
$$

Use this in the [weighted average of the three tension coordinates](../Rati/Condensation/ParityBlockFace.lean) with weights $1-\lambda,1-\lambda,2\lambda-1$. All are positive and sum to one. The conditional entropies cancel, leaving the value of the symmetric triple as a lower bound. Equality forces every positive posterior to be exactly one of the two tables at the start of the section.

Consequently **every optimal auxiliary can be reduced to a fair bit without changing a single posterior probability of the source pair**. The [decoder](../Rati/Condensation/ParityBlockDecoder.lean) picks the distinguished diagonal cell. The extra labels cannot help predict either bit. Both Bayes errors equal $p$.

**Connection to Gray–Wyner.** A separate way to get the value is to specialize [Lei Yu, Theorem 1 and equation (4)](https://arxiv.org/pdf/2212.14696#page=3). In bits use $\alpha=\beta=1-h(p)/\log 2$. The two inverse entropies are $a=b=p$, in region $\mathcal D_1$ since $2p(1-p)\ge p$. Convert the common rate to nats, then subtract $\log 2-h(p)$. The Lean proof above uses only the finite inequalities.

### The maximum moves

Set $z=2(1-d)$. The derivative is $r'(p)=-\tfrac12\log((2-z)z^3)$. The equation for its zero factors as

$$
(2-z)z^3-1=-(z-1)(z^3-z^2-z-1).
$$

As $p$ increases from zero to $1/2$, $z$ decreases from two to one. The unique interior root is the [tribonacci constant](https://oeis.org/A019712) $\tau$. Thus the [unique maximizing crossover and its cost](../Rati/Condensation/ParityBlockPeak.lean) are

$$
p_{\rm block}=\frac{1}{1+\tau^3}\approx0.13846076583324573,\qquad
r(p_{\rm block})=\log\frac{\tau(3-\tau)}{2}\approx0.065265365236254.
$$

This is strictly earlier than the one-pair peak at $p_\star$. [Checked enclosures](../Rati/Condensation/ParityBlockNumbers.lean) also give $0.06465465103977<r(p_\star)<0.06465465103978$.

## What can be predicted from the message alone?

The auxiliary used for a converse includes the earlier source pairs. A new user sees only the shared message $S$. This difference matters even if the user can inspect the **whole** message to predict each bit. Let $e_X,e_Y$ be the minimum expected fractions of bit errors, with a separate decoder allowed for each word.

**A lower bound.** If the actual worst excess per pair is at most $r(p)+\varepsilon$, then for either word

$$
e_i\ge p-\frac{\log 2-h(p)}{r(p)\log((1-p)/p)}\varepsilon.
$$

The [quantitative pin](../Rati/Condensation/BlockStability.lean) bounds how much the private conditional entropies can fall. Apply the tangent to binary entropy at $p$ to the error of each guess and sum. [This bound](../Rati/Condensation/ParityDecoderBound.lean) permits arbitrary finite extensions, independent private masks and any exactly decodable choice of private records.

**Attaining the lower endpoint.** The cover preserves [every additive loss](../Rati/Condensation/WordCover.lean) of the two reports and the chosen letter. Counting disagreements gives expected error $p$ for both words when reading the shared word literally. The best decoder could do better at finite length, but the lower bound forces both errors to approach $p$.

**Hiding the orientation.** Start with any code and take one hidden independent coin for the entire block. If it comes up heads, complement both source words and leave the shared message unchanged. The source law stays the same. Use the new words themselves as private records. [The worst excess increases by at most twice the coin entropy](../Rati/Condensation/ParityWordFlip.lean). With a fair coin, each individual bit is exactly fair given the entire message. Starting with an exact length-$n$ minimizer gives this property within **two bits for the whole block**, for every $n$. The message can still carry information about relations among bits.

With head probability $a\in[0,1/2]$ the error of every prediction rule changes from $e$ to $a+(1-2a)e$. Use $a=(t-p)/(1-2p)$ in the informative construction. Thus every $t\in[p,1/2]$ is achievable by both readers simultaneously at the limiting cost. [`limit_error_iff`](../Rati/Condensation/ParityWordDecision.lean) quantifies over every tolerance and all sufficiently large lengths. It describes asymptotically optimal codes. The [full two-reader result](CONDENSATION_DECISIONS.md#why-the-two-prediction-errors-agree) rules out distinct limiting errors. The [general theorem](CONDENSATION_DECISIONS.md) handles every finite list of additive decision problems at any budget. What exact finite minimizers predict along a sequence of increasing lengths remains open.
