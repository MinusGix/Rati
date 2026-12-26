# What symmetry costs, and what concepts can share

Two readers see noisy versions of the same bit. They have to settle a disagreement. If we refuse to favor either reader or either bit value, can we still compress their common answer?

**Yes. Which symmetries we impose matters.** A private detail that is independent of the answer can help decide whose answer to keep. With multiple concepts, the way the answers fit together matters even when every individual answer has exactly the same law.

This continues [optimal noisy parity](NOISY_PARITY.md). All entropies are in nats. Write $h$ for binary entropy and $L=\log 2$. A shared record $S$ and private records must let each reader reconstruct its own report exactly. With the best private slots the maximum additive excess is

$$
\max\{a,b,I(X;Y)+a+b-H(S)\},\qquad
a=H(S\mid X),\quad b=H(S\mid Y).
$$

[TwoReader](../Rati/Condensation/TwoReader.lean) proves this reduction. Raw reports attain it. An arbitrary finite extension may supply the randomness. This is a **joint encoder** with access to both reports. Physical readers who must act separately need a protocol of their own.

## One bit and three kinds of symmetry

Let $B$ be fair and $C=B\oplus N$ with an independent flip of probability $0<p<1/2$. The reports are $X=(U,U\oplus B)$ and $Y=(V,V\oplus C)$ with independent fair masks, independent of the parities. Thus $I(X;Y)=L-h(p)$. The two symmetries of a binary answer are conditions on its probability $r(x,y)$ of returning one.

* **Reader exchange** requires $r(y,x)=r(x,y)$.
* **Parity complement** requires $r(\bar x,\bar y)=1-r(x,y)$, where the bar flips only the second raw bit. It preserves the mask.

A third choice is whether the mask names have meaning. Simultaneously exchanging the names of masks 0 and 1 while preserving both parities rules out a priority between the masks. Ignoring masks entirely also rules it out.

| Shared answer | Best cost in the indicated class | At $p=0.046$ |
|---|---:|---:|
| AND or OR, optimal at low noise with no symmetry constraint | $h(p)/2$ | 0.0932823161 |
| Both symmetries, a bit required, mask priority allowed | $[h(p/4)+h(3p/4)]/2$ | 0.1064190929 |
| Both symmetries, a bit required, no priority on disagreements | $h(p/2)$ | 0.1094954530 |
| Constant, invariant under every relabeling | $L-h(p)$ | 0.5065825484 |

The middle two rows are exact for the entire noise range. Strict concavity gives $h(p)/2<[h(p/4)+h(3p/4)]/2<h(p/2)$. A constant has a fixed output under complement. It is ineligible when the output must transform as a bit.

### How a private mask helps

On agreement return the common parity. On disagreement with unequal masks return the parity of the reader whose mask is 0. With equal masks toss a fair coin. Choosing mask 1 instead works equally well. The rule treats both readers and both parity values symmetrically. It breaks the symmetry between the two mask names.

For a reader with mask 0 the answer differs from its own bit with probability $p/4$. For mask 1 the probability is $3p/4$. The average error stays at $p/2$. The reader can now tell which trials are more reliable. This lowers conditional entropy even though the mask by itself says nothing about the underlying parity. For a zero-one decision about $S$ the best prediction is still the reader's own parity, with the same average loss as a fair tie.

Randomization is compulsory on equal-mask disagreements. Exchanging the readers there has the same effect on the input as complementing both parities. The probability of one must equal its own complement. The rule above needs a random answer on exactly $p/2$ of all trials. Requiring the same behavior for either naming of the masks forces a fair tie on every disagreement.

### Why even deliberate errors on agreements cannot help

[ParitySymmetry](../Rati/Condensation/ParitySymmetry.lean) and [ParityPrice](../Rati/Condensation/ParityPrice.lean) formalize the binary result. Write $A_{ij}$ and $T_{ij}$ for the chance of dissent from the **left** parity given masks $i,j$, respectively on agreements and disagreements. Complement removes dependence on the absolute parity. Reader exchange gives

$$
A_{ij}=A_{ji},\qquad T_{ij}+T_{ji}=1.
$$

In particular $T_{ii}=1/2$. The two conditional error rates are
$$
e_i=\tfrac12[(1-p)(A_{i0}+A_{i1})+p(T_{i0}+T_{i1})].
$$
The output is fair and both readers pay $a=[h(e_0)+h(e_1)]/2$. The total block pays $2a-h(p)$, so at the proposed optima the single-reader cost controls the maximum.

Each $e_i$ lies in $[p/4,1-p/4]$. Also $p\le e_0+e_1\le 2-p$ and $|e_0-e_1|\le 1/2$ since the off-diagonal agreement terms cancel. Hence $\delta_i=\min(e_i,1-e_i)$ satisfy $\delta_i\ge p/4$ and $\delta_0+\delta_1\ge p$. In the mixed case use $1-|e_0-e_1|\ge1/2$. Lower the two distances to sum to $p$ while keeping the floor $p/4$. This can only decrease entropy. Concavity puts the minimum at the endpoints $p/4,3p/4$. With fair ties on all disagreements each distance is already at least $p/2$.

The Lean converse even allows a larger shared record from which such a bit can be decoded. Extra private encoding cannot erase this entropy charge.

### What if the answer can name uncertainty?

Here is a separate mathematical result for a kernel that sees **only the two parities**. Allow any finite label set with a specified involution $\tau$, including fixed labels. Reader exchange preserves the label law. Complement pushes it forward by $\tau$. The exact price becomes

$$
\min\{h(p/2),L-h(p)\}.
$$

The fair tie and a constant attain the respective terms when the alphabet can be chosen freely. The spectral signed sum, which distinguishes both agreements and names disagreement, has $a=b=h(p)$ and $H(S)=h(p)+(1-p)L$. Its joint excess is $pL$ because on the disagreement label the two parities remain perfectly anticorrelated. That third label carries information about when to abstain, which this objective does not separately reward.

To prove the bound let $a=H(S\mid B)=H(S\mid C)$. Both conditional rows given $B$ are permutations of one another. Any label moved by $\tau$ has probability at most $1/2$ on disagreement by exchange and complement, hence at most $1-p/2$ in either row. If every atom obeys this row cap then $a\ge h(p/2)$. The two-entry vector $(1-p/2,p/2)$ concentrates as much probability as the cap permits.

Otherwise a fixed label exceeds the cap in both rows. Let $t<p/2$ be the probability of any other answer. This exceptional event is independent of $B$. Only there can $S$ convey information about $B$, so $I(S;B)\le tL$. Also $a\ge h(t)\ge tL$. Consequently $H(S)-2a=I(S;B)-a\le0$, and the total block costs at least $L-h(p)$. This proof leaves open what arbitrary fixed labels can buy when the kernel can also inspect masks.

## Multiple concepts can share a coin

Now take $m$ independent copies and ask for a word of $m$ shared bits. We restrict the encoder to parities, with $B$ uniform on the binary cube, $C=B\oplus D$ and independent noise word $D$ with iid Bernoulli-$p$ coordinates. Independent unused private masks can remain in the reports without affecting the calculation. The score still has two readers and one shared slot carrying the entire word. We charge the entropy of that **joint** slot.

Allow independent parity flips on any subset of coordinates, applied to both inputs and the answer. Exchange swaps the two readers as whole words. Exchanging them separately at each coordinate would be a stronger requirement and would eliminate the coupling we want to study.

Write $E=S\oplus B$ and $F=S\oplus C=E\oplus D$. Translation symmetry means the law of $E$ given the inputs depends only on $D$. Exchange says

$$
Q_d(e)=Q_d(e\oplus d),\qquad Q_d(e)=\Pr(E=e\mid D=d).
$$

Conversely any such family of distributions implements both symmetries by sampling $E$ and returning $B\oplus E$. Both errors are independent of each reader's own word since the input word is uniform independent of $(D,E)$. Also $S$ is uniform. Thus
$$
a=b=H(E),\qquad
\text{worst}=\max\{H(E),2H(E)-mh(p)\}.
$$

The objective is strictly increasing in $H(E)$. The independent fair ties already give $H(E)=mh(p/2)<mh(p)$, so for all the optima below the worst cost is $H(E)$.

### What is being saved?

For two coordinates the saving over the sum of their marginal error entropies is exactly $I(E_1;E_2)$. For $m$ it is $\sum_i H(E_i)-H(E)$, the total correlation of the errors. In a rule preserving each agreement, every marginal has the same error $p/2$. This makes joint structure the entire source of improvement over independent fair ties. The shared answers themselves remain independent fair bits. The dependence appears when asking what a reader still needs to learn.

For any word length there is a second accounting identity,
$$
2H(E)=H(D)+H(E\mid D)+I(E;F).
$$
Indeed $(E,F)$ and $(E,D)$ determine each other. Whenever $d\ne0$ each atom is paired with a different atom of equal probability, so $H(E\mid D=d)\ge L$. This gives a floor. For an upper bound use one fair coin to select the entire left or right word. Conditional on the coin, the left error is either zero or distributed as $D$. Hence $H(E)\le L+H(D)/2$. This selector preserves each agreement, so its marginal entropy bound also puts it below $mh(p)$.

Writing $T_m$ for the optimum yields
$$
\frac{mh(p)}2+\frac{1-(1-p)^m}2 L
\ \le\ T_m\ \le\ \frac{mh(p)}2+L.
$$
In particular the symmetric cost per bit tends to $h(p)/2$. This holds with or without the agreement constraint. The same bounds hold if we additionally require interchangeability of coordinates. This limit refers to a **required word of bits**. At high noise the one-bit unconstrained problem can do better by dropping the bit altogether.

[Bundle](../Rati/Condensation/Bundle.lean) checks the joint entropy identity, the strict saving criterion, the conditional coin bound and its conversion to a worst-score lower bound under explicit recovery, exchange and independence hypotheses. The cube specialization, upper bound, asymptotic conclusion and exact examples below are mathematical arguments.

### A finite search that includes randomized encoders

At $d=0$ a vertex of the allowed distributions chooses one deterministic word. Translating every output by that word normalizes it to zero without changing the score. For $d\ne0$ the pairs $\{e,e\oplus d\}$ partition the cube. An allowed distribution is a mixture of uniform distributions on these pairs. A vertex picks a single pair for each $d$ and uses a fair coin to choose the endpoint. If each agreement must be preserved, require $e$ to be supported on the 1s of $d$.

The unconditional error law is linear in these choices. Entropy is concave, so every mixture has cost at least the minimum vertex entropy. Strict concavity says a mixture of optimal vertices stays optimal only if their **labeled** error laws coincide. Equal entropy or equal sorted masses alone do not suffice. This is why averaging equivalent symmetry-breaking solutions can be expensive.

## Two bits have an exact solution

At each coordinate of agreement, keep the common value. On a single disagreement toss a fair coin. On a double disagreement take one answer from each reader, choosing the assignment with a fair coin. Equivalently, pick the entire assignment left-right or right-left once, before seeing the inputs.

This **split** rule gives error masses $(1-p,p/2,p/2,0)$ in order $00,01,10,11$. Its exact optimum for $0<p<1/2$ is
$$
T_2=h(p)+pL.
$$
The split rule wins even if competing rules may change agreeing bits. It never gets both bits wrong from the standpoint of either reader. Its errors cannot be independent since both marginal error probabilities are positive.

### Proof over all eight vertices

View the four possible errors as vertices of a graph. For each of the three nonzero differences choose one edge with that XOR difference. Two disjoint edges would have equal difference, so all selected edges meet pairwise. They form either a star or a triangle. Give each endpoint half the noise probability of its edge. Add the remaining mass $(1-p)^2$ at zero.

For either shape the multiset of incident probability sums is fixed. Entropy is smallest if the added mass goes to a vertex of largest incident sum. This follows by concentrating the two affected entries, or directly from concavity. For a star this places the center at zero and gives the whole-word selector. For a triangle the two heavier edges each have weight $p(1-p)>p^2$, so their common vertex should be zero. That gives exactly the split rule.

To compare them put $r=1-p$. The selector's entropy equals the joint entropy of the error and its coin minus the residual uncertainty of the coin. Only the zero error leaves the coin ambiguous, giving
$$
H_{\rm star}=h(p)+L-\tfrac{1+r^2}{2}h(1/(1+r^2)).
$$
To see $H_{\rm star}>T_2$, let $g(r)=(1+r^2)h(1/(1+r^2))/r$. Then $g(1)=2L$ and, setting $x=r^2$,
$$
r^2g'(r)=x\log(1+1/x)-\log(1+x).
$$
The right hand side vanishes at 0 by continuity and at 1. Its second derivative is $(x-1)/(x(1+x)^2)<0$ on the open interval, so it is strictly positive there. Thus $g(r)<2L$ as claimed.

### Decision value can reverse the ranking

Consider predicting the shared word from one report at $p=0.046$. For each of these rules the most probable error is zero, so copying the reader's own word is optimal under exact-word loss. Copying is also optimal for each bit under Hamming loss.

| Coupling | Joint cost in nats | Expected wrong bits | Probability of any error | Probability both wrong |
|---|---:|---:|---:|---:|
| Independent fair ties | 0.2189909060 | $p$ | $p-p^2/4$ | $p^2/4$ |
| One reader for both | 0.2187738573 | $p$ | $p-p^2/2$ | $p^2/2$ |
| One bit from each | 0.2184494025 | $p$ | $p$ | $0$ |

The entropy winner has the **highest** chance of at least one mistake and the **lowest** chance of two simultaneous mistakes. A controller requiring both readings to be right prefers the whole-word selector among these three. One that can tolerate a single fault prefers the split. This gives a test for concept reuse with identical marginal performance and genuinely different downstream value. The target here is $S$ given one report. Recovering the original source from $S$ is a distinct task.

### An exact switch when mistakes have a price

Add $\lambda\ge0$ nats per incorrect word to the worst-block score. Use the optimal prediction from the reader's report, so the extra term is $\lambda(1-\max_e\Pr(E=e))$. The optimum over the same symmetric two-bit kernels is

$$
\min\{T_2+\lambda p,\ H_{\rm star}+\lambda(p-p^2/2)\}.
$$

To see this, replace the score by its lower bound $H(E)$. Both $H(E)$ and the optimal error probability are concave in the error law. Their weighted sum therefore has a minimizing vertex. Within each graph shape, adding the zero-noise mass to the heaviest vertex simultaneously minimizes entropy and maximizes the largest atom. The two resulting rules both preserve agreements and hence attain the score lower bound.

The preferred rule switches from splitting to selecting a single reader at
$$
\lambda_*=\frac{2(H_{\rm star}-T_2)}{p^2}.
$$
At $p=0.046$ this is about **0.306668 nats per incorrect word**. Both rules minimize at equality. Mixing them strictly increases entropy because their error laws differ. This is an example where a specified decision value changes which coupling is optimal while each bit's marginal law stays fixed.

## Three and four bits, with certified finite comparisons

The [enumerator](../examples/parity_bundles.py) uses integer masses and rational enclosures for logarithms from [the earlier verifier](../examples/noisy_parity_bounds.py). The decimals below are rounded. Each winning spectrum's upper bound is strictly below the next lower bound before rounding. Counts refer to vertices with the zero-noise answer normalized as above.

| Bits | $p$ | Preserve each agreement? | Vertices | Winners | Optimal joint cost | With coordinate symmetry |
|---:|---:|---|---:|---:|---:|---:|
| 2 | 0.046 | Optional | 8 | 1 | 0.218449402488 | same |
| 3 | 0.046 | Optional | 16,384 | 1 | 0.326836790230 | same |
| 4 | 0.046 | Required | 131,072 | 4 | 0.434648338536 | 0.434648378305 |
| 4 | 0.49 | Required | 131,072 | 3 | 1.898753933345 | 1.928916156898 |

With three bits, keep agreements, split any two disagreements, and on **three** disagreements choose one whole reader. This last choice is a genuinely joint effect. It keeps the only possible error words at weights 0, 1 and 3. Splitting a triple would introduce a weight-2 error. It also shows why simply reusing the optimum for each pair can fail. On a triple disagreement no two-color assignment can take opposite sides on every pair.

For four bits we require agreement preservation to keep the search small. On $j$ disagreements there are $2^{j-1}$ unordered splits. Thus the search has $2^{6+8+3}$ vertices. The winners look quite different at the two tested noise rates.

* **Low noise.** Follow the three-bit rule up through three disagreements. On four disagreements split one distinguished coordinate against the other three. There are four equivalent choices. Each puts extra mass on a particular singleton error and its complement.
* **High noise.** Partition the coordinates into two pairs. Take the first pair from one reader and the second pair from the other, reversing their assignment on a fair coin. The three pairings have different supports. A two-bit error can occur only within one of the designated pairs.

These counts exhaust the minimizers since the respective orbits have four and three members with distinct error laws. Averaging them would strictly increase entropy. At both rates, demanding invariance under all coordinate permutations has a strictly positive price. With that constraint, a vertex chooses one smaller split size $k_j\le j/2$ for each weight $j$, then distributes the two sizes uniformly over the disagreeing positions. This leaves $1\cdot2\cdot2\cdot3=12$ possibilities. Both tests select $(k_1,k_2,k_3,k_4)=(0,1,0,1)$. At high noise this differs even from averaging the three optimal pairings.

These are results at two rational rates. Continuity and the strict gaps imply neighborhoods of both regimes and at least one change of optimizer between them. The [four-bit phase diagram](PARITY_PHASE.md) now locates the intervening transitions and solves two downstream decision costs throughout the agreement-preserving model. The unrestricted four-bit optimum remains open.

## A useful next experiment

Think of the error words as states and each noise pattern as a packet of probability that must be shared equally between two compatible states. Let $q$ be the resulting error distribution. Moving a small total mass $\epsilon$ from one allowed pair $\{u,v\}$ to another $\{u',v'\}$ for the same pattern has entropy derivative
$$
\frac12\log\frac{q(u)q(v)}{q(u')q(v')}.
$$
This is a necessary local test. At a minimum an occupied pair must maximize the product of the endpoint masses among alternatives for that pattern. Moving onto an unoccupied state gives an infinite positive one-sided derivative. This explains why local search can get stuck even with a very simple entropy function. Testing a whole reassignment can reveal a gain that no infinitesimal move detects.

The [phase diagram](PARITY_PHASE.md) penalizes simultaneous failures by adding $\lambda\,\Pr(|E|\ge2)$ to the joint entropy. That term is linear in the kernel, so the same vertex search applies. The lower envelope of straight lines in $\lambda$ shows exactly when a decision cost changes the preferred grouping.

For the spectral connection, the single-coordinate signed modes agree across all agreement-preserving rules. Compare the higher-order observables $(-1)^{E_i+E_j}$ instead. For the two-bit split their mean is $1-2p$, compared with $(1-p)^2$ for independent ties and $1-2p(1-p)$ for the whole-word selector. A learner monitoring only the marginal errors misses this distinction entirely.

## Reproduce

From the repository root, using the existing project dependencies and Python's standard library,

```sh
lake build Rati.Condensation examples
python3 -B examples/parity_bundles.py
```
