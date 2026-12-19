# What can we decide when both worlds have infinite value?

A rescue changes one person's welfare from zero to one. There are infinitely many other happy people either way. Now change the offer. The rescue program runs forever, helping one person today, costing another just as much tomorrow, then repeating. Finally, suppose all the beneficiaries are independent runs of the same computation.

The first problem asks whether we can preserve a known difference. The second asks whether time supplies a morally relevant order. The third asks what we were counting. A rule that answers the first can quite reasonably hesitate on the others.

**My starting proposal is to keep a record of how the difference between actions depends on the description of the world.** Compare the actions whenever the record warrants it. Require a reason to discard distinctions such as order, distance, causal independence or novelty. The same discipline applies to a theory that insists on retaining those distinctions.

[Comparing histories before counting](HISTORY_ORDER.md) develops the weaker assumptions behind this proposal. It uses constant and alternating streams to separate unanimity, bargaining, the choice of horizon and dependence on the past.

The [symmetry argument](#2-why-a-complete-answer-can-cost-too-much) explains why some questions have to stay open if we keep other judgments. The [perturbation example](#5-perturbation-theory-for-a-future-with-dates) and [copy experiment](#6-copies-similarity-and-the-physics-of-the-description) show how to find which assumption would decide them. The [comparison table](#8-which-rules-would-i-use) summarizes where I would use each rule.

[InfiniteEthics.lean](../Rati/Bridge/InfiniteEthics.lean) checks the results identified by Lean names below. The choice of comparisons, the perturbation calculations and the interpretation of minds are analysis. The framework works for any family of real scores on probes, including nonlinear scores on histories. It does assume we can supply such probes. A preference over completed infinite histories need not come with them.

## 1. Could the finite cases already be underspecified?

Suppose I know your ranking of **every** pair of finite streams, with zeros appended forever. You always prefer the larger sum, and equal sums tie. Here are two extensions to bounded streams.

* Compare cumulative differences at all sufficiently long horizons, allowing an arbitrarily small error.
* Take geometric weights closer and closer to one. Make the same comparison of the weighted differences.

They agree on every one of your answers. Give them the difference stream $(1,-1,1,-1,\ldots)$. The first sees cumulative differences $1,0,1,0,\ldots$ and strictly prefers the program under the weak relation in Section 3. The second sees a limiting gain of $1/2$. Now subtract a **one-time** cost of $1/4$ from the program. Cumulative differences alternate between $3/4$ and $-1/4$. The first rule leaves the options incomparable. The second still recommends the program. No further question about a finite stream of known duration can distinguish these extensions.

There is a deeper obstacle to learning the answer by approximation. With the topology of agreement on longer and longer prefixes, the stream with a single unit at date $n$ approaches the zero stream. A real score giving that unit the same positive value at every date cannot be continuous at zero. Calling the distant tail negligible in this topology already has ethical content.

It helps to distinguish four diagnoses.

| Observation | What we have learned | What could change it |
|---|---|---|
| Both totals are $+\infty$ | This representation lost the difference | Compare matched effects before aggregating |
| Two extensions fit every finite case | The data leave a principle open | Ask about order, postponement or limiting risk |
| The axioms entail a contradiction | Even a fully specified person cannot keep all those commitments | Identify a symmetry, strict judgment or demand for completeness to relinquish |
| We cannot tell which effects to match | We lack an interpretation of the histories | Compare several interpretations, preserving what they share |

Ordinary finite choices can hide all four. Infinity adds real constraints. The next example has no unknown local values at all.

## 2. Why a complete answer can cost too much

Index people by integers. Membership in a set means welfare one, everyone else gets zero. Consider

$$
S=\{1,2,\ldots\},\qquad T=\{\ldots,-2,-1\},\qquad U=S\cup\{0\}.
$$

Suppose we rank every pair transitively and changing labels **in both alternatives together** preserves a comparison. Reflecting $i$ to $-i$ swaps $S$ and $T$. Whichever way we rank them, the reflection gives the opposite weak ranking, so they tie. Reflecting $i$ to $-1-i$ swaps $T$ and $U$. They tie too. Transitivity makes $S$ tie with $U$. But the person at zero gained, and nobody lost.

`no_complete_ranking` checks this version of the argument. It only uses reflections and the objection to ranking the unimproved world at least as high. We never assumed that permuting one world in isolation preserves its value. The result applies even to a complete ranking represented by exotic numbers. On a timeline with a distinguished beginning, the reflections might have no justification. On a population with arbitrary names, giving up completeness looks cheaper.

See [Goodman and Lederman, Proposition 1, crediting Askell](https://arxiv.org/pdf/2408.05851). Their Theorem 1 goes further. For worlds each taking only finitely many distinct welfare values on a countably infinite population, the **sum preorder** is the largest preorder satisfying Strong Pareto, permutation invariance and their quasi-independence axiom about mixtures. It weakly favors the first world when the matched differences sum unconditionally to a nonnegative real or diverge unconditionally to positive infinity. Allowing infinitely many welfare levels in one world or dropping the mixture axiom needs a fresh argument.

## 3. A structure built from comparisons

[Sniffnoy's quick reference](https://www.lesswrong.com/posts/nfs84MvYGaAiXcgik/draft-wiki-infinities-and-measuring-infinite-sets-a-quick) recommends choosing the mathematics for the measurement problem. Here is one way to do that. The operations we initially want are subtracting matched scores, adding independent differences and checking inequalities. Division of two infinite world values hasn't come up.

A probe $i$ might specify a finite region, a horizon, or a parameter in a convergent evaluation. Give action $a$ score $V_i(a)$ and form

$$
D_i(a,b)=V_i(a)-V_i(b).
$$

Specify what counts as *eventually*. Beyond some date, on every finite set containing a chosen core, or for every sufficiently small positive parameter are three possibilities. Formally use a nontrivial filter, so two eventual guarantees hold together and an impossible condition never holds eventually. Use the **same probes and scores throughout a comparison of several actions**. Choosing a convenient matching separately for each pair can break transitivity.

$$
a\succeq b\quad\Longleftrightarrow\quad
\forall\epsilon>0,\ \text{eventually }D_i(a,b)\ge -\epsilon.
$$

This is `AtLeast`. Fixed units matter. Dividing each cumulative difference by the horizon can turn a rescue into a tie.

* `AtLeast.refl` and `AtLeast.trans` give a preorder. For transitivity allocate half the tolerance to each comparison.
* `offset_iff` cancels any shared additive background at each probe, even one that oscillates or diverges. With a common finite prior we can first cancel within each state, as in [World utility](WORLD_UTILITY.md). A shared cap can make a remote background affect the marginal value of acting.
* `limit_iff` recovers the sign of a convergent gap. Either individual score can fail to converge.
* `AtLeast.along` preserves a weak comparison along any path that eventually passes every required test. Two such paths with opposite nonzero limiting signs disprove both weak comparisons.

Both weak directions mean a tie, equivalently a gap tending to zero. Neither direction means incomparability. One direction alone means strict preference, which can hold even if the advantage repeatedly returns to zero. For a decision that must withstand a small fixed cost, ask separately for an eventual **positive margin**.

The profiles form a real vector space. Identifying profiles whose difference tends to zero gives a partially ordered vector space under this rule. That choice loses infinitesimal distinctions. Keep the profiles for inspecting them later. Even multiplication needs care on the quotient, since $1/n$ ties with zero but $n(1/n)$ does not. [McCarthy, Mikkola and Thomas](https://arxiv.org/abs/1911.00872) develop a more general aggregation framework using partially ordered vector spaces, with explicit assumptions on feasible mixtures and Pareto judgments.

A genuinely ordinal preference can instead supply a preorder per interpretation and we can intersect those relations. That requires no common unit across interpretations. The claims about margins, subtraction and lotteries need extra structure. A feature such as “the process never halts” may warrant a separate judgment on whole histories. No finite run that is still going certifies it.

## 4. No natural order on the population

Assume additive welfare on a common set of locations. Write $d_i=x_i-y_i$ and $D(S)=\sum_{i\in S}d_i$. Let a probe be **any** finite set $S$. Eventually means on all finite supersets of some finite core. A sequence of balls around one chosen origin can miss failures of this test.

`finite_cover_iff` gives a useful equivalent test for any real lower bound $c$.

$$
\underbrace{\exists F\ \forall S\supseteq F,\quad D(S)\ge c}_{\text{all sufficiently inclusive probes}}
\quad\Longleftrightarrow\quad
\underbrace{\exists P\ \forall T,\quad D(P)+D(T)\ge c}_{\text{one set of gains covers all finite losses}}.
$$

Every set quantified over here is finite. Given $F$, keep its nonnegative contributions as $P$. For any $T$, the part of $F\cup T$ outside $T$ contributes at most $D(P)$. Conversely, given $P$, take $F=P$ and challenge it with $T=S\setminus P$. There is no double counting in this direction.

For weak preference run this test with $c=-\epsilon$ for each positive tolerance. For a robust surplus use some $c>0$. If the difference has an unconditional sum, `compare_sum_iff` recovers its sign. No sums of whole worlds are required.

| Matched changes | Verdict and reason |
|---|---|
| One rescue on any shared additive background | Strict gain. Include the rescue in the core. |
| One unit now against losses $1/2,1/4,1/8,\ldots$ | Tie. The residual surplus tends to zero despite every finite prefix containing the gain coming out ahead. |
| Infinitely many unit gains against losses totaling at most 100 | A core with 101 gains guarantees at least one. |
| Infinitely many unit gains and unit losses | Incomparable. Either side can defeat any fixed finite core. |

The quantifier order matters. If you let me see the losses before I pick my gains, I can always win the last challenge, and so can you.

The matching also matters. Compare two rows of people, one happy person per index in both rows. Pair them index for index and the difference vanishes. Shift the pairing by one on a one-sided row and leave the first person in one row unmatched, scoring absence as zero. Either row can acquire a spurious extra person. A common causal history, a conserved resource or a shared spatial coordinate may justify a particular comparison. With changing populations we need to defend the treatment of absence and the matching separately. [Armstrong's comparison examples with Askell](https://www.lesswrong.com/posts/5bd75cc58225bf067037540c/infinite-ethics-comparisons) are a good test of intuitions about density without an order.

## 5. Perturbation theory for a future with dates

[Ramsey's 1928 paper, pp. 543–547](https://www.csus.edu/indiv/o/onure/econ%20200a%20_%20s10/ramsey.pdf) rejects pure time preference and works with shortfall from a maximum flow of enjoyment. A common benchmark helps when shortfalls are integrable. Two infinite shortfalls bring back the comparison problem. Evidence about survival, causal reach or opportunity cost can change expected effects with time even if a given realized benefit has the same value at every date.

For bounded differences $d_t$ starting at $t=0$, set

$$
S_n=\sum_{t=0}^{n-1}d_t,\qquad
G(\beta)=\sum_{t=0}^\infty \beta^t d_t,\qquad 0<\beta<1.
$$

A fixed $\beta$ can prefer one unit now to two units sufficiently late. [Jonsson and Voorneveld's limit-discounted utilitarianism](https://www.econtheory.org/ojs/index.php/te/article/viewArticle/20180019) instead asks whether $\liminf_{\beta\uparrow1}G(\beta)\ge0$. This is Section 3 applied to the unnormalized discounted gap. Every fixed finite trade recovers its undiscounted sum.

### What survives changing the weights?

There is an exact connection to observing the world for a random duration. Collecting coefficients of each $d_t$ gives

$$
G(\beta)=(1-\beta)\sum_{n\ge1}\beta^{n-1}S_n.
$$

The right side averages cumulative gaps over a geometric stopping horizon $N$. More generally each date gets weight $w_t=\Pr(N>t)$. Every nonincreasing sequence of weights starting at one and tending to zero comes from such a horizon, with $\Pr(N=n)=w_{n-1}-w_n$. A finite expected horizon suffices for the calculation with bounded flows.

**A weak comparison survives every family of finite-support random horizons escaping to infinity exactly when it holds for cumulative gaps.** Escaping means the probability of stopping before any fixed date tends to zero.

* Necessity follows by taking the deterministic horizon $N=n$.
* For sufficiency, eventually $S_n\ge-\epsilon/2$. Replace $S_n$ by $\min(S_n,-\epsilon/2)$. This lower bound is eventually constant. Its expectation tends to $-\epsilon/2$ because the finitely many exceptions lose all probability. The original expectation must eventually exceed $-\epsilon$.

`AtLeast.smooth` checks the general step. Any monotone transformation of gap profiles that recovers the limit of every eventually constant input preserves weak comparisons. The same lower-bound argument works for geometric horizons when the expectations exist. Strict advantage can shrink to a tie under averaging. A fixed eventual positive margin survives. For example, a cumulative gap equal to one at powers of two and zero elsewhere is strictly favorable by the prefix test and ties under uniform averaging over the first $n$ horizons.

Now reconsider the program with the $1/4$ fee. Both schedules below give every fixed date limiting weight one.

| Weights on dates $2k,2k+1$ | Gap before the fee | Limiting gap after the fee |
|---|---:|---:|
| $\beta^{2k},\beta^{2k+1}$ | $1/(1+\beta)$ | $+1/4$ |
| $\beta^{2k},\beta^{2k}$ | $0$ | $-1/4$ |

The second scheme ends only after complete pairs. Even requiring strictly decreasing weights permits a reversal. Mix in one quarter of the first scheme and the limiting net gap is $-1/8$. If a treatment and its follow-up form an indivisible project, paired dates have a rationale. A constant independent termination hazard favors geometric weights. Sending either parameter to its limit never supplies that rationale.

### How much of the expansion should count?

For an eventually periodic difference, $G$ is a polynomial plus a shifted polynomial divided by $1-\beta^p$ for a period $p$. Put $h=1-\beta$ and expand near zero.

$$
G(1-h)=a_{-1}/h+a_0+a_1h+\cdots.
$$

The pole coefficient is the mean per period, in units per date. Subtracting that flow leaves a finite correction. The next coefficients measure sensitivity to the weighting rule. This relates to [Blackwell optimality and sensitive discount criteria in Markov decision processes](https://www.ams.stonybrook.edu/~feinberg/MDPHandBook/8.pdf). The expansion gives several distinct ethical proposals.

| Difference stream | $G(1-h)$ | What picking a coefficient does |
|---|---|---|
| $1,1,1,\ldots$ | $1/h$ | A permanent unit flow outranks any fixed finite gain near the limit |
| $1,0,0,\ldots$ | $1$ | The constant term keeps a single rescue that a long-run average loses |
| $1,-1,1,-1,\ldots$ | $1/(2-h)$ | Geometric weighting assigns a half-unit limiting advantage |
| $1,-1,0,0,\ldots$ | $h$ | The first derivative distinguishes equal finite totals |

I would use higher coefficients to diagnose fragility. Ranking by the first nonzero coefficient all the way down explicitly prefers receiving a finite benefit earlier, even when all other effects are held fixed. That violates the finite indifferences we started with. Limit-discounted comparison ties the last row. For arbitrary streams there need be no Laurent expansion or stable sign. Alternate blocks of $+1$ and $-1$, each much longer than the history before it. Choose a geometric mean horizon well inside each block, large compared with its starting date and small compared with its ending date. Almost all normalized weight then falls on that block, giving opposite signs on successive subsequences.

## 6. Copies, similarity and the physics of the description

[Wei Dai's independent identical copies](https://www.lesswrong.com/posts/DNyMJmLf5o26seqvX/the-moral-status-of-independent-identical-copies) isolate a question about synchronized minds. [Carlsmith's discussion of thicker wires, Section XI](https://www.lesswrong.com/posts/Hcc9fopx7sRexYhhi/anthropics-and-the-universal-distribution) asks what happens as a computer separates into two. Three questions here can receive different answers.

1. Which computations or experiences are realized, and how do they depend on each other?
2. Given that description, what should an observer expect to experience?
3. Given that description, how much would we give up to help?

A proposed self-location measure needs an additional moral premise to answer the third question. Likewise, uncertainty about whether an unfamiliar mind has human-like experiences need not amount to uncertainty about a single hidden Boolean.

Start from [Pattern physics](PATTERN_PHYSICS.md). Fix the observed trace. Thicken a wire, then gradually separate two circuits. Can one circuit receive a novel input, remember it and change its plans while the other continues as before? Can one be helped independently? The answer depends on the interventions considered physically meaningful. Independence under those tests supplies a candidate distinction between implementations. It does not prove a count of subjects. A change that only improves reliability can matter instrumentally even if it adds no subjects.

Run a second experiment on two devices that classify red equally well. Change the stimulus, the learned associations, the ability to recall it, aversive reactions and their role in planning separately. Track which distinctions each account of morally relevant experience uses. A classifier output settles very little about the others. Even the entire test suite could leave the application of “pain” open. [World utility](WORLD_UTILITY.md) separates missing evidence, uncertainty about the concept, and disagreement about what follows ethically.

### A small term per copy changes the answer

Suppose there is one unit of potential value from realizing a kind of experience, with diminishing returns, plus a possible independent value $w$ per occurrence. Reuse the [satiation curve](PREFERENCE_STRUCTURE.md) with half-saturation at one copy.

$$
V(n,w)=\frac{n}{n+1}+wn,\qquad
V(n+1,w)-V(n,w)=\frac{1}{(n+1)(n+2)}+w.
$$

Compare creating $n$ copies with an unrelated project worth two. The crossover for $n>0$ is $w>(n+2)/(n(n+1))$. The gap between models with and without a token term is at most $Nw$ on **every** experiment using at most $N$ copies. It can be made smaller than any instrument's resolution on that entire range.

| Assumption about the weight | Limiting copy score | Choice against two |
|---|---:|---|
| Exactly zero | 1 | Other project |
| Any fixed $w>0$ | $+\infty$ | Copies |
| $w=1/(2(n+1))$ | $3/2$ | Other project |
| $w=2/(n+1)$ | 3 | Copies |

`fixed_weight` and `scaled_weight` check the limits. `copies_incomparable` proves that letting $n$ grow and $w$ approach zero from above with no constraint on their relative rates leaves neither weak comparison. The relevant quantity is $nw$.

**There are two different questions here.** If I know there is one fixed positive weight, however small, every admissible theory eventually prefers copies. There need be no single finite population at which all theories already agree. The last two rows test that stronger uniform guarantee. They do not refute the fixed-weight answer or model a person changing their ethics as copies arrive.

Diminishing returns alone cannot do the work. Marginal values $1/k$ go to zero and still sum to infinity. Conversely, a bounded curve can make the total cost of repeating a terrible experience arbitrarily many times small compared with one sufficiently large unrelated benefit. Test the theory on preventing the last painful copy while a trillion others remain. One possible response is to put novelty in the value of creating experiences while retaining a separate duty to relieve existing suffering. Then compare preventing creation with providing relief a moment later. The asymmetry needs justification.

### Moving beyond exact duplicates

“Close enough” usually fails transitivity. Values at $0,0.9,1.8$ with a similarity radius of one already exhibit the problem. Taking connected components lets a chain merge arbitrarily distant minds. Counting successive surprises can instead make the order in which we enumerate a population change its value.

One experiment would interpret a finite history as a nonnegative measure $\mu$ of implementations on a feature space. For each valuable feature $j$, choose a nonnegative response $K_j(x)$ and count $m_j=\int K_j(x)\,d\mu(x)$. Try

$$
V(\mu)=\sum_j b_j\frac{m_j}{1+m_j}+\int u(x)\,d\mu(x).
$$

The first term models overlapping kinds of value and the second models a separate contribution per occurrence. This candidate for valuing positive goods leaves the interpretation of consciousness open. A few discriminating tests follow.

* Splitting a description into two half-weight records at the same point leaves $\mu$ unchanged. Counting two physically independent runs at full weight changes it. The physics-to-measure map owes us that distinction.
* Replacing a feature by two identical features should split its budget $b_j$. Otherwise refining the vocabulary creates value. Vary irrelevant noise to check whether a system can manufacture novelty cheaply.
* With $b_j\ge0$ and $\sum_j b_j<\infty$, the first term is bounded even in a multiverse. With endlessly many fresh unit-budget features each realized at mass one, it diverges. There is no reason to assume a finite budget just because each type saturates.
* If order itself matters, include memories, relationships or trajectories in the features. Compare an experience repeated after a reset, two simultaneous copies, and one continuing person learning from repetition. Pure date discounting, novelty and adaptation predict different responses.

Evaluate several candidate maps and weights on the **same physical alternatives**. Preserve comparisons shared by all of them, then look for interventions that expose precisely the assumptions behind the remaining disagreement. [Value extension](VALUE_EXTENSION.md) asks when protecting a later opportunity to investigate can itself be justified now.

## 7. A lottery that defeats two natural orders of aggregation

Even a perfect rule for comparing deterministic worlds leaves a problem. The following construction illustrates the conflict studied by [Hong and Russell](https://doi.org/10.1111/nous.12535). Everyone starts at zero. There are groups $G_0,G_1,\ldots$ with $|G_i|=4^{i+1}$. Draw $k\ge1$ with probability $2^{-k}$. Split each indicated change evenly within its group.

* Group $G_k$ gains $4^k$.
* Group $G_{k-1}$ loses $4^k-1$.
* All other groups are unaffected.

Every realized world has only finitely many changes, every individual change is bounded in magnitude by one, and **the net gain is always one**. Yet $G_0$ can only lose, and the expected aggregate change for any $G_i$ with $i\ge1$ is

$$
2^{-i}4^i-2^{-(i+1)}(4^{i+1}-1)
=-2^i+2^{-(i+1)}<0.
$$

So **each individual strictly prefers the status quo in expectation** under linear welfare. For example, group one gains four with probability one half and loses fifteen with probability one quarter. The expected total absolute change is infinite. Interchanging the two sums has no general justification. Truncating the population drops a boundary gain when the next group wins. Truncating the lottery drops the corresponding risk for the last group.

If we endorse both strict principles on this domain we get a contradiction, even with a partial order. We can restrict the bets, evaluate statewise first, or privilege ex ante individual prospects. Absolute integrability of the changes is a useful sufficient condition for agreement. Insisting that a small chance of a permanent positive flow always beats a certain finite rescue is a further decision under risk. [Bostrom's discussion of fanaticism](https://nickbostrom.com/ethics/infinite) explains why a cure for indifference to finite improvements can leave that worry intact.

## 8. Which rules would I use?

[Joe Carlsmith's survey](https://www.lesswrong.com/posts/5iZTwGHv2tNfFmeDa/on-infinite-ethics) is a useful source of cases to try to break each candidate. Here is my provisional division of labor.

| Rule | Where I would use it | What should make us hesitate |
|---|---|---|
| All finite subsets of matched changes | Additive effects with no privileged order | A cure costing one and helping two, repeated infinitely, can remain incomparable with doing nothing if costs and benefits occupy separate slots. Grouping by treatment can settle it. |
| Cumulative gaps with vanishing tolerance | Dated streams where any sufficiently late cutoff matters | The phase of an unfinished cycle can keep a choice open forever. |
| Expanding spatial regions | A physical model that justifies specific shapes and centers | For a gain at every positive integer and a loss at every negative one, radius-$n$ intervals centered at $k$ eventually give $2k$. The sign depends on the center. |
| Average per date or per unit volume | An actual objective about a rate or typical experience | A rescue and even infinitely many rescues at square dates disappear against zero. |
| Limit-discounted gaps | Geometric stopping or a defended rule for valuing postponements | The paired schedule in Section 5 reverses a verdict without changing any limiting date weight. |
| Hyperreal cutoff or surreal-valued representation | Retaining orders of magnitude after specifying how histories determine values | A hyperinteger cutoff can be even or odd. A surreal scale alone does not say which stream deserves which value. [Chen and Rubio](https://arxiv.org/abs/2111.00862) address representation of preferences over gambles. Deriving those preferences over histories is another task. |
| Saturation or a finite measure over features | A substantive preference for variety, coverage or completion | Can undervalue relief for a duplicate or privilege whichever descriptions get short codes. |

The treatment example suggests a concrete next experiment for Rati. Make a record containing one cost of one and two benefits of one per project. Compare the same histories under three descriptions.

1. Keep only anonymous individuals. Arbitrarily many costs can be included without their benefits. The all-subsets test is silent.
2. Permit only unions of completed projects. Each added project contributes one. Any nonempty core certifies a gain.
3. Allow partially observed projects but bound their outstanding costs. If a region contains $m$ complete projects and at most $b$ unmatched costs, its gap is at least $m-b$. A uniform positive surplus follows once $m$ eventually exceeds $b$ by one. Even a growing boundary is harmless if $m\to\infty$ and $b/m\to0$.

A causal graph might justify the project grouping even when recipients are far apart. It could also show that supposed projects share a beneficiary who was counted twice. Test what happens when we disconnect a benefit channel or relabel the subjects. This is an intervention question of the same sort as [decision memory](DECISION_MEMORY.md). Which details of the history must survive compression to preserve the comparisons that justified a choice?

For a finite menu I would first report any action weakly preferred to all others across the defended interpretations. Failing that, report the undominated actions and a witness to each important disagreement. Incomparability alone says little about the relative merits of a lottery, delay, consent or further investigation. Those are additional actions to evaluate. The reason to keep this structure is that a disagreement about an infinite total can coexist with a very strong reason to do something today.

## 9. From comparing histories to remembering them

The same preference can be easy to act on once and hard to maintain over a lifetime. The follow-up notes change one part of the question at a time.

| Question | What to check |
|---|---|
| [What counts as a timestep?](TIME_GRANULARITY.md) | Does splitting an event change the comparison, or only its description? |
| [What must survive compression?](TEMPORAL_COMPRESSION.md) | Look for a common future that makes two pasts yield different rankings. |
| [What if small mistakes are acceptable?](APPROXIMATE_MEMORY.md) | Check both the loss after any delay and whether a finite register can update its summary at every step. |
| [What if acting changes what we want next?](LIFETIME_REGRET.md) | Follow each policy's own history. Determine whether the same opportunity can be lost repeatedly. |

For example, the extra value of a familiar experience might fall with each repetition while its baseline value stays positive. The consumption model can give a finite bound on the cost of forgetting even if total welfare diverges. Its assumption about which experiences draw from a common supply is precisely where the [copy question](#6-copies-similarity-and-the-physics-of-the-description) returns.
