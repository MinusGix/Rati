# What survives compression?

For a short introduction to the main results and their connections to learning, see [What must a concept preserve?](CONDENSATION_SYNTHESIS.md).

A pair of instruments reports two fair bits $B_1,B_2$ which disagree with probability $p$. Each report also contains its own independent finite mask $U_i$. Think of the bit as the parity of an instrument's two readings. The mask lets its reader tell apart readings of the same parity.

Starting with a count table instead of bit labels? [Recover the bits and fit the noise](PARITY_RECOVERY.md) from nine counts. For a sample, [test whether private masks help](PARITY_SAMPLING.md) with control over the chance of a wrong answer. On any finite experiment [the forecast partitions](CONDENSATION_FORECASTS.md) identify which local distinctions can be discarded at fixed total correlation.

For a numerical comparison across encoders, [nine prices for the same pair](PARITY_MODELS.md) gives the hardest noise in each model and the common information identity behind the switches.

The answer depends on what the observer sees and what the encoder can do. See the [decision guide](CONDENSATION_DECISIONS.md) for a two-row table that handles any finite additive task.

* **What can both readers compute on their own?** At $p=0$ they can compute parity. At every $0<p<1/2$, a value each can compute exactly from their own report must be constant. Yet copying the other reader's parity still has error only $p$. See the [support components and spectrum](CONDENSATION.md#the-slowest-mode-and-the-original-concept).
* **What should an encoder put in a shared record?** One encoder sees both reports. Each reader gets the shared record and a private record and must recover its own report exactly. Minimize the largest entropy excess for either reader or the pair. The optimum changes shape at $p_\star \simeq 0.15895568287411616$.
* **What does the shared record tell another user?** Give a new user just that record and ask for one parity. At the very same $p_\star$, on the very same source, two exactly optimal encodings give errors below 8% and above 39.1% respectively. This gap survives optimizing the new user's decoder.
* **Can one source of randomness replace another?** With [separate messages](PARITY_SIGNALS.md), testing every budget at $p=1/4$ settles whether a single replacement can preserve all decisions about the bits at every noise. Three labels per sender suffice. A pair of coins of bias $1/64$ can force all three labels at both ends.
* **How soon can grouping help?** [Two pairs suffice](CONDENSATION_TWO.md) at every noise. With one independent coin of the same bias per reader and at most five shared labels, both forecasts improve and the cost per pair falls below the unrestricted one-pair optimum.
* **How long can silence win?** At $p=0.499$, unmasked words first beat silence at length 19. One fair private bit per position brings this down to 10. The [general threshold](CONDENSATION_SILENCE.md) depends on how rarely a complete report can occur.
* **Does a large private mask replace a long word?** For $0<p<1/2$, no. For the unrestricted message, the [gap per pair](CONDENSATION_LENGTH.md) above the limit is of order $(1+\log n)/n$, uniformly over all independent finite masks. A sufficiently long unmasked word beats all those choices per pair. The readers still decode every symbol exactly.
* **Does the long-word optimum select a predictor?** Every optimal auxiliary in the formula for the limit predicts either bit with error $p$. Yet actual shared messages approaching this cost can yield [any limiting error from $p$ to $1/2$](CONDENSATION_BLOCKS.md#what-can-be-predicted-from-the-message-alone). Hiding one fair coin per word is enough to reach the upper endpoint. The [two readers must have equal limiting errors](CONDENSATION_DECISIONS.md#why-the-two-prediction-errors-agree). The [complete public experiments](CONDENSATION_EXPERIMENTS.md) at the limiting price are exactly the randomized postprocessings of a single fair bit.
* **What if the task changes with word length?** [One simulator from a single bit](CONDENSATION_DECISIONS.md#one-simulator-for-every-decision) reproduces the efficient shared message, a uniformly sampled index and the preceding pairs to vanishing error conditional on the sampled pair. The same bound works for every bounded task. In fact [the sum of squared decision errors](CONDENSATION_PRICES.md#why-the-square-appears) across all positions is at most a constant times the total price above the limiting line.
* **Can one task certify many others?** At the least limiting cost, matching the best accuracy on one parity guarantees all the decision value of the reference bit. For arbitrary finite records [a second task is necessary and sufficient](CONDENSATION_TRANSFER.md). [The general theorem](LEARNING_DECISION_TESTS.md) counts the actions a single test needs when a summary relationship is given.
* **Can someone bet on several positions together?** A single message can give [exact independent views](CONDENSATION_EXACT.md) of the distinguished bit, or any readout of it, on every set of up to $k$ positions at asymptotically optimal price exactly when [$k/n\to0$](CONDENSATION_ORDER.md). For the bit itself the [extra price per pair](CONDENSATION_SINGLE.md) jumps from order $(1+\log n)/n$ for single positions to [order $\sqrt{k/n}$](CONDENSATION_ROOT.md) for every $2\le k\le n$. Any fixed loss of information in the readout, however slight, changes the [sharp order](CONDENSATION_OVERLAP.md) to $(k/n)\log(en/k)$ per pair, the same as for complete silence. [Two simulation questions](CONDENSATION_PRICES.md) complete the classification for every fixed finite target, including ones outside the attainable set.
* **When can a label be completely free?** [A finite test on rational tables](CONDENSATION_RATIONAL.md) gives three outcomes at a small fixed fraction of inspections. The label can be free, cost exponentially little, or require a positive excess per letter. [A fair shared bit and a biased one](CONDENSATION_ZERO.md) illustrate the first two.
* **Can a word supply a second copy of itself?** For any finite shared law, [one free pair of positions](CONDENSATION_COPY.md) suffices for arbitrarily high inspection orders. [Exactly which bits work](CONDENSATION_BITS.md) is decided by two endpoint values and an integer Bézout identity. The guide also tests a single rule against several possible biases.
* **How many input letters are needed?** On [every finite common source](CONDENSATION_FRACTION.md), [all repeatable tags have exact seeds of order $r\log(en/r)$](CONDENSATION_RATE.md) for $2\le r\le n$ and a nonconstant tag. Even with both words inspected separately, a positive fraction works. At $p=1/\sqrt2$ the all-true input bounds every limiting fraction by twice the [unmasked parallel parity switch](../Rati/Condensation/ParityParallelPivot.lean).
* **What if the second track has another law?** On the same cube-root source the cutoff can be [any positive integer](CONDENSATION_ORDERS.md), or the label can work through a positive fraction. [The channel criteria](CONDENSATION_ROWS.md) explain how a label passes the first two tests.
* **What survives beyond parity?** For any finite two-reader source, [one forecast test](CONDENSATION_GENERAL.md) decides both approximate observation at one position and exact observation on every small tuple. [The original graph](CONDENSATION_CUTOFF.md) determines exactly which facts are still available at that price. Every imperfect source has the same sharp sublinear cutoff for tuple size. [A fixed positive fraction](CONDENSATION_LABELS.md) requires a perfect source and a signal equivalent to the common part. A constant common part requires a constant output. [Square-root overhead](CONDENSATION_ROOT_GENERAL.md) suffices for every target at its own optimum and is necessary from triples onward for every fully informative minimizer on an imperfect source. The [charge for hidden state](CONDENSATION_PROJECTION.md) is conditional mutual information. For a separate fair coin that neither reader sees, revealing it up to error $a\le 1/2$ costs exactly $\log 2-h(a)$ extra nats per position.
* **Can the labs choose an archive before knowing the source?** [One table per length](CONDENSATION_UNIVERSAL.md) works for every joint law on a fixed finite alphabet. Both readers recover their full words with private help. The shared record retains the exact statistical experiment. Total excess over the limiting target is [at most logarithmic for every fixed law](CONDENSATION_ADAPTATION.md), and this order is necessary for some laws. The same table has a square-root bound uniform over laws.
* **What would better predictions cost?** At the one-pair crossing, long words can match the gate's accuracy for 0.16044 nats per pair or bring the error down to 5.71% at the gate's cost. The [complete prediction curve](CONDENSATION_PREDICTION.md) gives a closed-form answer for any price per mistake.

One subtlety concerns the probabilities in the example. For rational noise above the crossing, [no finite supply of fair coins](PARITY_RATIONAL.md) attains the optimal one-pair cost. With $k$ fair bits per reader the [computed prescription](PARITY_SEARCH.md) comes within $2^{-k}$ nats. The same cutoffs can be implemented at any noise with [one preselected law](PARITY_SEARCH.md#choose-one-mask-before-learning-the-noise) of entropy below 0.897126 bits per reader. The [minimum fixed cap for arbitrarily small uniform error](PARITY_COMMON_MASK.md) is 0.8971251706611047… bits when both readers draw independently from one law. Above the crossing the approximate event test characterizes convergence of prices. Stability of the actual message partitions is a stronger question.

The [Lean example](../examples/Condensation.lean) checks both prediction results and the long-word comparison on a three-row source. For the score definition and the finite version of the condensation paper, start with [Condensation and learned concepts](CONDENSATION.md).

## Why the optimum changes shape

Write $X=(B_1,U_1)$, $Y=(B_2,U_2)$, $I=I(X;Y)=\log 2-h(p)$ and $h$ for binary entropy in nats. For a proposed shared record $S$, let $A=H(S\mid X)$ and $B=H(S\mid Y)$. The best possible excesses for the two readers and their union are

$$
A,\qquad B,\qquad J=I+A+B-H(S).
$$

Keeping the original reports in the private slots attains all three simultaneously. The [two-reader reduction](../Rati/Condensation/TwoReader.lean) also rules out improvements from more elaborate private encodings. It works on finite extensions, so the encoder can have randomness invisible to both readers.

**A gate works at low noise.** Record whether both bits are one. Either reader knows the answer immediately on a zero and pays $h(p)$ on a one. The worst excess is $h(p)/2$ in this regime. With [fair binary masks](NOISY_PARITY.md) the only competitor needed is silence at cost $I$. Their switch lies between $0.17395$ and $0.17396$.

**Ordered announcements win earlier.** Let each reader flag bit one on a selected subset of its mask, of probability $q$ or $r$. Record the first flag, else the second flag, else silence. Silence is frequent and cheap to predict. The other labels carry different pieces of information about the two reports. At $p=0.16$, a one-in-eight mark on one side and a one-in-seven mark on the other already beat every fair binary solution.

**The elegant pin is a triangle.** For *any* two reports and shared record, the three excesses tie exactly when

$$
I(S;X)=I(X;Y)=I(S;Y).
$$

This is [`TwoReader.tied_iff`](../Rati/Condensation/TwoReaderTension.lean). Equality alone does not establish optimality. The [unrestricted converse](PARITY_SOLUTION.md) is what forces the optimal records above $p_\star$ to be ordered announcements with these equalities. The [budget formula](PARITY_BUDGET.md) finds the two event probabilities with just one scalar search.

Below $p_\star$ only gates win, at $p_\star$ gates and flags tie, and above it only flags win, up to the [precise symmetries and private-slot conditions](PARITY_EQUALITY.md). This is the [unique maximum](PARITY_PEAK.md) of the minimum excess. On the flag branch the noise rises, both marks get rarer and the optimum falls.

**Mask size matters through attainable events.** At a given noise above the crossing, the two required probabilities differ. Two separately chosen binary laws suffice. For two independent draws from one law, three atoms suffice and two cannot reach the unrestricted optimum. Two identical coins beat the fair binary benchmark exactly above $p_\Delta\simeq0.160109564507229877$. Above this second crossing the [common binary minimum](PARITY_BINARY.md) uses equal marks with a unique bias up to exchanging the coin faces. Sending the two mark bits separately makes all three costs tie. There are [three optimal message types](PARITY_BINARY.md#every-optimal-record). Only one can improve one user's forecast by separating a disagreement, and that benefit [requires different predictions](PARITY_BINARY.md#what-the-fourth-label-predicts) for the two users. See the [distinct thresholds](PARITY_ONSET.md). The exact crossing probabilities have certified intervals. No arithmetic classification of the roots is needed.

**Who can compute the message?** If each sender sees only its own report and both messages are retained, the same symmetric information equation solves a [different converse](PARITY_PARALLEL.md). A whole bit costs $h(p)$ and the balanced marks cost $B(p)$. A joint encoder with identical binary laws adds the gate at $h(p)/2$. The two switches are levels $1$ and $1/2$ of the same decreasing ratio $B(p)/h(p)$. The first occurs near $0.08911933$. At that switch the four-label shared record has exactly one bit of entropy.

**What is a reply worth?** Allowing one reply strictly lowers the separate price $P$ to $D$. The two joint-encoder optima are [the same operation on these two prices](PARITY_DIALOGUE.md#the-models-fit-together). With identical binary laws take $\min\{h(p)/2,P\}$. With unrestricted independent laws take $\min\{h(p)/2,D\}$. The [same information curve](PARITY_DIALOGUE.md#one-equation-for-both-prices) evaluates $D$ and the unrestricted minimum. At $p=0.09537653\ldots$ two protocols using the same binary masks and first message give sharply different forecasts at equal cost. At $p_\star$ the reply first matches the joint optimum. With freely chosen independent masks, [one reply attains the minimum over all finite conversations](PARITY_DIALOGUE.md#why-two-messages-suffice). [Every optimal transcript](PARITY_DIALOGUE.md#what-equality-forces) can be reproduced in two messages on the original source. With prescribed laws, [three messages can be necessary](PARITY_DIALOGUE.md#a-fixed-law-that-needs-exactly-three-messages). Below $p_\star$ the exact penalty for retaining every message is $D-h(p)/2$. An independent [finite reduction](PARITY_DIALOGUE.md#can-longer-conversations-attain-the-joint-price) uses the original common part as a rule for choosing the next public message.

**Only nine worlds are needed.** Allow any finite local reports retaining their bits at the original mutual information. The [smallest optimal experiment](CONDENSATION_PRIVATE.md) above the crossing has three reports per reader. Every optimal flag partition projects locally onto this same table. At the crossing nine worlds are necessary and sufficient for the prediction separation below.

## An operational separation

Let $e_i$ be the smallest probability of guessing $B_i$ incorrectly from $S$ alone. All decoders can see which label was sent. They cannot inspect a private record. With private records the prescribed reports are always recovered exactly.

* For a gate, guess the named bit on a hit and its opposite on a miss. An error occurs on just one of the two disagreeing cells. Thus $e_1=e_2=p/2$.
* For optimal flags, guess the marked bit on **either** announcement and its opposite on silence. With the first reader given priority, the errors are

$$
e_1=\frac{1-q-(1-2p)r+(1-p)qr}{2},\qquad
e_2=\frac{1-r-(1-2p)q+(1-p)qr}{2}.
$$

To see why this decoder wins, start by always guessing zero, with the marked bit normalized to one. Switching the guess on a given label saves the mass of ones there minus the mass of zeros. On the first announcement those gains are $q/2$ and $(1-2p)q/2$. On the second they are $[1-2p-(1-p)q]r/2$ and $[1-(1-p)q]r/2$. All four gains are positive because [the optimal marks obey](../Rati/Condensation/ParityRiskPin.lean) $q<r<0.4(1-2p)$. On silence the gains have the opposite sign, by fairness. This gives both formulas and optimality among all decoders.

Surprisingly, **the second reader's bit is easier to predict**. The difference is $p(r-q)$. Both errors increase strictly with noise on this branch, even while the optimal excess decreases. Even the smaller error exceeds $p+0.225(1-2p)$, so observing the other bit directly beats the best shared-record prediction.

At the tie, the flag errors are about $0.394279$ and $0.391028$, compared with $0.079478$ for the gate. [`Risk.optimal`, `Risk.at_crossing` and `Risk.same_source`](../Rati/Condensation/ParityRiskSolution.lean) classify the errors, enclose them and put both solutions on one source with independent draws from the same three-atom law. The statement covers arbitrary shared labels on every finite extension.

The gap also appears under logarithmic loss. [`ParityReadout`](../Rati/Condensation/ParityReadout.lean) proves that $H(B_i\mid S)$ at an optimal gate is $\log 2+h(p)/2-h((1-p)/2)<0.2325$. At optimal flags it is $h(p)+I(S;U_i\mid B_i)>0.4379$. The last term measures precisely how much information about the report is spent distinguishing masks at fixed parity.

### Learning the noise after fixing the code

Change the unknown from today's bits to the disagreement probability of fresh pairs. For any two one-pair optimizers, [compare the public label laws at two test settings](PARITY_FROZEN.md). The one with the larger total variation can exactly simulate the other at every noise. A strict inequality cannot be reversed by any finite increase in sample size. At the crossing the ordered experiment can be reproduced by keeping only about 1.8654% of gates independently with marked erasures. In reverse the error of simulating a single gate is positive at every finite sample size and decays exponentially.

There is a cost to the weaker evidence on actual decisions. With a loss equal to the distance to the crossing for a wrong answer about the side, a fixed rule on $n\ge169$ gates has smaller worst-case risk than any randomized rule on $43n$ ordered records. Both encoders use the same fixed parameters as in the next comparison.

### A small budget change with a large effect

Fix **one** three-atom law and **both** encoders before varying the noise. Use the mark probabilities at $p_\star$. For every $p_\star<p\le 0.16$, [`Risk.frozen`](../Rati/Condensation/ParityRiskBudget.lean) proves
$
V(p)<M_{\mathrm{flags}}(p)<M_{\mathrm{gate}}(p)\le V(p)+2.58(p-p_\star).
$
Here $V$ is the unrestricted minimum and $M$ is worst excess. The fixed flags improve strictly over the gate. **Every** decoder of those flags still has more than $39.1\%$ error on either parity, while a single decoder of the gate has at most $8\%$ error on each. Retuning to the exact optimum also leaves both errors above $39.1\%$, by [`Risk.error_jump`](../Rati/Condensation/ParityRiskSolution.lean). Thus the price of choosing the useful record can be arbitrarily small even as the accuracy difference stays above 31 percentage points.

The bound comes from holding the original marks fixed when bounding the joint cost and then using that the optimal marks fall. The [same entropy estimates](../Rati/Condensation/ParityLabelDrift.lean) control the movement of the common binary optimum near its own crossing.

### One pair and many pairs at the same noise

At $p_\star$ the [limiting cost](CONDENSATION_BLOCKS.md#the-binary-formula) is about $0.06465$ nats per pair. The best one-pair cost is about $0.21897$. For an observer of just the shared message, the picture is different.

| Encoding | Best bit error on the first word | Best bit error on the second |
| --- | ---: | ---: |
| One pair, gate | 7.95% | 7.95% |
| One pair, optimal flags | 39.43% | 39.10% |
| Long words, at the gate's cost in the limit | 5.71% | 5.71% |
| Long words, informative construction in the limit | 15.90% | 15.90% |
| Long words, hidden fair flip | 50% | 50% |

Even the most informative asymptotically optimal messages cannot match the gate on bit prediction. On the other hand, a long word can improve both the compression cost and the prediction errors of the optimal flags. The [hardest noise for the block cost](CONDENSATION_BLOCKS.md#the-maximum-moves) is earlier still, at about $0.13846$.

## Where the results meet

1. **Reachability and common knowledge.** Each observation defines an indistinguishability relation. Closing their union under paths gives both the [common part](../Rati/Condensation/CommonPart.lean) and the events used by [epistemic agreement](../Rati/LogicalInduction/EpistemicAgreement.lean). [The Lean equivalence](../Rati/Condensation/CommonKnowledge.lean) lets the same component computation answer which events are common knowledge and which records are exactly readable. An [exact path criterion](CONDENSATION.md#8-from-finite-events-to-localelean) decides whether this computation survives restriction of the support.
2. **Compression and source coding.** [The three excesses are tension plus one common charge](CONDENSATION_BLOCKS.md). The charge is exactly the randomness still present in the label when both reports are known. Coding many independent pairs together changes the optimum. The same equal-information condition appears again, now at the private rates $H(X\mid Y),H(Y\mid X)$. [Lean proves](CONDENSATION_BLOCKS.md#why-the-private-rates-are-pinned) that every optimizer of the limiting problem must satisfy these equalities, for **any finite pair**. The [agreement theorem](CONDENSATION_BLOCKS.md#a-positive-limit-or-a-perfect-pair) then identifies exactly when the limit vanishes.
3. **Stability and decisions.** The [spectrum](../Rati/Condensation/ParitySpectrum.lean) singles out parity even when every exact common value has disappeared. [Transfer bounds](../Rati/Condensation/Transfer.lean) quantify loss under changes of observation. The prediction example supplies two controlled encoders for testing whether a learned representation preserves the slow distinction.
4. **Grouping and local recovery.** The [multiplicity problem](PARITY_MULTIPLICITY.md) asks whether whole-word grouping returns at high intensity. A global grouping can require distinctions its individual participants cannot read. The same distinction between a joint encoder and a local decoder matters here. Unrestricted re-entry remains a separate open question.
5. **Inference from samples.** Keep the conditional law given disagreement fixed. For learning the noise, [the disagreement bit and the whole world are Blackwell equivalent](../Rati/Condensation/ParityVary.lean). If the bit maps are unknown, [recovering every label](LEARNING_COORDINATES.md) on balanced alphabets of size $d$ can cost order $d\log d$ observations at fixed noise and confidence. Even with known maps, [a decision about the mask transition](PARITY_SAMPLING.md#why-abstention-is-necessary) must usually abstain at the crossing.
6. **The cost of private randomness.** For separate senders the [budget region at one noise](PARITY_PARALLEL.md#minimum-randomness-for-a-whole-budget-region) reveals all subset probabilities of each mask. It can require many distinct events with very little entropy. Eight outcomes of weights $1,2,4,\ldots,128$ divided by $255$ have the same budget region as a uniform 255-sided die, at every noise. They use about $1.963$ bits of entropy.
7. **Two uses of Blackwell comparison.** When learning the noise, disagreement is sufficient. When predicting the hidden bits from separate messages, the [three-label reduction](PARITY_SIGNALS.md#why-later-decisions-are-preserved) dominates the original experiment on the bits. These statements use different unknowns. A disclosure that simulates every message conditional on the bits also does so after averaging over any noise model with those fixed channels.
8. **Exact sampling and decisions.** On a shared source with one repeatable nonconstant bit, any zero-direct-price channel can be approximated by channels free on a positive fraction of the word. [The approximants preserve every decision problem](CONDENSATION_SAMPLING.md#what-survives-approximation). The quartic source can approximate every finite tag law and has no nontrivial event of rational probability.

On a fixed mixed source, approximate probability and exact local simulation can behave very differently. Take the shared bit of bias $2^{-1/3}$. Every neighborhood of the fair tag contains biases with [every positive integer as the exact cutoff](CONDENSATION_JETS.md#why-the-exact-cutoff-is-dense). The fair tag itself works for a positive fraction. An experiment identifying the bias to finite precision can leave the entire list of finite cutoffs possible.

The [learning theorem](LEARNING_CLASSIFICATION.md) makes this quantitative. At every fixed sample size, a promise of $m$ attainable orders gives best uniform success exactly $1/m$. [Knowing an ordinary draw is possible](CONDENSATION_LEARNING.md) makes the exact answer pointwise learnable even for infinitely many orders. Without this promise the unrestricted cubic example allows success approaching one half, with no procedure reaching half eventually at every bias. The [private-mask decision](PARITY_SAMPLING.md#deciding-at-every-fixed-population) has only one exceptional noise level for exponential accuracy.

[Learning and knowing when to stop](LEARNING_STOPPING.md) separate even on a single stream. At the crossing a revisable guess can stabilize correctly almost surely. A uniformly safe test with error budget $\delta$ can ever answer there with probability at most $2\delta$. For infinitely many dense tag orders the bound is $\delta$ even for reaching a finite list of arbitrary size. [A rational monitor](PARITY_SAMPLING.md#checking-an-unbounded-stream) stops with an exponential tail off the crossing. Continue observing and its display almost surely stabilizes to the correct side or to silence at equality.

There is a quantitative bridge between comparison and prediction. The [least uniform simulation error](LEARNING_COMPARISON.md) is exactly the worst loss in bounded decision value. At a fixed prior, a [single changed branch](LEARNING_COMPARISON.md#one-changed-branch) can be analyzed with unnormalized weights. This determines [which optimal reply to choose](PARITY_REPLIES.md#committing-before-the-task-is-known) when the task is unknown.

## From finite decisions to a transfer experiment

Pick a prediction task and fix its loss before training. For each excess budget $t$, minimize that loss using only a shared record of excess at most $t$. This produces a tradeoff curve whose left endpoint is the current compression optimum. For independent repetitions, [the Lean decision theorem](CONDENSATION_DECISIONS.md#the-general-theorem-for-any-finite-pair) reduces this entire question to finite tables. Measure the other endpoint by demanding the best attainable prediction. Right above $p_\star$, the frozen comparison guarantees a large gain for a small increase in budget. For long words the [cost of this gain](CONDENSATION_PREDICTION.md) is now known for every target error. For a single pair, the intermediate prediction budgets remain open.

For a transfer experiment, freeze the record before revealing the new task. Train the same decoder family on gates, flags and learned records, then test on fresh examples. Include a control that redraws only the private masks. The finite theorem predicts exact Bayes errors for the parity target. Accuracy on an unseen task, or with a restricted decoder, needs its own evidence.
