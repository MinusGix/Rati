# What must a concept preserve?

Two labs save a record of the same experiment. Each lab keeps a private file as well. Years later a third scientist gets **only the shared record**, with a question nobody anticipated. How much did the labs save by sharing a file? How much can the scientist still do?

On one small experiment, two equally economical records give the scientist **7.95% and 39.10% error** on the same yes-or-no question. Both labs can reconstruct their original data perfectly in both cases. The difference survives giving the scientist the best possible decoder.

The lesson for choosing a concept is to specify who will use it, what else they can see, and when the task is chosen. Three different mathematical objects answer those questions.

### A short route through the results

| What will the next reader need? | What must survive? | A revealing example |
|---|---|---|
| A fact everyone can recover | Agreement along paths of indistinguishable states | [Any positive parity noise can erase the common bit](#1-a-fact-both-labs-can-recover) |
| A lossless record at minimum cost | The information needed by each reader with their private file | [Two different optimizers at one noise level](#2-a-record-worth-storing) |
| One file to match a reference on all future tasks | One common bound on the lost decision value | [Choosing the task first can give the designer no advantage](CONDENSATION_MINIMAX.md) |
| The same file for an unknown law and an actual observation | A histogram and a common reader for the marked state | [One table chosen before the source and the task](CONDENSATION_DESIGN.md) |
| A record for studying change | The family of laws under the allowed changes | [An exact comparison using two test settings](#which-record-should-a-later-scientist-keep) |
| A shared archive before we know the probabilities | The histogram of joint reports and a label chosen for that histogram | [One table for every finite pair law on the alphabet](CONDENSATION_UNIVERSAL.md) |
| A good choice on any future task | The ability to simulate the relevant observations, or a bound on lost value | [One, three or six labels for the same history](#4-how-many-labels-should-we-save) |
| A survey for a specified use | Distinctions that survive mixing into a common background | [Two questions in use can require an unbounded list](#8-what-can-one-follow-up-do) |
| A decision today | The stakes on opposite sides that the records can still confuse | [Sharp bounds from one pair](#12-how-much-can-a-wrong-choice-cost-today) |

## 1. A fact both labs can recover

Consider the possible states of the world. Join two states when **one or more** of the readers sees the same report in both. Any fact recoverable by *each* reader must agree along an edge, hence along any path. Conversely, one report suffices to determine the component. So the component is the most informative common fact. [CommonPart](../Rati/Condensation/CommonPart.lean) proves this for any selected family of views.

For [noisy or growing observations](CONDENSATION_LEARNABLE.md), join states if a reader cannot tell them apart with error tending to zero. This gives the most informative fact every reader can learn separately. Two scientists watching different demonstrators can each learn their own reward sign and magnitude, yet only the sign is common. Every finite action history is possible in every world.

Use [two instruments](CONDENSATION.md) that return parity bits $X,Y$ and extra private detail. The bits are fair and disagree with probability $p$. Each instrument's private detail is drawn independently of both bits and of the other instrument's detail. At $p=0$, the component tells you parity. At every $0<p<1/2$, the graph is connected. Yet copying one bit to guess the other still gives error only $p$.

An exact fact and a useful forecast can therefore behave very differently under tiny changes to the support. There is another place where the graph matters. For any finite two-reader source, the deterministic facts that can be made public at the [least limiting price](CONDENSATION_CUTOFF.md) are **exactly** functions of this same component. Random observations can tell us more.

## 2. A record worth storing

Let $L,R$ be the complete reports, including the private detail. A joint encoder chooses a shared record $S$ and two private records. Each reader must recover its own report without error. The cost is the largest entropy excess for the two readers and their union, measured in nats. It is different from the length of the shared file.

For a given $S$, keeping the original reports as private records [simultaneously minimizes all three charges](../Rati/Condensation/TwoReader.lean). Put $A=H(S\mid L)$ and $B=H(S\mid R)$. The cost becomes

$$
\max\{A,\ B,\ I(L;R)+A+B-H(S)\}.
$$

The three charges tie precisely when $I(S;L)=I(S;R)=I(L;R)$. This [identity](../Rati/Condensation/TwoReaderTension.lean) works for arbitrary finite reports. The proof of **which** records win needs more.

For one noisy pair, allow arbitrary finite independent private masks, a hidden random seed, and any finite shared alphabet. The [converse and equality theorem](PARITY_SOLUTION.md) leave just two possibilities, up to symmetries.

* Below $p_\star\approx0.15895568$, announce whether both bits are one. This **gate** costs $h(p)/2$, with $h$ the binary entropy in nats.
* Above $p_\star$, each lab marks a one on a selected fraction of its private draws. Announce the first mark, otherwise the second mark, otherwise neither. The three charges tie. [One scalar search](PARITY_BUDGET.md) sets both fractions. Two differently biased coins suffice.
* At $p_\star$, both win. This is also the [unique maximum](PARITY_PEAK.md) of the optimum. On the same underlying experiment, a gate gives error $p_\star/2$ on each bit. The corresponding errors for ordered announcements are about [39.43% and 39.10%](CONDENSATION_FRONTIERS.md#an-operational-separation).

Some of the record's information concerns **which private draw occurred**. A reader who already knows that draw and a stranger trying to predict parity value that distinction differently. Even the three equal information quantities above concern whole reports.

If the masks must be purchased before $p$ is known, independent draws from one common law require a sharp entropy cap of [0.89712517… bits per reader](PARITY_COMMON_MASK.md) for arbitrarily accurate uniform approximation. The finite law can depend on the desired accuracy. No single finite law is exact for every $p$. This is a separate resource question from choosing the record after seeing the reports.

### Which record should a later scientist keep?

Freeze both encoders at the crossing and change the noise of the fresh pairs. The new question is about a **population parameter**. If only one label stream can be saved, keep the gates. For the purpose of learning the noise they can reproduce the entire ordered stream even if each gate is independently erased with probability about 98.13%, provided the erasures are marked.

The reason fits in one line. When a gate fires with probability $t=(1-p)/2$, the ordered labels have probabilities

$$
\left(q/2,\ r/2-qr\,t,\ 1-q/2-r/2+qr\,t\right).
$$

Only a mass proportional to $qr$ moves when the noise changes. Both mark probabilities decrease as the design noise rises. In fact, [all frozen one-pair optima are ordered](PARITY_FROZEN.md). Compare how much the two public laws change in total variation between **any two distinct test settings**. At a fixed sample size the more sensitive one can simulate the less sensitive one at *every* noise.

Two consequences help interpret the result. No finite number of ordered records can reproduce a single gate exactly at all noises, yet the error of simulating one gate can be exponentially small. And if a wrong guess about the side of the crossing costs the distance to it, a fixed rule on $n\ge169$ gates beats every randomized rule on $43n$ ordered records in worst-case regret. The two codes tie on the original storage objective. Neither the original private files nor an estimate of the new noise reach the later scientist.

Generating a whole stream is harder. At 1% total variation for the [joint law of 250 simulated gates](PARITY_STREAM.md), more than 150,000 ordered records are necessary. The lower bound uses a test that applies also to surveys with different instruments. Mix two populations towards each other until their difference is just large enough to be detected. Any good simulation must preserve almost all their discrimination budget as the tolerance goes to zero.

We also know [exactly how much of the stream survives a round trip](PARITY_STREAM.md#why-a-round-trip-loses-almost-thirty-percent). Start with $1{,}000n$ gates. Keep an ordered archive of any chosen length. From that archive generate gates again. If each simulation has to work at every noise with joint error going to zero, we can return $703n$ gates but cannot return $704n$. Both records had the **same optimal storage cost**. The hardest noise for one conversion is near zero. For the other it is near one half.

The construction uses a [general result about simulation](LEARNING_COIN_CONVERSION.md). A real score on an input record can supply an independent stream of coins at a cost set by its variance relative to a genuine coin. An observation that occurs with constant probability can help. The first announcement tells us nothing about the new noise by itself. It rules out a second announcement, so subtracting a multiple of its centered count reduces the uncertainty about the second announcement rate.

There is now a [complete test for binary targets](LEARNING_PAIR_CONVERSION.md) whose probabilities stay away from zero and one. Suppose mixing two populations mixes both instruments' reading probabilities in the same proportions. Compare their one-reading triangular discriminations $\Delta(P,Q)=\sum_j(P_j-Q_j)^2/(P_j+Q_j)$ for every pair of populations, omitting empty cells. A finite rate $r$ of input readings per output suffices exactly when $\Delta_{\rm target}\le r\Delta_{\rm input}$ for every pair. In one example, half the readings are blanks and the rest have half the desired coin bias. The best fixed unbiased score gives variance ratio $31/3$. Learning which score to use brings the cost down to **10**. No procedure can use a smaller limiting ratio.

What if the new user studies a rare event? They might check whether it happens **even once**. For every outcome whose probability can approach zero, [one extra test](LEARNING_RARE_EVENTS.md) completes the criterion at any finite lower limiting rate. The probability of that outcome must be the mean of a score on the input taking values in $[0,r]$. An ordinary unbiased estimate might need subtraction or a huge multiplier. With just three input symbols the quadratic test can pass at 3 when the actual cost is a million inputs per output. When each of the two outcomes can become arbitrarily rare, the two bounded scores alone suffice.

**How much can a small storage premium buy?** Ask the future scientist for $N$ independent samples of whether the bits disagree. Every optimal one-pair record, frozen at **any** design noise, requires $M/N^2\to\infty$ input records for vanishing joint error uniformly in the new noise. [Mark a fraction $\rho$ of disagreements](PARITY_DISAGREEMENTS.md), using just one private coin. For $0<\rho\le 1/2$, the exact requirement drops to $\liminf M/N\ge1/\rho$. The gate survives intact. Throughout the gate regime one choice of $\rho$ keeps the storage premium below any prescribed positive tolerance. A mark certifies something that no unmarked gate result can certify.

**If the labs can wait for the whole block, keep the count.** For a thousand pairs the number of disagreements fits in ten bits. From it a scientist can simulate the complete observations of both labs **exactly**, for every noise. Just shuffle the disagreements uniformly, toss the first bit of each pair and draw the masks. [Even two noise settings force every exact simulator to preserve the count](PARITY_ARCHIVE.md). This works for any inference about the noise. It does not reveal which original positions disagreed. Appending the count to a record already in use adds at most $\log(n+1)$ nats to the two-reader cost for the entire block.

For a lab that must **encode one pair at a time**, there is a test for every fixed label on the two reports. Tabulate its distribution first on agreements, then on disagreements. How often does a disagreement produce a label that an agreement never could? How much of the variance of a fair disagreement bit does the label explain? The smaller number gives the [exact linear yield](LEARNING_BINARY_RECOVERY.md), the number of fresh bits per record. In one example two instruments both have 75% guessing accuracy and explain $3/8$ of the variance. Even their fair label frequencies agree. Yet one can supply a whole sample using three readings per bit, while the other needs more than every fixed multiple of the squared sample size.

**Can we measure that yield by testing the instrument on a few decisions?** [No fixed finite list works](LEARNING_CERTIFICATE_TESTS.md), even with six labels, arbitrarily high accuracy, the exact survey strength and the fair output law. Try a different procedure. Reward a true claim by one and charge a growing penalty for a false one. Abstention pays zero. Add the two conditional expected rewards. When two distinct penalties give exactly the same optimal value, it is the certificate probability. This always happens eventually for a finite instrument. With just a finite set of labeled examples in addition to the original list, the worst-case mean squared error of estimating this probability is still $1/4$.

If every positive false-input probability is at least $d$ with $0<d\le1/2$, this changes. Suppose we know the distribution on true inputs. Collect $m$ false-input readings and add up the true-input probabilities of the labels that never appeared. Multiply by $1/(1+\sqrt q)$, where $q=(1-d)^m$. Its [exact worst-case squared error](LEARNING_CERTIFICATE_CALIBRATION.md) is $q/(1+\sqrt q)^2$. No rule can improve it. Under this assumption a sample can tell us much more about evidence for a rare event.

Now estimate both rows from data. Set $d=1/2$ and take 100 true examples. With **two** possible readings, nine false examples buy the full value of knowing the false row, giving error $1/484$. With **three** possible readings, [no finite number suffices](LEARNING_CERTIFICATE_LABELS.md). The third label lets the same sensor present both problems at once. We might overlook a possible false label and still need to measure the frequency of a genuinely conclusive label. That interaction can increase the leading error by a sharp factor of $4/3$.

## 3. An observation that supports future decisions

There is a larger improvement available by changing **how many pairs the encoder sees at once**. [Two pairs already suffice](CONDENSATION_TWO.md) at every interior noise to lower cost per pair and lower both mean prediction errors relative to any optimal one-pair scheme. Five labels and one independent coin of the same bias per lab suffice. This averages over positions.

At the crossing these are useful design points. Errors are mean errors of predicting the two bits from the shared record. The two readers still decode without error.

| Goal | Excess per pair in nats | Error |
|---|---:|---:|
| Use the one-pair gate | 0.21897 | 7.95% |
| Keep its accuracy and encode long words | 0.16044 | 7.95% |
| Keep its cost and encode long words | 0.21897 | 5.71% |
| Minimize limiting cost, then minimize error | 0.06465 | 15.90% |
| Minimize limiting cost, then hide each position | 0.06465 | 50% |

The last four rows are [limits for independent repetitions](CONDENSATION_PREDICTION.md). At a fixed positive length there is a [strict price gap](CONDENSATION_LENGTH.md), even with arbitrarily large finite private masks. The first improvement saves about 27% at the gate's accuracy. The cheapest possible price sacrifices that accuracy.

**Can we do this without knowing the noise?** For the fourth row, [one deterministic table per length](PARITY_ARCHIVE.md#one-table-for-every-noise) works across the entire noise interval and all finite independent mask laws. At 1,000 pairs it costs less than **102 nats in total excess** even at the hardest noise. Repeating the one-pair rule at the crossing costs over 218. Publish the count and a forecast word. The count retains the exact experiment for studying $p$. On every input, the forecast gets at most that many positions wrong on either word. The table's per-pair cost approaches the minimum uniformly. This is an existence result. The ten bits above cover only the count.

For the **second row**, even the gate's stricter accuracy can be [matched without knowing the noise](PARITY_ARCHIVE.md#matching-the-gate-with-the-noise-unknown). Allow two different forecasts and retain the count. The same table at length 1,000 works at every noise, with mean error at most $p/2$ on each side. At the crossing this saves **over an eighth** of the gate's cost. More generally, choose any fraction $0<c\le1/2$ and require errors at most $cp$. The extra cost over the limiting optimum is at most $3.43+4\log(n+1)$ nats for the whole block.

In fact we can [follow the entire prediction curve](PARITY_ARCHIVE.md#every-fraction-of-the-noise) when nobody knows $p$. Choose the fraction $c$ in advance. For $1/2<c\le1$ the same guarantee costs at most one more nat, giving $4.43+4\log(n+1)$ in all. The trial uses a single common guess at disagreement frequencies up to $(c-1/2)/c^2$ and two guesses above that. The two price expressions meet with identical slopes. Even if the count selects the wrong side, fitting the forecast to the count costs at most two nats on average for the whole block. At zero error, publishing the original pair of words is exactly optimal.

**Why can the last two rows coexist?** Look at a position chosen uniformly and independently, together with the whole shared record. The most informative observation possible at the least limiting price is a fair bit $B$ with the following meaning. Given $B=b$, the sampled pair equals $(b,b)$ with probability $1-3p/2$. Each of the other three pairs has probability $p/2$.

Every attainable finite observation is a [randomized function of this bit](CONDENSATION_EXPERIMENTS.md), and every such function is attainable. Discarding the bit is one option. Keeping it lets the scientist optimize each new payoff on just two posterior distributions. For example, $B$ predicts either bit with error $p$, yet gives **no improvement at all** in guessing whether the bits disagree. The conditional probability of disagreement is $p$ in both rows.

To compare two records $K,L$, let $\delta(K,L)$ be the smallest worst-state total variation error in producing $L$ by randomizing from $K$. This equals the [largest advantage of $L$ over $K$](LEARNING_COMPARISON.md) over priors and finite decision problems with payoffs in $[0,1]$. This is a way to test a record *before* learning what the next user will ask. Equality on a couple of prediction tasks usually falls short. At $p=1/5$, [two records tie on both bits](CONDENSATION_ACTIONS.md) yet one gains $1/15$ on a three-action problem.

**There is a small test at the top.** If the record is a readout of $B$, a single prediction at error $p$ certifies equivalence to $B$ for every later decision. If the record is arbitrary, add [one five-action table](CONDENSATION_TRANSFER.md). At $p=1/5$, the two checks are at least 80% accuracy on one bit and no more than 0.70 optimal reward on the table. No single payoff can certify this among arbitrary observations. A table score of 0.71 allows at most $7/90$ extra value over the reference on any later task. [Four outputs suffice to attain that bound](CONDENSATION_TRANSFER.md#how-much-can-a-small-excess-hide).

### How far does this generalize?

**What does it cost to promise an observation?** [Charge the information it brings beyond each lab's report](CONDENSATION_DISCLOSURE.md), and beyond both reports together. The remaining problem is ordinary condensation with the same observation attached to both reports. This works for any finite randomized instrument. If the joint charge for the instrument itself, including the remaining dependence between reports, exceeds both individual charges, a more informative forecast strictly improves the price.

**What if we cannot even specify the family of sources?** Agree on a finite alphabet and a sample length. [One deterministic encoder](CONDENSATION_UNIVERSAL.md) sees just the visible pairs. It gives the labs lossless recovery with their private files, approaches the least excess uniformly over all iid laws, and lets a later scientist simulate the joint sample law exactly. This includes missing pairs. One sequence achieves [logarithmic total overhead at every fixed law](CONDENSATION_ADAPTATION.md), with a coefficient set before seeing the law. Even for changing laws the [overhead divided by $\sqrt n$ tends to zero uniformly](CONDENSATION_UNIFORM.md). The scientist can test the probabilities and correlations. The original order can be lost.

**Can a reader also use an instrument on the actual observation at a random position?** Fix its conditional output laws and a tolerance. A [single table with two readers](CONDENSATION_DESIGN.md) preserves the sample experiment exactly and simulates the requested instrument with that tolerance for every source. This costs the same limiting price per draw as if we knew the law and only required the instrument. At zero tolerance the very same decoder reproduces every target row exactly.

**What if the labs agree in advance how often each bill counts?** With any fixed weighting the total excess over the weighted optimum is [at most logarithmic uniformly in the source](CONDENSATION_WEIGHTS.md). The minimax price is the maximum over weights of these weighted optima. A single weighting need not realize it at every law.

**What if they choose the weights after storage?** At exact simulation [the smallest worst regret](CONDENSATION_REGRET.md) is the ordinary rate after giving both labs the instrument output. A file can match all weighted optima within logarithmic overhead for every source exactly when each output's report graph is a disjoint union of stars.

The trick for statistical reuse is to separate two jobs. Within a fixed histogram all arrangements are equally likely, so choose the best labeling there before seeing any probabilities. Keep the histogram too. For three possible pairs and 1,000 trials, the statistic alone needs exactly **501,501 labels**. Two specially chosen test laws already force this much. Even with one constant report and one fair bit, statistical reuse changes the price from zero to the entropy of a binomial count, within a constant of half a logarithm.

A [single decision test](CONDENSATION_UNIVERSAL.md#one-forecast-can-certify-the-whole-archive) suffices. Ask for a probability forecast of which of the two laws generated the data. Match the full sample's best expected quadratic score. The smallest possible menu for a single certifying test has exactly as many answers as the smallest archive has labels. To see the lower bound, store just the best action. This preserves the score, so that action must itself suffice as an archive.

For **any finite reference and its summaries**, [one bounded task](LEARNING_DECISION_TESTS.md) suffices. Its smallest possible action menu has the number of distinct posteriors of positive probability. With an arbitrary replacement, two tasks suffice when the reference has linearly independent columns. The proofs give bounds for approximate success and allow the replacement's alphabet to grow.

For **any finite two-reader source**, [one optimization on one draw](CONDENSATION_GENERAL.md) gives the price of a requested public observation. Choose a forecast that can simulate it, then minimize the forecast price. The price for approximate simulation in both directions at a random position also buys exact views on every preselected group of $k=o(n)$ positions. The same message works for all these groups. The statement allows small slack in price per pair.

The [finite overhead](CONDENSATION_PRICES.md) distinguishes guarantees that look identical in the limit. For noisy parity and $2\le k\le n$, providing the full bit on each such group costs order $\sqrt{nk}$ extra nats in total. Erasing the bit with any fixed positive probability drops the order to $k\log(en/k)$. Selecting positions **after** reading the record is a different experiment.

## 4. How many labels should we save?

[One observation, three memory budgets](CONDENSATION_RECORDS.md) gives a different answer to each use of a concept. An agent has one of three possible reward gaps. Its first two actions nominate a gap. With a signal decaying like $n^{-\alpha}$ for $0<\alpha\le1/2$, a scientist can eventually tell from the later actions whether that nomination was right. Any two gaps can be left together by the same negative answer. All three can never be left together by the limiting experiment.

* **One label** keeps every learnable fact. A fact has to agree on every pair.
* **Three labels** keep every reliably solvable choice. Name a pair containing the truth. The pair can depend on the observed history. In this action model the same label will eventually stay put, almost surely.
* **Six labels** keep every expected decision value. There are three possible singleton posteriors as well as three pair posteriors.

The general calculation uses the [common probability mass](../Rati/Learning/JointOverlap.lean) of each group of states. Facts need the connected components of the pair graph. Choices need the maximal groups whose common mass persists. Values need the full posteriors. The exact counts above are for a finite limiting experiment with accumulating evidence. A stored label is the result of processing the history, so bounding its alphabet leaves the working memory of the encoder open.

Weaker evidence reverses part of this ordering **across experiments**. Make the same signal fade faster, with $\alpha>1/2$. The counts become **one, one and a growing alphabet**. Every hypothesis survives, so every reliable choice has an acceptable constant answer. The posterior probabilities still shift by amounts that depend on the history. [The exact memory threshold](LEARNING_FORECAST_MEMORY.md) distinguishes a list of six forecasts from a distribution of forecasts with no atoms.

## 5. What if small losses are acceptable?

For **any two-state instrument**, save one of $m$ labels before learning the recipient's prior or decision. Under payoffs in $[0,1]$, the sharp worst loss of optimal expected value is

$$
\frac{1}{(m-1+\sqrt2)^2}\quad\text{for deterministic records},\qquad
\frac{1}{2m^2}\quad\text{with randomization}.
$$

[Ten labels](LEARNING_TWO_STATE_RECORDS.md) suffice for half a percentage point with one binary choice per reading. Eleven readings can force that loss. The same theorem prices a limit on the entropy of each choice and an independent, uniform draw with an odd number of outcomes. The private randomness here helps serve unknown future users. In the original parity problem the reader also has a private report to reconstruct.

## 6. Where should we compress?

Suppose each of $N$ people draws a private trait $x\in[-1,1]$ from an unknown population and produces $m$ actions, each an independent sign given $x$, with mean $\tanh(dx)$. Take [fresh samples](SLT_BATCH_MOMENTS.md) with $d$ falling to zero. The scientist wants the population's $k$th moment. With noiseless communication, everyone can answer the same deterministic yes-or-no question. Take $k$ disjoint blocks of actions, vote by majority on each, then send their parity. For $k=2$ the answer says whether the two votes agree.

Write $b=\min(1,md^2)$ and let $S$ be the [sum of the link strengths](SLT_LINKS.md), one input bit per person. Eventually each record must contain at least $k$ actions. The [sharp thresholds](SLT_BATCH_BITS.md) for a positive order $k$ are

* **Each person sees their own record.** We need $Sb^k\to\infty$. Asking later questions in response to earlier answers gives exactly the same boundary.
* **A sender sees the whole panel first.** We need $Nb^k\to\infty$ and $S\to\infty$ separately. The sender can estimate the answer first and then transmit it.

For any continuous target the test is whether those accessible moments determine it. In [one example](../RatiSLTExamples/PanelPooling.lean), pooling first recovers the entire distribution, while individual answers through exactly the same links can recover only constants. Marking the lost reports instead of silently corrupting them also restores local recovery at the same single-bit accuracy.

Even the **set of possible explanations** can decide how much we need to save. With two actions per person and a sufficiently large crowd, [any known countable list](SLT_POPULATION_LISTS.md) allows exact identification at each entry with probability tending to one. Over all populations, even the third moment can escape every estimator. A guarantee at every member of a dense list can fail to be uniform on that same list.

## 7. How many different questions should we ask?

Give everyone the same [two actions](SLT_GATE.md). Ask whether both were positive. This one bit still identifies every entry of a known countable list given enough people. On the whole population space, it retains just the continuous functions of the mean.

There is a test that uses **the target itself** to decide what any common question must measure. Put two populations into the same background in the same proportion. Do they give the same answer for every background and proportion? When one common question can learn the target, this is precisely equality of a [single population mean](SLT_COMMON_QUESTION.md). The target fixes that mean up to scale and offset. The same test works even when the common question changes at every stage.

* For $M_1+M_2$, ask whether the two actions agree, except with probability $d/(1+d)$ when the person reports the first sign. The coin's entropy tends to zero. No fixed finite list of tables can do this by choosing just one table per stage. A private draw from $M$ equally likely outcomes works exactly when $\min(1,Md)\to1$ and $Sd^4\to\infty$.
* For variance, $M_2-M_1^2$, no common question works. Every continuous individual score takes the same average on the equal mixture of $-1,1$ as on some point mass. Their variances differ by one. [Two questions](../RatiSLT/BatchVariance.lean) suffice as soon as the second moment is available. Each person still sends one bit.

The same test under mixing gives the [exact number of preassigned questions](SLT_DIMENSION.md) for any continuous decision. Count the minimum number of individual averages that determine the answer. They can be chosen so that equality of the averages means precisely interchangeability in every background. This removes redundant measurements, including any that the experiment cannot supply.

Here is a useful pair to remember. Summing ten moments costs one question. Squaring each first and adding the squares costs **ten questions**. For the latter decision $F$, the difference

$$
  2F(\mu)+2F(\nu)-4F((\mu+\nu)/2)
$$

is the sum of the ten squared moment differences. A substitution that works in every background must preserve all ten. [The example](../RatiSLTExamples/QuestionCount.lean) holds the people, actions and links fixed.

An adjacent question is the [cost of getting the answer wrong](SLT_PANEL_MINIMAX.md). When short records are the only obstruction, the sharp limiting worst squared error for a continuous scalar target is one quarter of its largest squared difference on laws agreeing on every available moment. With an estimable mean and at most two actions, the third moment costs exactly $1/16$ in squared loss. The second action can reveal the second moment perfectly in the limit and still buy no reduction in this loss.

## 8. What can one follow-up do?

Compare variance with the **mean absolute deviation** $A=\mathbb E|X-\mathbb E X|$. Both measure spread around the mean, both lie in $[0,1]$, and both give the same stark result with one common question. At any panel size the constant estimate $1/2$ is minimax for squared error. Some homogeneous population and the equal mixture of the endpoints give exactly the same distribution of replies.

Two preassigned questions suffice for variance. [For mean absolute deviation](SLT_FOLLOWUP.md), any preassignment needs a growing list. To see why, mix a little of the unknown population into a group concentrated at $z$. The initial rate of change of $A$ is

$$
 |\mathbb E X-z|+\mathbb E|X-z|.
$$

At $z=-1$ this reveals the mean. Subtract the first term and take the right derivative in $z$. The result is twice the distribution function minus one. Thus **the whole law** is needed to decide which populations can replace each other in mixtures. Even this one number imposes the evidence requirements of learning the whole distribution.

Yet **two questions on each run** suffice. One group estimates the mean. The researcher rounds its estimate to $z$ and asks the second group about distance from $z$. Each person answers just once, still with one bit. The list of possible second questions has to grow, however slowly. Charging for that entire list gives a general theorem. In the fresh panel and nested history models, even a researcher choosing again after each reply can be matched for consistency by a preassignment with the very same list sizes. The construction can change the questions.

## 9. What does keeping yesterday's data buy?

In the [two-action experiment](SLT_RETAINED_PANELS.md), keeping only today's raw panel leaves limiting minimax squared error $1/16$ on the third moment and $1/64$ on mean absolute deviation. Save yesterday's panels too and both losses can go to zero. Different known mismatches supply different combinations of moments. One rival population has to explain them all. With mismatch $1/\log(i+2)$, even **one new person per period** with two actions suffices to learn the whole law.

What if we throw away the two actions immediately and keep one answer, **were both positive?** [This also learns the whole law](SLT_RETAINED_BITS.md). Just four of the sixteen yes-or-no tables work at every attainable order. A fixed question works because its answer at a new mismatch supplies a new population average. This explains why the lower bound on the number of questions for a fresh panel can coexist with a single question for the archive.

More generally the receiver can choose one question per date before seeing any answers. One such schedule works for every continuously estimable decision achievable by a local researcher who can change the question after every reply. This allows arbitrary finite-output links. On noiseless links it matches keeping all the actions for consistency. Both the amount of stored data and the computation can grow. The result gives no bound on the number of dates needed to answer a particular question.

There is a caveat about priors. With only one action per person and mismatch $1/\sqrt{i+1}$, consider [two populations indexed by a continuous parameter](SLT_POOLED_PRIOR.md). Both have mean $t/2$. Their second moments are $t/2$ and $t/2+1/2$. Their action laws agree at every mismatch. A scientist who knows the branch can learn the second moment. With equal prior weight on both branches the limiting Bayes squared error is $1/16$. Two independent prior draws almost surely have different $t$, so almost every pair can be told apart. The ambiguity lies along the matching values of $t$. The right test needs one set of prior probability one on which the accessible moments determine the answer.

## 10. Can we act well without knowing the value?

Choose $-1$ or $+1$ to predict a fresh trait. Under squared loss, knowing the mean is enough to choose. Suppose one population puts everybody at zero and another splits them equally between the two endpoints. Both give fair signs, forever, for one action per person. Any prediction is optimal. Its expected loss is 1 in the first world and 2 in the second.

Now put a multiplier $c>0$ on the cost of a positive prediction. Its advantage becomes $2(1+c)M_1-(c-1)(1+M_2)$. With one new person per date and mismatch $(i+1)^{-\alpha}$, equal prices require $\alpha\le1/2$ and one sign. For **any fixed $c\ne1$** we need $\alpha\le1/4$ and at least two signs per person. For one sign and a learnable mean the [limiting worst Bayes regret](SLT_PREDICTION.md) is asymptotic to $|c-1|/4$ near equality. An abrupt change in what can be learned can coexist with a small cost of acting on what remains.

[One bit per person](SLT_TABLE_DECISIONS.md) attains the two-sign thresholds. Ask whether both were positive. The very same record also supports a second task in which a different option is bad at each of several populations and the remaining options tie. Even when any two populations have an optimal choice in common, the whole group might lack one.

There is even a [test for spending an equal budget of actions](SLT_EQUAL_ACTIONS.md). Each date, ask one person for two signs, or take one sign each from two independent people. For retained records with $d_i=(i+1)^{-\alpha}$, $\alpha>0$, and price eventually in $[1/2,2]$, paired regret is of smaller order precisely when $\alpha\le1/4$ and $|c_n-1|n^{1/2-\alpha}\to\infty$. The product of two signs from one person measures spread. With two different people the product no longer does that. The [rates for higher moments](SLT_MOMENT_RATES.md) specify how quickly each new order can be learned.

How fast may the stakes grow? For one new person per period, two signs each and mismatch $(i+1)^{-1/8}$, consider a price of $n^\delta$ for $\delta>0$. The [fraction of the no-data regret](SLT_UNIFORM_PRICES.md) left after seeing all $n$ panels has order $\min\{1,n^{\delta-1/4}\}$. Both moments can be learned. Below $\delta=1/4$ the records eventually save almost all the regret. At equality the fractions saved and left over [both stay bounded away from zero](SLT_VALUE_LIMITS.md). Above it the records save a vanishing fraction. Replacing the price by its reciprocal gives exactly the same fractions at each date. For [polynomial menus](SLT_POLYNOMIAL_RATES.md) compare only the coefficients on which essential actions differ. Multiply each difference by the corresponding moment error. This gives the regret rate for fixed payoffs and, under a uniform condition on the winning regions, for moving payoffs as well.

**Who picks the prior, and when?** For this same design take $\delta=1/3$. Then [every fixed prior learns](SLT_FIXED_PRICE_PRIORS.md) in the sense that its integrated Bayes regret tends to zero. Yet the supremum over priors tends to 4, the same limit as with no data. To get the latter result the difficult priors must change with the date. The separation holds throughout $1/4<\delta\le3/8$. For a fixed prior it is enough to study records from the population concentrated at $+1$. Its prior mass times the [expected posterior cost of predicting positive, clipped at 4](SLT_ENDPOINT_POSTERIOR.md), gives the integrated regret up to vanishing additive error. The posterior still uses the full prior.

For a fixed prior with an atom at the endpoint, a more general [price threshold](SLT_WEIGHTED_PRICE.md) comes from weighting each nearby population by the cost of acting incorrectly there. Suppose the experiment has resolution $1/T_n$ and satisfies the proximity and likelihood conditions in that result. Multiply the cost-weighted prior mass within that resolution by the price. When the product tends to zero, regret vanishes. When it diverges, regret approaches the atom's full contribution. If it stays between positive constants, regret stays away from both extremes. The logarithmic part of the volume can decide what happens at a critical power.

In the [retained signs model](SLT_PREDICTION_VOLUME.md) the resolution is explicit. If each person in group $i$ gives $m_i$ signs of mean $\tanh(d_i X)$ and there are $N_i$ people, use $B_n=\sum_{i<n}N_i m_i d_i^2$. For $B_n\to\infty$ and bounded $m_i d_i^2$, the relevant neighborhood has width $1/\sqrt{B_n}$ in the population mean. We can read off a price threshold from the cost-weighted prior mass in that neighborhood.

The distribution of the mean can be [identical under two priors](SLT_EQUAL_MEAN_PRIORS.md) with opposite conclusions. Give both the same atom at the population concentrated at $+1$. Otherwise choose $u$ uniformly on $[0,1]$. A fraction $u$ at $-1$ and the rest at $+1$ has the same mean as putting everybody at $1-2u$. The positive prediction costs $4u$ and $4u^2$ respectively before multiplying by the price. At price $B_n^{5/4}$, the first prior loses all the value of data in the limit. The second retains all of it. This compares fractions of the respective no-data regrets. The observation laws can differ.

The conflict sharpens if we insist on [using one rule under both priors](SLT_RISK_BUDGET.md). In that same example, any rule whose regret vanishes under the second prior must have regret growing **faster than** $B_n^{1/4}$ under the first. Conversely every eventually positive budget growing faster suffices. At price $B_n$, any diverging allowance works and a fixed allowance never does. This measures the cost of committing to a decision procedure as well as to a record.

Could we tell that the analysts disagree by comparing their evidence? At price $B_n^{5/4}$, conditional on the pure $+1$ population, the [Bayes factor tends to one and the posteriors merge in total variation](SLT_POSTERIOR_MERGING.md). Yet with probability tending to one the analysts make opposite predictions. The price amplifies a difference on a shrinking set of alternatives. The conditioning event has fixed positive probability under each prior.

**Even agreement can be misleading.** In a [different example](SLT_EQUIVALENT_PRIORS.md) the two fixed priors have the same null sets, can be arbitrarily close in total variation and have the very same distribution of the mean. At price $B_n$ each Bayes rule learns under its own prior. The rules agree with probability tending to one under either prior. Use the first rule under the second prior and the probability of a mistake still vanishes, yet the expected regret tends to infinity along a subsequence. The losses on a shrinking set of histories decide the outcome.

There is also a [precise price for committing to a rule](SLT_COMMON_RULE.md). In the retained sign model above, at price $\sqrt{B_n}$, every fixed prior admits a rule whose regret tends to zero. Even a countable list of priors can share a rule. Reverse the order of choice and **any countable list of rules misses some single fixed prior**. Below this scale, when the ratio of price to $\sqrt{B_n}$ tends to zero and the price diverges, one rule works for each fixed prior. Convergence uniform over the priors can require a lower price still.

A [confidence requirement](SLT_CONFIDENCE.md) changes the available evidence. Insist on missing the pure positive population with probability at most $e^{-U_n}$, with $U_n$ growing. In this model the resolution becomes $\sqrt{U_n/B_n}$. At price $B_n^{2/3}$ and $U_n=\sqrt{B_n}$, both equal-mean priors above allow learning without that constraint. With it, one still allows learning while the other forces expected regret of order $B_n^{1/6}$ at best.

The same calculation gives [rates even without an explicit confidence constraint](SLT_REGRET_CORRECTION.md). Start with a fixed atom at the pure positive population. Otherwise take $v$ uniformly from $[0,1]$. Move a fraction $\sqrt v$ of the population down by $2\sqrt v$, or move everyone down by $2v$. Both have mean $1-2v$. At price $B_n$ both Bayes regrets vanish, but their respective orders are $B_n^{-1/4}(\log B_n)^{5/4}$ and $B_n^{-1/2}(\log B_n)^{3/2}$. A rule that very rarely errs at the atom incurs costs on a wider neighborhood around it. Balancing these two contributions gives the logarithmic factor.

Suppose the cost $c_n$ approaches one as we collect more data. With one sign from one new person per date and $d_i=1/\sqrt{i+1}$, the [worst Bayes regret](SLT_MOVING_COST.md) is of order $|c_n-1|+1/\sqrt{\log n}$. So we can compare the price change to the sampling error. More generally, at **any finite sample size**, the largest difference in a population average between [two sufficiently similar populations](SLT_PANEL_RATES.md) determines its best worst-case squared error within a factor of four.

The general test for a finite menu is a common optimal action on each group of populations agreeing on the accessible moments. For [expected utility](SLT_ACTIONS.md) this simplifies. Remove actions that are never needed and compare the remaining **payoff differences**. It suffices, and is necessary, to estimate those differences. A term that shifts every payoff equally may change the value of the experiment to its owner while leaving every choice intact.

## 11. How many questions should we prepare before seeing the prices?

Return to a **fresh panel** where only the latest replies are available. Once the first two moments can be learned, one tailored question suffices for any specified price $c>0$. [Any two distinct prices require two questions](SLT_PRICE_QUESTIONS.md). The same two work for every fixed positive price. Each person still sends one bit.

The reason is that choosing well can reveal a number. For a product of independent records we can replace each entry by a known background draw with a specified probability. A good decision rule on these simulated mixtures can tell us how far the unknown population is from indifference. Vary the background to recover the payoff difference. Two prices give two independent equations in $M_1,M_2$. The lower bound survives even if we allow feedback and only require pointwise success. The number of questions counts every one on the list, including unused branches.

The one-question design has its own cost. With two signs each, give everyone an independent private uniform draw from $m_i$ possibilities. For a known price, in addition to enough evidence, the product of $m_i$ with the mismatch must approach at least $|c-1|/(2(1+c))$. This [sharp threshold](../RatiSLTExamples/PriceGrid.lean) is $1/4$ at a threefold cost. Even a tiny fixed asymmetry rules out **every fixed finite set of common tables** for fresh panels. Keeping yesterday's replies lets one deterministic question do all those jobs.

## 12. How much can a wrong choice cost today?

It is possible to keep [exactly the same cumulative evidence budget](SLT_EQUAL_BUDGET.md) at every date in two surveys and make their regrets differ by **any prescribed factors**, even as both tend to zero. The surveys use different numbers of people. To assess a design today, look at the actual probability of each possible record. A [stronger control on headcounts](SLT_MATCHED_PANELS.md) matches the numbers of people at every date and keeps the mismatches within a factor of two. In that construction the budgets agree at every two-panel checkpoint and the regret gap can again exceed any prescribed factors at those checkpoints.

Consider a choice between two actions. Find two populations that give similar record probabilities but favor opposite actions by **exactly the same amount**. Maximize that common stake $B$. Similarity means that triangular discrimination of the expected counts is at most two. The [finite-sample result](SLT_BALANCED_MARGIN.md) is

$$
 B/8\ \le\ \text{worst Bayes regret}\ \le\ B.
$$

The constants are sharp. The rule can add one bounded score per record and compare the sum to a threshold. It can be chosen before knowing anyone's prior. For the lower bound one equally weighted pair of populations suffices. The result assumes independent finite records and continuous record probabilities and payoff differences that respect mixing on a compact model. Payoffs can change at every horizon. For [larger menus](SLT_MENU_RATES.md) we have bounds with constants depending on the menu.

With one observation that says yes with probability $(1+m)/2$ and advantage $m$, the stake is $1$, but copying the bit costs at most $1/8$. Equal prior weight on means $\pm1/2$ forces that much. At the other extreme, if positive predictions cost 99 times as much and we see nobody, the full range of the payoff difference has width **400**. We can choose well enough to bound regret by **4**. The [actual worst Bayes regret](SLT_RELATIVE.md) is **3.96**. A wide range on just one side of indifference can be almost irrelevant to the decision.

**What if the evidence is preserved perfectly but the scientist must use one rule?** In a [sign experiment with a family of priors](SLT_SHARED_RATES.md), let $\ell>0$ control how much probability each prior gives to populations close to unanimous agreement. A rule can match each prior's optimal regret up to a prior-dependent constant precisely when the list of exponents is bounded above. Every finite prefix of $1,2,3,\ldots$ works. The full list fails. Yet for any prescribed sequence $E_n$ tending to infinity, one deterministic rule works for all positive exponents with regret ratios diverging more slowly than $E_n$. Preserving the experiment allows a later user to choose a different rule for each prior. Committing to a rule first can cost an unbounded factor.

Even when each analyst uses their own optimal rule, a [shrinking point mass](SLT_MOVING_SWITCH.md) can change the price of a mistake. Let the fraction of dissenters be uniform on $[0,1]$ except for probability $p$ of unanimous agreement. At price $T=\sqrt B$ for evidence budget $B$, the ratio of optimal regret to that with no atom has order $1+\log(1+pT)$ for $p\le 1/2$. Taking $p=B^{-1/4}$ makes the priors converge in total variation while their regret ratio grows logarithmically. Both regrets still go to zero.

## Where the other parts of Rati fit

* **Learning from actions.** In the [four-demonstrator example](SLT_INFORMATION.md), sufficiently persistent vanishing probes reveal the sign of a reward while two magnitudes remain indistinguishable. One bit can be enough for choosing an action and leave the size of its benefit uncertain. For a finite set of candidate states, a label is learnable with vanishing worst-case error precisely when every differently labelled pair becomes distinguishable.
* **One history and many histories.** One demonstrator may never reveal a nonconstant fact about their reward. In the [saturating response model](SLT_POPULATION.md), the family of all finite record laws across demonstrators still determines the population reward law for positive amplitude and bounded response coefficients. On compact parameter sets, [one bit per person](SLT_ONE_BIT.md) suffices to learn the distribution weakly as panel sizes and record lengths grow, provided a growing list of binary questions is available. A mean can use one common randomized question. A whole distribution of an infinite-range feature cannot. [Marked erasures and unmarked flips](SLT_LINKS.md) of equal guessing accuracy can even give opposite answers to whether learning is possible.
* **Knowing when to commit.** At the mask threshold a revisable learner can eventually get the answer right almost surely. A procedure with at most a 5% chance of ever answering incorrectly, uniformly over populations, can [answer at all on at most 10% of streams](LEARNING_STOPPING.md) at the tie. Learning a label and recognizing when it is safe to rely on it are distinct requirements.
* **Memory and interventions.** Restoring a deleted premise changes [the required memory](DECISION_MEMORY.md) from zero bits to one per conclusion. Two circuits that agree passively can [disagree under a change to their inputs](PATTERN_PHYSICS.md). To cover those uses, include the permitted interventions in the comparison. A theorem about the original observation law alone gives no such guarantee.

There are useful external coordinates for the mathematics. The finite charges are the [tension vector of Prabhakaran and Prabhakaran](https://arxiv.org/pdf/1206.1282#page=3) plus $H(S\mid L,R)$ in every coordinate. The [many-pair limit](CONDENSATION_BLOCKS.md) minimizes the largest tension coordinate, locating a particular point on the [Gray–Wyner region](https://arxiv.org/pdf/1206.1282#page=12). [Yu's solution for the doubly symmetric binary source](https://arxiv.org/pdf/2212.14696#page=3) gives the wider rate geometry. Asking which observations suffice for every later action is the [Blackwell comparison of experiments](https://doi.org/10.1214/aoms/1177729032). Here we can also ask how expensive it is to realize the comparison with an actual shared record.

The survey side is close to [inference under information constraints](https://proceedings.mlr.press/v99/acharya19a.html) and [testing convex hypotheses](https://arxiv.org/abs/1311.6765). There is a useful division of labor here. Comparison of experiments asks which future uses are preserved. Local statistical bounds tell us whether the samples can supply them. The entropy charges tell us how expensive it is to make them available to several readers.

## What should be unified?

Take the same proposed record through three tests. First choose the **permitted changes of context**. Can the recipient vary the price, add a background population, inspect a second position, or observe private information? Second specify **what success means**. Reliable answers, optimal choices and preservation of every expected value impose different requirements even on the same data. Finally count the **resources** needed to pass that test. These include the alphabet that survives, the occupied entropy, the number of available questions, the private draw and the evidence from all people.

**Can the designer wait for the question?** Fix a finite reference experiment and a source for pricing storage. Even if every prior and bounded task gets its own code at its own block length, [one design matches them all](CONDENSATION_MINIMAX.md) at the same limiting budget and loss. A single task witnesses the entire unavoidable loss. In the reverse direction, fix the tolerated loss. One distribution on the readers and their union witnesses the full necessary price at every length.

A more general question is how to minimize the entropy charges when the reference itself can change with the context. For two actions, the balanced margin gives a finite-sample test on each proposed design. We have an [exact order](PARITY_FROZEN.md) and [sharp rates with vanishing error](PARITY_STREAM.md) for the two tied codes when the encoder is applied separately to each independent pair. The [general binary conversion test](LEARNING_PAIR_CONVERSION.md) gives explicit constraints for optimizing over the encoders themselves when the laws respect mixtures. [Rare outcomes](LEARNING_RARE_EVENTS.md) add constraints on the allowed score values. With independent short blocks we can still treat a block as one observation. A joint encoder over the whole sample can destroy that product structure.

## What I would try next

These are research proposals. The linked results above describe what has been proved.

1. **Make validation informative for large records.** [Two one-sided checks](CONDENSATION_VALIDATION.md) control the risk of a false certificate on fresh data without an alphabet penalty. When no label appears twice, the empirical optimum is 1 even for pure noise. Can we characterize the sample size needed to distinguish a useful representation from a hidden codebook?
2. **Find the best one-pair archive for a range of future noises.** The [two optimal parity codes](PARITY_STREAM.md) lose nearly thirty percent on a round trip. At each allowed storage cost, choose the fixed encoder giving the smallest worst conversion cost into a desired instrument. For disagreement, [a rare mark](PARITY_DISAGREEMENTS.md) already changes the required sample growth. What is the smallest premium at each prescribed linear rate? Can we do better by changing the gate itself?
3. **Count questions at a fixed error tolerance.** Between one question and perfect consistency lies a quantitative problem. For mean absolute deviation, a grid of possible centers gives an immediate approximation. What is the best possible error with $k$ preassigned averages? Compare it to two successive averages with a $k$-symbol feedback message, including sampling and transmission noise.
4. **Price a short, usable code.** Compare the explicit two-pair table to a certified optimum at small lengths, with a forecast constraint. The [one-pair intermediate budgets](CONDENSATION_FRONTIERS.md#from-finite-decisions-to-a-transfer-experiment) and the best practical approach to the limit deserve separate attention. Can a small encoder keep the exact count while approaching the [uniform guarantee](PARITY_ARCHIVE.md#one-table-for-every-noise)? Can we implement the two-forecast guarantee with bounded delay and a quantified working memory budget?
5. **Turn the archive into a small learner.** The existence proof can use the whole sequence of designs in advance. How much of that knowledge can be dispensed with? For a fixed moment, find an explicit online estimate, put a sample size on the harmonic boundary case and count the bits of working memory.
6. **Separate the cost of inference from the cost of adaptation.** For a fixed finite alphabet, exact statistical reuse can [force logarithmic total cost](CONDENSATION_UNIVERSAL.md#what-remains-open). [Two independent adjustments](CONDENSATION_ADAPTATION.md#why-each-reader-can-be-adjusted-independently) give logarithmic total overhead for every fixed source. [Near-optimal scores agree uniformly](CONDENSATION_UNIFORM.md), ruling out a positive square-root leading term even for changing laws. How fast do they agree as the optimality gap shrinks? A quantitative answer could yield a uniform logarithmic theorem.

For the broader catalogue, see [What survives compression?](CONDENSATION_FRONTIERS.md). The [original guide](CONDENSATION.md) follows the condensation paper and records the assumptions behind the formalization.
