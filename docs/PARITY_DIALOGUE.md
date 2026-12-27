# What one reply buys

At $p=0.0953765345\ldots$, two senders can use the **same pair of binary masks**, the **same first message** and **three possible transcripts**. Both conversations are optimal. Here is the difference a change in the reply makes.

| Reply after a miss | Worst excess | Error predicting the first bit | Error predicting the second bit |
|---|---:|---:|---:|
| Report the bit | $0.28336654$ | $8.59\%$ | $0.95\%$ |
| Report a mark | $0.28336654$ | $31.47\%$ | $30.78\%$ |

The errors are the best possible using just the transcript. Lean checks [the tie on a single source and bounds on all four errors](../Rati/Condensation/ParityDialogueRiskNumbers.lean). The price is in nats.

## The models fit together

Two fair bits $B,C$ disagree with probability $0<p<1/2$. Write $X=(B,U)$ and $Y=(C,V)$ for the reports. The finite masks $U,V$ are independent of one another and of the bits. Every reader must recover its complete report from the shared record and its private record. We minimize the maximum of the excesses for the two readers and the pair. The [model](../Rati/Condensation/ParityDialogueModel.lean) allows arbitrary finite alphabets, extensions of the source and decodable private records. Here the two mask laws can be chosen freely unless stated otherwise.

Write $h$ for binary entropy, $I=\log 2-h(p)$, $P$ for the [separate price](PARITY_PARALLEL.md), $D$ for the price with a reply and $T$ for the price of answering a miss with the entire second bit.

| Permitted shared record | Minimum |
|---|---:|
| No public messages | $I$ |
| [One public message](#one-message-and-the-entropy-dual), either sender | $L$ |
| Both separate messages $(f(X),g(Y))$ | $P$ |
| First message and reply $(f(X),g(f(X),Y))$ | $D$ |
| [Any finite public transcript allowing at least two messages](#why-two-messages-suffice), either sender first | $D$ |
| [Conversation with only one active mask](PARITY_PUBLIC_MASKS.md#one-active-mask) | $\min\{T,L\}$ |
| [Conversation, identical binary mask laws](PARITY_PUBLIC_MASKS.md#two-copies-of-the-same-binary-law) | $\min\{T,P\}$ |
| Joint encoder, identical binary mask laws | $\min\{h(p)/2,P\}$ |
| Joint encoder, arbitrary independent mask laws | $\min\{h(p)/2,D\}$ |

The last two minima each offer the [agreement gate](PARITY_SOLUTION.md) as an additional choice. The gate [announces one agreement](../Rati/Condensation/ParitySquareGate.lean), for instance $S=\mathbf{1}\{B=C=1\}$. Lean proves [both identities together](../Rati/Condensation/ParityDialogueJoint.lean). This describes **values**. It does not classify every joint encoder as a communication protocol.

* [Only the first two public messages](../Rati/Condensation/ParityInteractivePrices.lean) strictly lower the price with freely chosen laws. Separate messages beat one sender exactly above $0.08911933\ldots$.
* [One reply strictly beats separate messages](../Rati/Condensation/ParityDialogueComparison.lean) for every $0<p<1/2$.
* A reply matches the unrestricted optimum exactly when $p\ge p_\star=0.15895568287\ldots$. Above $p_\star$ it even beats a joint encoder restricted to two identical binary laws.
* The reply changes form earlier, at $p_{\rm R}=0.09537653450\ldots$. This lies strictly between the [separate switch](../Rati/Condensation/ParityDialogueRange.lean) at $0.08911933\ldots$ and $p_\star$.

## Two local events suffice

Choose events of probabilities $q$ and $r$ in the two masks. Mark a one on the first side if its event happens. If this mark fires, stop. Otherwise mark a one on the second side if its event happens. The reader can tell who marked or that nobody did. Both senders may instead target zero.

The probabilities of the three labels and the three costs are
$$
u=q/2,\quad v=(1-(1-p)q)r/2,\quad w=1-u-v,
$$
$$
A(q,r)=\frac{h(pr)+(1-q)h((1-p)r)}2,\quad
s(q)=A(0,q),\quad
J(q,r)=I+A(q,r)+s(q)-H(u,v,w).
$$
Here $A=H(S\mid X)$ is the price of the reply, $s=H(S\mid Y)$ the price of the first message, and $J=I(X;Y\mid S)$ the remaining dependence. This last equality uses that $S$ is determined by the reports. Extra uncertainty in decodable private slots adds [nonnegative surcharges](../Rati/Condensation/TwoReaderPrivate.lean).

**Converse.** For every message and reply in the indicated order there is a point $(A,s,J)$ no more expensive in any coordinate. The proof [retains a frequent branch](../Rati/Condensation/ParityDialogueReduction.lean), bounds both conditional entropies and charges the remaining dependence in its silent rectangle. There is a separate bound when a frequent label is missing. [Two binary laws suffice](../Rati/Condensation/ParityDialogueRegion.lean) for every feasible budget triple. So does a single three-outcome law used independently on both sides.

For nonnegative singleton budgets $l,b$, choose the **largest** $q\in[0,1]$ with $s(q)\le b$, then the largest $r\in[0,1]$ with $A(q,r)\le l$. The [exact joint floor](../Rati/Condensation/ParityDialogueEnvelope.lean) is $J(q,r)$. A reply [strictly reduces this floor](../Rati/Condensation/ParityDialogueGain.lean) precisely when both $l,b$ lie in $(0,h(p))$.

## One message and the entropy dual

[Silence costs $I$](../Rati/Condensation/ParityInteractiveSingle.lean). For one message the sender can mark a one on a private event of probability $q$. The sender pays zero, the receiver pays $s(q)$, and the pair pays $I+s(q)-h(q/2)$. The [one-message converse](../Rati/Condensation/ParityInteractiveOneRoot.lean) leaves just two candidates,
$$
h(d)=I,\quad 0<d<1/2,\qquad L=\min\{h(p),s(2d)\}.
$$
The full bit costs $h(p)$. At width $2d$ the entropy of the mark is $I$, so the receiver and pair tie. The map $p\mapsto d$ is an involution. Its fixed point $h(p)=\log 2/2$ is the unmasked switch at about $0.11003$. The one-message switch comes earlier.

Lean [isolates the unique crossing](../Rati/Condensation/ParityInteractiveOneSwitch.lean) at
$$
0.098139351474485722<p_1<0.098139351474485725.
$$
Below it only the full bit wins. Above it only the partial mark wins. At equality both win. [Every optimizing alphabet](../Rati/Condensation/ParityInteractiveOneOrder.lean) gives one of these partitions up to renaming and choice of bit and sender. With prescribed laws, [one of the two masks must contain an event of probability $2d$](../Rati/Condensation/ParityInteractiveOneLaws.lean) strictly above the switch. Either sender can use a full bit through the switch.

| At $p_1$ | Price | Error on the sender's bit | Error on the other bit |
|---|---:|---:|---:|
| Send the bit | $0.32097537$ | $0$ | $9.81\%$ |
| Mark at $q\simeq0.24529992$ | $0.32097537$ | $37.74\%$ | $40.14\%$ |

These are rounded evaluations of [the exact Bayes errors](../Rati/Condensation/ParityInteractiveOneForecast.lean), $(1-q)/2$ and $(1-(1-2p)q)/2$. Strict concavity gives $h(1/2-p)+h(p)>\log 2$, so $2d<1-2p$. Both errors on the partial branch exceed $p$. The [private allowances](../Rati/Condensation/ParityInteractiveOneRecords.lean) also differ. The receiver has no surplus in either case. The full-bit sender can spend up to $h(p)$ on additional private entropy, whereas a partial mark leaves no surplus.

The [one-message peak](../Rati/Condensation/ParityInteractiveOnePeak.lean) is at $p_1$. The [reply peak](../Rati/Condensation/ParityDialoguePeak.lean) is at $p_{\rm R}$. Beyond it both partial widths shrink strictly. The [nine-model comparison](PARITY_MODELS.md) places these maxima alongside the separate, joint and long-word optima.

For a prescribed pair of masks the [one-message budget test](../Rati/Condensation/ParityInteractiveOneRegion.lean) reduces the choice of sender and message to two event probabilities on one law. Its [strict saving interval](../Rati/Condensation/ParityInteractiveOneWindow.lean) has the same upper endpoint as for separate messages. Its lower endpoint reaches $p_1$ [exactly when at least one law supplies the critical mark](../Rati/Condensation/ParityInteractiveOneStart.lean). Both models give the same test for whether the laws help at any noise. It depends only on the smallest atom of either law.

## One equation for both prices

With a full reply, $r=1$, the residual is zero. Balance the two singleton charges by solving
$$
s(Q)=(1-Q/2)h(p)=T,\qquad 0<Q<1/2.
$$
On $0\le t\le T$ choose $q(t)$ with $s(q(t))=t$ on the increasing branch and take the **smallest** $r(t)$ with $A(q(t),r(t))=t$. The distinction matters at $T$. The full reply is affordable there and a shorter reply can have exactly the same price.

Let $F(t)=H(u,v,w)-t$ for these rates. It is the information in the transcript about either report. For a cap $d\in[0,T]$ set
$$
G_d(t)=\max\{t-d,\ F(t)-I\}.
$$
The [continuous information curve](../Rati/Condensation/ParityDialogueCurve.lean) grows by at least the change in $t$. This gives a [unique zero and an error bound](../Rati/Condensation/ParityDialogueScalar.lean)
$$
G_d(t)=0\ \Longleftrightarrow\ t=\min\{d,D\},
\qquad |t-\min\{d,D\}|\le |G_d(t)|.
$$
Use $d=T$ for the conversation and $d=h(p)/2$ for the joint encoder. The same bisection evaluates both prices. The reply switch is $F(T)=I$. The gate switch is $F(h(p)/2)=I$.

The [equal binary law case](PARITY_REPLIES.md) has a further distinction. On the same bias, a first hit can leave room for six possible answers of equal total price. Their usefulness for later decisions varies with the noise.

## Which protocols win?

Lean proves [a unique reply switch](../Rati/Condensation/ParityDialogueSwitch.lean) with
$$
0.095376534502827770<p_{\rm R}<0.095376534502827774.
$$
[All optimal one-reply records](../Rati/Condensation/ParityDialogueRecords.lean) have the ordered mark partition up to relabeling, with zero private surcharges. Both singleton prices are tight. The [only winning rates](../Rati/Condensation/ParityDialoguePhase.lean) are

* Below the switch, $(Q,1)$. The cost vector is $(D,D,0)$.
* Above the switch, $(q(D),r(D))$, with $0<q(D)<r(D)<1/3$. The vector is $(D,D,D)$.
* At equality, both choices. The [certified rates and price](../Rati/Condensation/ParityDialogueNumbers.lean) are $Q\simeq0.19972578$, $r(T)\simeq0.27188652$, $D=T\simeq0.28336654$.

For [fixed mask laws](../Rati/Condensation/ParityDialogueLaws.lean) the events must actually exist. Up through the switch only the first side needs randomness. Strictly above it [both sides need randomness](../Rati/Condensation/ParityDialogueSize.lean). Two different binary laws suffice, and a common law needs at least three outcomes.

Both strategies have [exactly three labels](../Rati/Condensation/ParityDialogueTranscript.lean). The full reply gives $I+D$ information about each report, the partial reply gives $I$. With a full reply the [Bayes errors](../Rati/Condensation/ParityDialogueForecast.lean) are $p(1-Q/2)$ and $pQ/2$. With a partial reply both exceed $p$. The target here is prediction from the shared record alone. Exact reconstruction with private records holds throughout.

## Why two messages suffice

If the independent laws can be chosen freely, [no finite public conversation can beat $D$](../Rati/Condensation/ParityInteractiveCollapse.lean) at **any** $0<p<1/2$. Two messages are necessary and sufficient. The least excess over the joint optimum is exactly
$$
D-\min\{h(p)/2,D\}=\max\{0,D-h(p)/2\}.
$$
The lower bound holds on the original source, with any private records on any finite extension. Attaining it may require choosing new mask laws. [A fixed law can require three messages](#a-fixed-law-that-needs-exactly-three-messages). Here the price is the maximum of the three costs. The full budget region above concerns a single reply.

The difficulty is that each side can send a little, let the other side speak, then send more. The transcript keeps the **time** at which each sender spoke. That extra information has a price.

Take $q=q(D)$ and the **short** $r=r(D)$, even in the regime where a full reply wins. [These rates](../Rati/Condensation/ParityInteractiveTarget.lean) satisfy
$$
0<q<r\le 1/3,\qquad s(q)=A(q,r)=D,\qquad A(q,1),J(q,r)\ge D.
$$
Assume a transcript costs strictly less. Follow a branch through its messages and write $x,y$ for twice the marginal probabilities of the rows and columns already excluded. The surviving rectangle consists of all pairs of reports still present.

* **A branch survives.** [At each turn](../Rati/Condensation/ParityInteractiveMajority.lean) some label must retain more than half the sender's original probability. Otherwise, distinguishing all the small labels costs at least as much as a full reply, after charging for earlier exits.
* **Splitting is expensive.** Suppose the excluded widths were $u,v$ at an earlier time. In a row still present, the transcript distinguishes early column exits, later ones and survivors. A row that left in between still sees the early exits. [Averaging these charges](../Rati/Condensation/ParityInteractiveAccount.lean) gives
  $$
  2H(S\mid X)\ge 2A(x,y)
  +2(1-x)\log 2\,\min\{v,y-v\}
  +(x-u)\frac{v}{y}h((1-p)y),
  $$
  with the last term zero for $y=0$. Swap the senders for the other bound.
* **The total is limited.** The charges [keep each width below $r$](../Rati/Condensation/ParityInteractiveLayer.lean). Look at the first message where either sender reaches half its final excluded width. Apply the two bounds [just before and just after](../Rati/Condensation/ParityInteractivePivot.lean) that message. This forces $x+y\le q+r$.
* **Silence carries dependence.** At the end the surviving rectangle alone contributes at least $J(x,y)$ to $I(X;Y\mid S)$. [Spreading the widths apart](../Rati/Condensation/ParityInteractiveSpread.lean) at fixed total can only decrease this lower bound. Thus $J(x,y)\ge J(q,r)\ge D$, a contradiction.

[The induction](../Rati/Condensation/ParityInteractiveTrace.lean) uses only the transcript and its prefixes. In particular it does not need a bound on the number of messages or the size of the alphabets.

### What equality forces

Suppose a finite conversation attains $D$. [One message and one reply reproduce its **entire partition**](../Rati/Condensation/ParityInteractiveOrder.lean) with the original mask laws. The senders can relabel the transcript without changing what any observer can infer. In particular the three-label classification and the prediction switch above exhaust the possibilities, up to order, bit orientation and names of labels.

To see where rigidity enters, follow the same branch allowing ties. As long as both widths are strictly below $r$, their sum stays strictly below $q+r$. At the end this would leave too much dependence. At the first step reaching $r$, the speaker must have had **no previous exit** and the other speaker must already have reached $q$. The same conclusion holds if there is no majority label. These two messages already spend both singleton budgets. By [rectangularity](../Rati/Condensation/TwoReaderRectangle.lean), every proper refinement would raise at least one of them. This [rules out any further distinctions](../Rati/Condensation/ParityInteractiveTight.lean).

[On an extension](../Rati/Condensation/ParityInteractiveRecords.lean) the private record for each reader must be determined by its own report and the shared record. Together with decodability and the winning partition this is sufficient. For prescribed laws and any limit $d$, [attaining $D$](../Rati/Condensation/ParityInteractiveEvents.lean) is equivalent to $d\ge2$ and the presence of the two winning event probabilities in either order. The certain event is always available for a full reply.

## A fixed law that needs exactly three messages

Keep $p=1/8$ and give each sender an independent copy of the **same** mask with probabilities
$$
\underbrace{1/128}_{\text{rare}},\qquad
\underbrace{22/128}_{\text{regular}},\qquad
\underbrace{105/128}_{\text{other}}.
$$
Write $a=1/128$ and $c=22/128$. Test for a one with the indicated mask outcome, stopping at the first success.

| Allowed conversation | Optimal tests in order | Exact minimum | Nats |
|---|---|---:|---:|
| [Two messages](../Rati/Condensation/ParityInteractiveThirdTurn.lean) | $X$ regular, $Y$ regular | $s(c)$ | $0.263573604$ |
| [Any number](../Rati/Condensation/ParityInteractiveThirdMinimum.lean) | $X$ rare, $Y$ regular, $X$ regular | $A(a,c)$ | $0.261919752$ |

Lean proves **exactly three messages are necessary and sufficient**. The saving is $a\,h((1-p)c)/2$. The converse includes either starting sender, any finite message alphabets and all decodable private records on extensions. Four transcript labels suffice, including silence. Choosing the mask probabilities freely would lower the price further, to $D\simeq0.255353$ with just two messages.

Here is what splitting the first sender's mark does in general. Use two disjoint mask events of masses $a,b$ on the first side and a middle event of mass $c$ on the second side. Test in the order $a,c,b$. With $x=a+b>0$ the [exact costs](../Rati/Condensation/ParityInteractiveThreeCosts.lean) are
$$
\begin{aligned}
H(S\mid X)&=A(a,c),\\
H(S\mid Y)&=A(c,x)+\tfrac12(1-(1-p)c)x\,h(a/x)+\tfrac c2 h((1-p)a),\\
I(X;Y\mid S)&=J(c,x).
\end{aligned}
$$
Compared with letting $Y$ go first, the early mark discounts the first cost. The second reader pays for the timing on a miss and for the early mark even on a hit. The change in transcript entropy [exactly cancels](../Rati/Condensation/ParityInteractiveSplit.lean) these changes in the joint cost.

**Why no fourth message helps here.** At a price below $A(a,c)$ a [branch survives](../Rati/Condensation/ParityInteractiveWindow.lean) with both excluded widths below $1/4$. If either width stays at most $2a$, the silent rectangle alone costs too much. So both must eventually include at least one regular atom. Look at the first regular exit. If the other side already excluded at most one rare report, the price is at least $A(a,c)$. If it excluded both rare reports, it must later add a regular one. Distinguishing [early exit, regular exit and silence](../Rati/Condensation/ParityInteractiveThirdRates.lean) then costs at least $0.262$ nats on that side of the calculation. Both cases rule out a lower price.

This is a statement about the **prescribed** law. It leaves open how many messages other finite laws can require.

## Can longer conversations attain the joint price?

[Every complete deterministic public transcript](../Rati/Condensation/TwoReaderTranscript.lean) partitions the input table into rectangles. If $(x,y)$ and $(x',y')$ have the same transcript then $(x,y')$ does too. The gate puts both disagreement pairs together and separates one of their crosses. This prevents any number of retained public messages from implementing the gate.

[The exact attainment theorem](../Rati/Condensation/ParityInteractiveOptimal.lean) says that at most $d$ messages suffice **if and only if** $d\ge2$ and $p\ge p_\star$. Either sender can start. For prescribed laws the two optimal event probabilities must also be present, in either order.

There is also a [strictly positive gap](../Rati/Condensation/ParityInteractiveGap.lean) below $p_\star$ for **each fixed noise**, uniform over all finite conversations and all choices of the independent laws. The same separation holds for arbitrary rectangular partitions. It follows by combining two reductions.

1. **Control the source.** Consider any class of allowed tables closed under local input maps and changes of label names, containing the constant table. [Compression and padding preserve this restriction](../Rati/Condensation/ParityTableClass.lean). To fill a zero-mass position copy an existing row or column. Each class then gives a [compact minimum](../Rati/Condensation/ParityTableMinimum.lean) over four reports per side. The minimum uses at most three mask outcomes per sender and sixteen transcript labels.
2. **Control the conversation.** To reproduce a target transcript, ask a sender to announce the [common part](../Rati/Condensation/TwoReaderTurn.lean) of its own input and the target, with the current transcript known on both sides. This is the most it can announce while preserving the target partition. Switch speakers after each message. If neither can split a class any further, no finite conversation can. Every productive step removes a row or column from each unfinished rectangle. [At most $m+n-2$ messages suffice](../Rati/Condensation/TwoReaderDepth.lean) on an $m$ by $n$ table.

Together these prove [six messages suffice](../Rati/Condensation/ParityInteractiveMinimum.lean) for the minimum over all finite conversations, with no prior bound on message count, labels or masks. The [two-message minimum is $D$](../Rati/Condensation/ParityInteractiveTwo.lean) even with either starting sender. The [direct entropy argument](#why-two-messages-suffice) sharpens six to two for this particular objective.

There is a useful [general observation about shared records](../Rati/Condensation/SharedPart.lean). Within each label, join worlds that agree on one reader's report and take connected components. Revealing the component costs neither reader anything extra. Every refinement with that property factors through this one. In the two-reader problem the joint cost falls by the extra entropy revealed. A [connected optimum exists](../Rati/Condensation/TwoReaderComponents.lean) on an extension with at most two extra worlds. Every rectangle is connected on a full table. The three-cell label of the gate is connected too, yet it is missing a corner. This is exactly where the public transcript restriction matters.

## Reproduce the example

`lake build examples.CondensationAudit` checks the [worked examples](../examples/Condensation.lean) and their logical dependencies. `python3 -B examples/parity_dialogue.py` [evaluates the roots](../examples/parity_dialogue.py), checks all 15 partitions of each sender’s report on eight binary-mask sources, recovers the two predictions by grouping the actual table and compares the price with all 72,465 message and reply partitions on each of four binary-mask sources. This floating-point comparison is a cross-check. The Lean results cover all finite alphabets.

`python3 -B examples/parity_conversations.py` [checks the prescribed ternary example](../examples/parity_conversations.py) independently. It splits rectangles of the six-by-six report table along either axis. Leaf contributions add in all three coordinates, so each subproblem can discard dominated triples and any coordinate above a known feasible cap. Repeated splits by one sender count as one message. It compares two turns, three turns and unlimited turns with floating-point arithmetic.
