# Seven prices for the same noisy pair

A reply helps at **every** noise level. At $p=0.09537653\ldots$ the best conversation has two forms. The same coins, first message and price can give a reader either a $0.95\%$ error or a $30.78\%$ error on the second bit. The distinction survives optimization over every finite number of messages. [Here are the two protocols](PARITY_DIALOGUE.md).

To compare results, fix two fair bits $B,C$ that disagree with probability $0<p<1/2$. Each report includes an independent private mask, $X=(B,U)$ and $Y=(C,V)$. The masks are independent of the pair. Each reader must recover its entire report exactly from a shared record $S$ and its own private record. Unless a row constrains the masks, the two finite laws can be chosen freely.

For a fixed $S$, keeping the raw reports privately minimizes all three excesses. With $h$ the binary entropy in nats and $I=\log 2-h(p)$, these are
$$
A=H(S\mid X),\qquad B'=H(S\mid Y),\qquad
J=I+A+B'-H(S).
$$
The price is the least possible $\max\{A,B',J\}$. It measures excess entropy over the three decoding requirements. The number of public messages only restricts the available records. Every public message remains in the shared record.

## Which noise is hardest?

The rows are sorted by **worst price per pair**, largest first. Each row has exactly one maximizer. The long-word row is a limit over independent pairs.

| Shared record | Price at $p$ | Hardest $p$ | Price there |
|---|---:|---:|---:|
| [Separate messages without masks](../Rati/Condensation/ParityParallelPlain.lean) | $\min\{h(p),I\}$ | 0.11002786 | 0.34657359 |
| [One public message](PARITY_DIALOGUE.md#one-message-and-the-entropy-dual) | $\min\{h(p),s_p(2d)\}$ | 0.09813935 | 0.32097537 |
| [Two separate messages](PARITY_PARALLEL.md) | $P$ | 0.08911933 | 0.30049553 |
| [One reply or any longer conversation](PARITY_DIALOGUE.md#why-two-messages-suffice) | $D$ | 0.09537653 | 0.28336654 |
| [Joint encoder, two copies of one binary law](PARITY_BINARY.md) | $\min\{h(p)/2,P\}$ | 0.16010956 | 0.21992576 |
| [Joint encoder, arbitrary finite laws](PARITY_SOLUTION.md) | $\min\{h(p)/2,D\}$ | 0.15895568 | 0.21896705 |
| [Joint encoder, long words](CONDENSATION_BLOCKS.md#the-binary-formula) | $h(p)-(1-p)h(\frac{p}{2(1-p)})-p\log 2$ | 0.13846077 | 0.06526537 |

[`Model.peak`, `locations` and `heights`](../Rati/Condensation/ParityModels.lean) prove uniqueness and both strict orders. The decimals are rounded for comparison. For instance, adding a reply lowers the peak by about $0.01713$ nats and moves it to the right. Allowing different binary laws in the joint model lowers the peak by about $0.00096$ nats and moves it to the left.

The peak ordering does not imply pointwise dominance. A conversation beats a joint encoder restricted to identical binary laws precisely **above** $0.15895568\ldots$. Below that point, the joint encoder can announce a single agreement, which no complete public transcript can reproduce.

## Three ways to pin a price

A sender marks a chosen bit when a private event of probability $q$ happens. The other reader pays
$$
s_p(q)=\tfrac12[h(pq)+h((1-p)q)].
$$

1. **One sender.** Solve $h(d)=I$ with $0<d<1/2$. The mark of width $2d$ has entropy $I$. Its price to the receiver equals its pair cost. Compare it with sending the bit. Applying the map $p\mapsto d$ twice gives back $p$.
2. **Two separate senders.** Both use the [same width](PARITY_PARALLEL.md#one-root-two-prices-of-disclosure) on the same bit. On the balanced branch all three costs coincide. Compare that branch with the full bit for $P$ or with the agreement gate for the joint encoder using identical binary laws.
3. **One reply.** Send the second mark only after a miss. The [information in the transcript](PARITY_DIALOGUE.md#one-equation-for-both-prices) about each report grows with the common singleton price $t$. Stop when it reaches $I$ or the competing protocol becomes affordable. The competitor is a full reply for $D$ and the agreement gate for the unrestricted joint encoder.

The three-way tie in the last two constructions has a common explanation. For a deterministic shared record it is equivalent to
$$
I(S;X)=I(S;Y)=I(X;Y).
$$
The [identity for two arbitrary readers](../Rati/Condensation/TwoReaderTension.lean) follows by subtraction. It identifies candidates. The converses establish that no larger alphabet or different partition does better. In the [long-word problem](CONDENSATION_BLOCKS.md#why-the-private-rates-are-pinned) the same equalities hold for every optimal auxiliary variable, even beyond binary sources.

## Where a price stops answering the question

* **Prediction.** At the [single-message switch](PARITY_DIALOGUE.md#one-message-and-the-entropy-dual), [reply switch](PARITY_DIALOGUE.md) and [gate switch](CONDENSATION_FRONTIERS.md#an-operational-separation), equal prices admit sharply different predictions. For a downstream task, compare the channels from the hidden bits to the messages. [Simulating one channel from another](PARITY_SIGNALS.md#why-later-decisions-are-preserved) compares all subsequent decisions at once.
* **Available randomness.** A freely chosen binary mask can contain any one desired event. With a prescribed law that event may be missing. Then even a [third message can be essential](PARITY_DIALOGUE.md#a-fixed-law-that-needs-exactly-three-messages). A [uniform die and a weighted die](PARITY_PARALLEL.md#minimum-randomness-for-a-whole-budget-region) can give the very same separate-message region with radically different entropies.
* **Block length.** The limiting price is strictly below every finite-length price here. Already [two pairs](CONDENSATION_TWO.md) suffice to improve cost per pair and both forecasts. At long lengths, [one hidden bit per word](CONDENSATION_BLOCKS.md#what-can-be-predicted-from-the-message-alone) can change what a third party predicts even when its effect on cost per pair vanishes.

Two useful next questions are how many turns a prescribed law can force and which finite shared records minimize prediction loss at a fixed excess budget. The table establishes the free-law prices. It leaves those questions open in general.

Run `lake build examples.CondensationAudit` for the [worked Lean examples](../examples/Condensation.lean) and the check of their logical dependencies. Run `python3 -B examples/parity_dialogue.py` for an independent floating-point comparison of the first two public message counts.
