# Two pairs already improve both cost and prediction

For every $0<p<1/2$, processing **two** independent pairs together beats the best one-pair cost per pair. The same record predicts **each** reader's word with fewer expected mistakes per position than the more predictable bit of **any** optimal one-pair solution. This includes the gate at the tie. Each reader still recovers its own word and mask exactly with its private slot.

The two readers draw one coin each, independently, with the **same** bias. The encoder sees both reports. Its shared alphabet has at most five labels. There is no further randomness. In contrast, the one-pair benchmark allows arbitrary finite independent masks with different laws and arbitrary finite extensions. The [operational theorem `Double.beats_all`](../Rati/Condensation/ParityDoubleSolution.lean) quantifies over those competitors and their decoders. The [one-pair converse](../Rati/Condensation/ParitySolution.lean) rules out beating that benchmark at length one.

All costs below are **totals over two positions**, in nats. The forecast errors count mistakes on a two-bit word from the shared label alone. Divide each by two for the per-pair comparison. Write $h$ for binary entropy and $I=\log 2-h(p)$.

## At and below the crossing

Start with no coins. For two words $x,y\in\{00,01,10,11\}$ use this table. Both readers predict the announced word.

| $x\backslash y$ | 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- |
| 00 | 00 | 00 | 00 | 00 |
| 01 | 00 | 01 | 11 | 11 |
| 10 | 00 | 11 | 10 | 11 |
| 11 | 00 | 11 | 11 | 11 |

The announcement agrees with the two inputs wherever they agree. Symmetry splits the remaining errors evenly, giving $p$ expected mistakes per reader. The four conditional entropies along the rows are $0,2h(p),2h(p),h(p^2)$. The two column and row averages agree. The [joint excess cannot exceed them](../Rati/Condensation/ParityDoubleGate.lean) because the prediction already does at least as well as copying the other reader. The cost is
$$
F(p)=\frac{2(2-p)h(p)+h(p^2)}4
=h(p)-\frac{1-p}{2}\left[\log 2-h\left(\frac{1-p}2\right)\right].
$$
Thus the [four-label rule](../Rati/Condensation/ParityDoubleTable.lean) strictly improves the cost of repeating a gate at **every** interior noise, with the same forecast error.

Now use a fifth label. Only when $(x,y)=(01,10)$ and the left coin comes up heads, announce that ordered pair. Both coins have bias $p/4$. The fifth label has probability $p^3/16$ and corrects one mistake for each reader every time it appears. Each forecast now makes $p-p^3/16$ expected mistakes. The extra entropy costs at most $h(p^3/16)$. For $p\le0.16$ the [verified margin](../Rati/Condensation/ParityDoubleBonus.lean) is
$$
F(p)+h(p^3/16)<h(p)-p^2/125.
$$
The gate is optimal on one pair for $p\le p_\star$. Throughout that range this gives strict improvement in both criteria.

## Above the crossing

Let $q<r$ be the two [optimal one-pair mark probabilities](PARITY_BUDGET.md). Use the same probability
$$
s=2r+\tfrac32 r^2
$$
on both sides. Announce the first marked one at **position zero** with left priority, or silence if neither is marked. Both forecasts guess one for that position on either announcement and zero otherwise. Always guess zero at position one.

The [cost and error calculation](../Rati/Condensation/ParityDoubleFlags.lean) gives each reader $1-(1-p)s(2-s)/2$ mistakes. This beats even twice the smaller one-pair error $[1-r-(1-2p)q+(1-p)qr]/2$. The improvement is an average over positions. The second position contributes a full half mistake.

Why does the cost fall? Write $J(a,b)$ for the joint excess of one pair with ordered flag biases $a,b$. A [derivative bound](../Rati/Condensation/ParityDoubleGain.lean) gives
$$
I+J(2r,2r)\le 2J(r,r).
$$
Increasing both marks to $s$ reduces the joint cost further. The individual constraints go the other way. Concentrating the marks saves at least $r\log 2$ in the sum of two equal single-flag charges. The [entropy estimate](../Rati/Condensation/ParityDoubleCost.lean) shows this pays for both the extra probability and the discount the first flag used to give the second. All three excesses are strictly below twice the one-pair optimum.

## What this settles

Two is the **first** length at which strict improvement in both criteria is possible with optimized independent private masks. These are explicit witnesses. The exact minimum at length two and the smallest shared alphabet for this improvement remain open. With fixed mask laws, [the first length to beat silence](CONDENSATION_SILENCE.md) is a different benchmark. The [long-word curve](CONDENSATION_PREDICTION.md) determines the limiting cost at every error budget.
