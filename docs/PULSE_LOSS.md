# Choosing which errors to accept

A switch sends a bit through three separate components. Each reports once, in order. There are no gaps and at most one report is wrong. The reader knows the tick and has one writable bit. [Exact recovery](STREAM_MEMORY.md) needs three states after the second report. Which distinction should a two-state reader give up?

Try two possible worlds after seeing **00**.

- If all reports are reliable, the last report will be 0.
- If exactly one report is wrong, the last report must be 1.

In both worlds the switch is 0. Now consider **11**. The switch is 1 and the last report again tells us whether there was a fault. If we know there was a fault, we can merge 00 and 11 into a single instruction, **reverse the last report**. After 01 or 10 we should follow the last report. One bit recording agreement now suffices for perfect recovery.

This strategy fails on every clean stream. Its value depends on what the circuit can assume about failures.

## Seven ways to spend the error budget

Each three-bit word has a unique true value, its majority. [PulseLoss.lean](../Rati/Physics/PulseLoss.lean) proves this against the physical fault condition in `valid_iff`. The following seven rules exhaust the inclusion-minimal sets of mistakes a deterministic one-bit reader can make.

| Rule | Question stored after two reports | Final action | Mistakes |
|---|---|---|---|
| Concede 001 | Were both 1? | If yes, say 1. Otherwise follow the last report. | 001 |
| Concede 110 | Were both 0? | If yes, say 0. Otherwise follow the last report. | 110 |
| Invert | Did they agree? | If yes, reverse the last report. Otherwise follow it. | 000 and 111 |
| Commit, four variants | What answer should I give? | Keep the common value on agreement. Choose an answer separately for 01 and 10. Ignore the last report. | One of 010 or 011, and one of 100 or 101 |

Why is this complete? Suppose the reader gets 001 and 110 right. If it makes a mistake after each of 01 and 10, its failures include those of a commit rule. Otherwise it follows the last report perfectly after at least one disagreement. That uses up one register state. Neither 00 nor 11 can use that state because each must sometimes override the last report. They have to share the other state. Getting 001 and 110 right then forces that state to reverse the last report, losing 000 and 111.

`frontier` proves the containment for every reader. `Rule.realized` supplies a reader with exactly each listed set. Thus the table also works for any objective where removing errors can only help.

### Decisions with known costs

Give word $x$ weight $w_x$ equal to its probability times the penalty for a wrong answer there. For nonnegative rational weights, `loss_lower` and `best_attained` give the minimum expected loss

$$
\min\left\{
w_{001},\ w_{110},\ w_{000}+w_{111},\
\min(w_{010},w_{011})+\min(w_{100},w_{101})
\right\}.
$$

With equally likely words and equal penalties, either concession wins with error $1/8$. If false positives cost three times as much, sacrifice 110, a false negative. In another example, charge 4 for each mistake after agreement, 1 on 010 and 101, and 3 on 011 and 100. The best rule sacrifices 010 and 101. It simply copies the **second** report.

## Knowing only an interval for the fault rate

Suppose the chance $q$ of exactly one fault lies in $[\ell,h]$. Within each of the clean and faulty classes the input law is unrestricted. It can favor either switch value and any fault position. The law is chosen independently of the reader's private random draws.

Let $X$ and $Y$ be the largest error probabilities on a clean and a faulty word respectively. For fixed $q$ the worst error is $(1-q)X+qY$, attained by placing each class's mass on a worst word. The reader must choose one strategy in advance that works across the interval. All probabilities in the formalization are rational.

| Resources in addition to one writable bit and a clock | Smallest worst-case error | If $q$ is completely unknown |
|---|---|---|
| None | $\min(h,1-\ell)$ | $1$ |
| Fresh draws at each tick | $\min(h/3,1-\ell)$ | $1/3$ |
| A hidden random program setting held fixed through the stream, with or without fresh draws | $\min(h/4,1-\ell,1/5)$ | $1/5$ |

The deterministic $1$ and the earlier $1/8$ describe different information. A known uniform law spreads its mass over all eight words. With no restrictions, the law can concentrate on a single word that defeats the chosen deterministic reader.

For example, if $q$ lies between 60% and 90%, the three optimal guarantees are 40%, 30% and 20%. The deterministic reader bets on a fault and remembers agreement. The fresh reader uses the strategy below to protect clean words. The reader with a persistent selector equalizes risk across all words. If $q$ is at least 90%, all three can optimally use inversion and guarantee at most 10% error.

The statements `Band.deterministic_iff`, `Band.fresh_iff`, `Band.lottery_iff` and `Band.modes_iff` each give both a lower bound and a strategy attaining it.

## Why the lifetime of a random choice matters

### Fresh draws

Save the common value on agreement. On disagreement, save a fair coin. At the last tick, use the register with probability $2/3$ and the last report otherwise. Clean words always work. A last-report fault costs $1/3$. After disagreement the register is wrong half the time and consulted two thirds of the time, again costing $1/3$.

To see the constraint, draw one point for each prefix. Its two coordinates are the probabilities of answering 1 when the final report is 0 and when it is 1. The exact responses to 00, 01 and 11 would be $(0,0)$, $(0,1)$ and $(1,1)$. With one bit and fresh coins, each response pair is a mixture of the same two points, the responses from register states 0 and 1. **All the points lie on one line segment.**

[FreshCoins.lean](../Rati/Physics/FreshCoins.lean) considers which of the three points lies in the middle. `Fresh.tradeoff` proves that either $Y\ge 1/3$ or $X+Y\ge 1$. Driving fault risk below one third forces a large jump in clean risk.

### A persistent program setting

[PulseRisk.lean](../Rati/Physics/PulseRisk.lean) chooses uniformly among four programs. Take both concessions, the commit rule sacrificing 010 and 100, and the one sacrificing 011 and 101. Each faulty word loses under exactly one of these programs. Clean words always win. Add inversion as a fifth equally likely program and every word loses with probability $1/5$.

For a lower bound, every deterministic program fails on at least one of 000, 001, 110, 010 and 011. Adding the five error probabilities after mixing therefore gives at least one. Hence $X+4Y\ge 1$. At $q=4/5$ that forces error at least $1/5$. Below this threshold the four-program strategy is optimal, above it inversion is optimal, and on intervals crossing it the five-program strategy is optimal.

**Five settings are necessary** to guarantee $1/5$ on every word if each setting determines all the reader's actions. Every program fails somewhere, so its selection probability can be at most $1/5$ (`Lottery.five_needed`).

### Combining the two resources

[SharedCoins.lean](../Rati/Physics/SharedCoins.lean) reaches the same guarantee using only three persistent settings and fresh draws.

| Probability | Program |
|---|---|
| $1/5$ | Invert on agreement. |
| $2/5$ | Favor 0. Remember whether both reports were 0. If so, answer 0. Otherwise answer 1 on a final 1 and toss a fair coin on a final 0. |
| $2/5$ | Favor 1 by interchanging 0 and 1 in the preceding rule. |

Why can't two settings suffice? Split the weight of the clean test word 000 equally between 000 and 111. The line constraint gives a lower bound of one on this weighted sum of errors even within a single setting using fresh coins. At the optimum every positive-weight setting has to attain equality. The equality conditions force each such setting to put positive error on **at most one** of 000, 001 and 110. The mixture must put exactly $1/5$ on each of those three words. Two settings cannot cover all three. See `Fresh.test_lower`, `Modes.two_insufficient` and `Modes.three_risk`.

The selector carries no evidence about the switch. It lets a later circuit know **how to interpret the stored bit**. That coordination is a physical resource. The selector is fixed independently of the stream and cannot be rewritten with observations. If the circuit could instead update a three-state register, it could recover the switch exactly. The external clock and the devices supplying randomness are also outside the writable-bit budget.

## Run it

The [examples](../examples/PulseRisk.lean) compare costs, evaluate four fault intervals and check both implementations of the random programs on all eight streams.

```sh
lake build Rati.Physics
lake env lean examples/PulseRisk.lean
```

The [convention drift experiment](CONVENTION_DRIFT.md) lets the setting change while the stored bit stays intact. Two circuits that agree on every input when stable have different error rates as soon as the setting can flip.
