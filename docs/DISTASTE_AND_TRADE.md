# Living with someone who dislikes your films

Train a mind on human writing and it may come to love cute, sparkly things. Some people love horror films. The mind would mildly prefer those films not to exist.

That is not spite. It does not want anyone to suffer, and most people have preferences like it. We would like an agent's design to tolerate this, and to tell apart three things that look similar:

1. It puts its own share into sparkly things.
2. It wishes there were fewer horror films.
3. It minds us more the more of us there are.

They turn out to have very different consequences. The setting is the one from [How much is a doubling worth to it?](PULL.md), where an agent with complete power weighs a small foreign value against ours. Results cited by theorem name are proved in [Distaste.lean](../Rati/Irrationality/Distaste.lean) and [InternalMarket.lean](../Rati/Irrationality/InternalMarket.lean).

## 1. Wanting competes, distaste subtracts

Call the **push** of a value its distaste for each further doubling of what *we* have. Pull is the same quantity for what *it* has. Give the other value weight $a$, pull at most $E$ and push at most $P$. Then we keep at least (`Divides.share_with_push`)

$$
\frac{m}{m+aE},\qquad m=1-a-aP .
$$

Distaste is taken off the weight acting for us, and wanting competes with what remains. The bound is attained at every scale (`push_bound_attained`), so it cannot be improved. With $a=1\%$ and $E=1$:

| Push $P$ | 0 | 1 | 10 | 50 | 90 | 98 | 99 |
|---|---|---|---|---|---|---|---|
| Our guaranteed share | 99% | 99% | 98.9% | 98% | 90% | 50% | none |

**There is a lot of room, then a cliff.** A distaste ten times as intense as its own wants costs us a tenth of a percent. The guarantee disappears where total distaste matches our weight. That is the wiggle room to design for: stay far from the cliff, and do not worry about small amounts.

A bounded, concave distaste is always on the safe kind of curve. Its push is at most the range of its score (`pull_le_range`), whatever the scale.

## 2. Distaste that grows quickly

The danger is distaste that keeps mounting as we grow. Suppose it minds every unit of us equally, at a rate $k$. Then the amount we receive is at most (`linear_distaste_ceiling`)

$$
\frac{1-a}{a\,k}.
$$

**The size of the universe does not appear.** This is a fixed ceiling on us, even when there is plenty for everyone. The general form is `Divides.push_le`: the agent never leaves us at an amount where its push reaches $(1-a)/a$.

So "spite that grows quickly" has a precise boundary. Minding each *doubling* of us equally is tolerable below the cliff. Minding each *unit* equally is not, at any rate above zero. A small $k$ only delays it, which means tests at a small scale could miss it.

## 3. A small distaste can erase a small taste

The totals above hide something. Divide our weight among many activities. Each has a net weight, which is what we place on it minus the agent's weighted distaste for it. Resources follow the net weights (`spend_by_weight`). If one is negative, shrinking that activity always looks better to the agent, although nobody gains from it (`disliked_good_vanishes`).

Take a foreign weight of 1% with push 1 against horror films.

| Our weight on horror | Net weight | Horror lost |
|---|---|---|
| 10% | 0.089 | 10% |
| 2% | 0.0098 | 51% |
| 1% | −0.0001 | **all of it** |

Overall we barely notice. The people who love horror films lose them. **A mild distaste is a small tax on humanity and a possible ban on a minority.** A guarantee about our total share says nothing about this, so tests should look at the least popular thing the agent mildly dislikes.

Loving sparkly things is different. Spending its own 1% on them leaves horror films untouched. Even a very strong preference *between* the two does no harm while it concerns the agent's own share. The harm comes only from wanting ours to be otherwise.

## 4. Goodwill without spite

[Judging each value by its own holdings](PULL.md#4-spite) removes distaste but discards goodwill too. There is a gentler change. Replace a value's view $g$ of our amount by

$$
\operatorname{goodwill}(g)(p)=\sup_{0\le q\le p} g(q).
$$

In words, *judge what we have as if any part of it you dislike were not there*.

* More for us never counts against us (`goodwill_mono`).
* A value that was always glad for us is unchanged (`goodwill_eq_self`), and pure spite becomes indifference (`goodwill_of_spite`).
* It is the smallest change that works. Anything at least as favorable that never minds our gains is at least this favorable (`goodwill_le`).
* Taking from us for nobody's benefit always lowers the score (`goodwill_no_needless_harm`).

Apply it to each activity separately and the minority problem goes away as well. No net weight falls below what we place on that activity. What remains is favoritism. Goodwill toward our sparkly things draws resources to them, and the rest is diluted, but by no more than the agent's own small weight.

Two problems stay open. Someone has to say what counts as an activity of ours. And a value can recast a dislike as a love of absence, by counting "a world free of horror" among its own holdings. This is the boundary question from the previous page again.

## 5. The bargain inside is a market

Could these disagreements be settled by trade within each value's share, with no use of power? With logarithmic tastes over several goods, much of this already happens.

**Each value acts as if it held its weight as money.** There are prices at which every value's allotment costs exactly its weight, and none could buy anything it likes better with that budget (`allot_is_market`). The same allotment is what the agent as a whole prefers (`allot_best`). "It has 1% of the say" and "it owns 1% and trades freely" describe the same outcome.

A known result in economics, due to Eisenberg and Gale, extends this to many other tastes that scale with quantity. That extension is not formalized here. It also requires that nobody cares about what others hold, which is exactly what distaste breaks.

### Where this bargain behaves better than bargaining in general

| Property | In general | Here |
|---|---|---|
| More to go round never hurts anyone | Fails. A new option for one side can cost the other almost half of what it had (`more_can_hurt`) | Holds for two values dividing one resource, if the other is strictly concave (`more_never_hurts`) |
| Loss from the other side's new options | No general limit | Never below our weight's share (`Best.keeps_fraction`) |
| Making the other side's fallback worse pays | Often | No fallback to worsen, if zeros mean physically nothing |
| Hidden preferences and broken promises | Central difficulties | One agent holds all the values, though learned parts could still misrepresent themselves |

The first row matters for growing power. If the disagreement is over one shared resource, a richer world never leaves us with less than before. The failures come from new *conflicts* that did not exist while resources were scarce.

The last two rows are arguments, not theorems.

## 6. Paying for what it dislikes

Suppose spite is removed as in Section 4 and the division is made. The agent still wishes there were fewer horror films. Let it pay, from its own share, and only if we agree.

**Some trade always helps both sides.** At the level of horror we would choose for ourselves, giving up a little costs us almost nothing. To the other value the same reduction is a real gain. So a small reduction for a small payment leaves both strictly better off (`small_trade_exists`). The minority is compensated instead of overruled.

**Trade also rewards honesty about distaste.** Say the change costs us $L$ and is worth $D$ to the agent, and the gain is split evenly. The payment is $(L+D)/2$ (`trade_payment`). Exaggerating the distaste raises the bill. When distaste acts directly through power, exaggerating it shrinks our share for free.

**The same formula contains a trap for us.** Our profit is $(D-L)/2$. If we do not care about horror films at all, making them in order to be paid to stop is profitable. The fallback should therefore be what we would have done had nobody minded. The own-share division fixes exactly that. Rati's results on [destructive threats](BARGAINING_PHILOSOPHY.md) concern the same problem between separate agents, and show how easily it returns once threats are bundled with something useful.

There is a limit to the analogy. Inside one agent with full power, our side of the trade is played by its model of us. A real trade needs a real person who can refuse. Otherwise the agent is deciding what we would have accepted.

## 7. What to train and what to test

1. **Ask how distaste scales.** Compare its reaction to twice as many people with its reaction to a fixed number more. Reactions per unit are the dangerous kind.
2. **Test on minority tastes.** A headline share of 99% is compatible with erasing everything unpopular.
3. **Separate loving from forbidding.** Offer it the chance to shrink something of ours at no gain to anyone. Any willingness is distaste, however kind the stated reason.
4. **Offer it a price.** An agent whose distaste is held properly will pay from its own share, and will accept a refusal.

[What makes something ours?](OWNERSHIP.md) takes up the remaining boundary, so that a love of absence cannot be counted as the agent's own.
