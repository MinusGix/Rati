# Is there an ideal logical inductor?

*Status: a bet, for the user to accept, change or refuse. The alarm results are proved in Lean.
The main definition and its theorems are not. A later objection, next, limits the bet to random
outcomes. I no longer recommend it as an account of logic.*

## Correction: over one fixed truth, the banked ideal has no pointless part

Raised by the hub thread, checked by hand, not in Lean. Mathematics has one true sequence of
answers. "Always bet on the true answer" is a causal rule, so it is one of the traders below. It
catches every history over that truth with infinite surprise. No history with finite surprise is
caught. So over a fixed truth the ideal space is spanned by its points: markets that already knew
almost everything. The pointless part of Theorem A comes from leaving the *outcomes* open. That is
randomness of the world, not uncertainty about logic.

**Restricting the traders does not help.** A market that always quotes the true answer gives
nobody a banked profit in the true world. It resists every class of traders, so over a fixed truth
the banked ideal always has a point. This also covers asking a trader to act the same on every
truth not yet excluded, since a rule that always bets on one fixed sequence already does that.

Together with the alarm this gives two horns, for all causal traders and one fixed truth:

| Win condition | What survives |
|---|---|
| banked riches | only markets that knew almost everything |
| possible riches, with infinitely many possibilities live | nothing |

Neither is an ideal *reasoner*. With possible riches and only the *continuous* traders, the silent
alarm does have the wanted pattern over a fixed truth: each countable family is resisted, and all
together are not. Whether that space forces anything beyond density is open.

## One example first: the silent alarm

An alarm may ring on one day, or never. Each morning the market prices the claim "it rings
today". The day passes and we find out. Suppose that in fact it stays silent forever.

Take one trader with one rule:

> If today's claim is cheap enough, buy a lot of it. Otherwise sell one unit.

"Cheap enough" means a price of at most 1/4^c, where c counts the purchases so far, and "a lot"
means 2^c units. All purchases together cost less than 2. Sales risk 1 in total, since the alarm
rings at most once.

**This trader exploits every market** in the sense of the logical induction paper. If it buys
infinitely often, then on each buying day the alarm *might still ring*, and it would be paid 2^c.
If it buys finitely often, prices stay above a fixed level and it earns that much every day.

So a market for all causal traders does not exist, and no pointless space can help: a single
trader's caught region is already everything.

### What the usual theory does to avoid this

It allows only traders whose orders vary continuously with prices, and only countably many. On
the alarm these two facts then hold together:

* every **countable** family of continuous traders is resisted by some market;
* every market is exploited by some continuous trader, even one that ignores prices.

This is the pattern of a random sequence: each countable list of tests can be passed, and no
sequence passes them all. The reason is about rates. Write p(n) for the price on day n.

* One trader sells a unit daily. It forces the prices to have a **finite** total.
* For any unbounded weights q(n), a trader buys q(n) units daily. It forces the total of
  q(n)p(n) to be **infinite**.

So the prices must have a finite total, but may not do so at any rate named in advance. Every
actual sequence has some rate.

## Where the trouble comes from

A trader's wealth depends on which world is true. The paper counts a trader as rich when its
wealth is unbounded over worlds *not yet ruled out*. The alarm buyer is rich only in this sense.
It never collects.

| A trader wins by | On the silent alarm | Survives all traders? |
|---|---|---|
| **possible riches**: huge wealth in a world not yet excluded | forces open-mindedness, at every rate | no |
| **banked riches**: huge wealth in every world not yet excluded | forces only a finite total | yes |

The first line is a demand on priors: never price a live possibility too low. How low is too low?
The trader class answers that. My reading is that **the trader class is a prior in disguise**.

## The bet

**Definition.** A *history* is a sequence of rounds. In each round a price in [0,1] is announced,
then traders bet having seen it, then a yes or no outcome is revealed. A trader is any causal
rule, with no continuity or computability condition, that never goes into debt. A set of histories
is *caught* if one trader becomes infinitely rich, in banked money, on all of it. The **ideal
space** is the space of histories with open tests identified when they differ by a caught set.

**Theorem A, to prove.** The ideal space is the union, as sublocales, of the random spaces
Ran(φ) of all forecasters φ. Its points are exactly the histories with finite total surprise,
that is, where the product of the prices given to what actually happened is positive.

In words: *a single history resists every trader only if its market already knew almost
everything.* If prices stay between 1/10 and 9/10, every single history is caught, and yet the
space of them is not empty. This needs open outcomes, as the correction explains. On the silent alarm, the points are
exactly the price sequences with a finite total.

**Theorem B, to prove.** Put two markets side by side on the same outcomes, with traders who see
both. On the ideal space of such pairs, the squared price differences have a finite total. What
remains after removing the trader class is *who can see what*. An all-knowing market and an
honest coin market can each be ideal alone, and not in view of each other.

### Why nonemptiness is not cheap here

Density alone would be free. Here every forecaster gives the ideal space full probability, and
a countable union of caught sets is caught.

### What would prove the bet wrong

1. **It is redundant.** If everything true on the ideal space only restates "for each forecaster,
   almost surely", the space is a name and not an insight. Theorem B and the deadline question
   are the tests. This is the risk I take most seriously.
2. **It does not reach logic.** *This has happened, for the reason in the correction.* A second
   worry was timing. Here every claim is settled the same day. In logical induction,
   claims stay open for a long time and are priced together. If the match between traders and
   forecasters fails there, the ideal is about coin tosses and not about reasoning.
3. **The points are wrong**: some history with infinite surprise that no trader catches.

## Deadlines

On the ideal space beliefs should converge without a usable deadline. LocaleLean proves, for
random coins, that no countable list of extra price reports is enough for every bounded
martingale. For any countable list of martingales, one extra price is enough. I expect both to
carry over, since random coins are part of the ideal space.

For one claim and one accuracy, a much smaller report works: **the total number of future large
swings**. Wait until that many have happened. Conversely a deadline lets you count them. Traders
force this number to be finite, and with a known budget they bound it, so the missing report is a
few bits long. The open question is whether a bounded reasoner can ever have those bits.

## What is known already

* Vovk, [Prequential probability](https://arxiv.org/abs/0905.1673): in the one-step yes/no game,
  the traders' upper probability is the supremum over forecasters, on all analytic sets. This is
  the engine for Theorem A. The compact case has its own proof, which may be all we need.
* Vovk and Shen, *Prequential randomness* (2008): the version for computable tests.
* Vovk, [Merging of opinions](https://arxiv.org/abs/0705.0372): two forecasters must merge or one
  is caught. This is the engine for Theorem B.
* Simpson, *Measure, randomness and sublocales* (2012): the random space of a single measure.
* A forum result attributed to Diffractor, *No constant distribution can be a logical inductor*,
  seems to be a relative of the alarm. I have seen only a secondhand description.

I did not find the ideal space, its points, or the single trader that beats every market. My
search was short, so treat that as weak evidence of novelty. What would be new is the space and
its consequences. The two engines are Vovk's.

## Proved, argued, guessed

**Proved** in [SilentAlarm.lean](../../Rati/LogicalInduction/SilentAlarm.lean), standard axioms:
`insurer_causal`, `insurer_exploits`, `no_market_resists_all`, `countable_resisted`,
`total_bounded`, `weighted_unbounded`.

**Argued, not checked in Lean:**
* The points in Theorem A. If the product is c > 0, no trader multiplies its money by more than
  1/c. If it is 0, the trader who bets everything on what happens becomes infinitely rich.
* Theorem A's union, from Vovk's theorem. Theorem B, from his merging theorem, under a mild
  condition on prices of exactly 0 and 1.
* The alarm argument works whenever infinitely many disjoint possibilities stay open every day.
  With finitely many worlds a weighted average resists everyone, as `mixture_li` already shows.
* The paper's own criterion with all continuous traders also gives a nonempty space. This is the
  cheap kind: finite beginnings never matter, so each trader's safe part is dense.

**Guessed:** Theorem A for claims that settle late. The transfer of the deadline results.

## Order of work if the bet is accepted as a theory of random outcomes

1. Theorem A for the one-step game, starting with its points.
2. Late-settling claims, on the smallest case: one claim, two days. This is the likeliest failure,
   so it comes before Theorem B.
3. Theorem B, then deadlines.

## What I now believe differently

* I expected causality to be the hard condition. It is not enough. One causal trader, knowing
  nothing about the truth, beats every market under the standard criterion.
* I expected the ideal to be "all traders" in place of "countably many". The win condition matters
  more. Counting possible riches makes a parameter unavoidable. I then thought that banked riches
  removed it. Over a fixed truth they leave only near-omniscience, so the parameter returns as
  what traders, and markets, can know.
* Hypothesis 2 was right. For the standard criterion, density comes free and means little.
* "No deadline" is not only a gap in our knowledge. On the alarm, traders actively punish any rate
  of convergence announced in advance.
