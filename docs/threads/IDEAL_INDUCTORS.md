# Is there an ideal logical inductor?

*Status: the main questions are settled and the answers are proved in Lean. What is still only
argued or guessed is listed near the end.*

**Short answer.** For reasoning about facts, no. As soon as infinitely many possibilities stay
open, a single trader beats every market, so there is nothing for an ideal space to contain. If
we make winning harder for traders, the ideal exists but contains only markets that already knew
almost everything. For *random* outcomes the ideal space does exist, and it is the space of all
honest forecasters at once.

**What replaces it.** There is no strongest reasoner, but there are things every strong enough
reasoner must satisfy. Two of them are now exact: how cheap insurance may get, and when two
reasoners who watch each other must agree.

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

## The alarm is not special

The same trader works far beyond alarms. Take any claims that can be combined with "and" and
"and not". They may settle at any time, late or never. Call two possibilities different when some
claim tells them apart.

**Theorem.** Either of these happens, and never both:

* Every day, infinitely many possibilities are still open. Then **one causal trader exploits
  every market**.
* On some day only finitely many are left. Then **one market resists every trader**, even one
  that knows the truth. It quotes the average over the possibilities that remain in the end.

The reason is short. With infinitely many possibilities there are infinitely many *exclusive*
claims, of which at most one can be true. If one of them is cheap, buy insurance on it. If none is
cheap, sell many of them: the income is large, and at most one has to be paid.

In the paper's own setting the facts known on any day are consistent and mention finitely many
basic statements out of infinitely many. So the first case always holds. No logical inductor resists all causal traders, and none
resists all *continuous* traders either, since the winning orders can be written down in advance.

## Two ways to win, two failures

A trader's wealth depends on which world is true. The paper calls a trader rich when its wealth is
unbounded over worlds *not yet ruled out*. The alarm buyer is rich only in this sense. It never
collects. We could instead demand *banked* riches: wealth in every world still possible.

| A trader wins by | What survives all causal traders over one fixed truth |
|---|---|
| possible riches, uncertainty never finite | nothing |
| banked riches | only markets that already knew almost everything |

For the second line, a market that quotes the true answers gives nobody a profit in the true
world, so it resists every class of traders. Hence restricting the traders cannot remove it.

The first line is a demand on priors: never price a live possibility too low. How low is too low?
Only the trader class answers that. My reading is that **the trader class is a prior in
disguise**, and the theorem says that this parameter cannot be removed.

## What the paper's rule leaves

With possible riches and continuous traders, each countable family is resisted by some market and
no market resists them all. This is the pattern of a random sequence, so there is a space without
points here. Does it say anything?

I feared it would only say "whatever is typical". That is wrong. On the alarm:

* One seller forces the prices below every fixed level from some day on. A *typical* price
  sequence, in the sense of Baire category, exceeds each level below 1 infinitely often. So
  typical markets are exploited.
* Every countable family is resisted by some market whose prices **all** stay below any level
  fixed in advance. Those markets form a very thin set.

So the space sits where typical markets are not. What it forces is about rates. Write p(n) for the
price on day n. The total of p(n) is finite. For any unbounded weights q(n) named in advance, the
total of q(n)p(n) is infinite. The prices must settle, and may not do so at any rate named in
advance. Every actual sequence has some rate, which is why the space has no points.

The beginning of the market is free: its first N days can be replaced by any prices, for any N.

## What every strong enough market must satisfy

Call a property **forced** if some countable family of continuous traders can only be resisted by
markets that have it. Countably many forced properties are forced together, and they never
contradict each other. Yet if uncertainty never becomes finite, every single market lacks one of
them. So the forced properties describe the paper's space without naming any point of it.

### How cheap may insurance get?

The criterion says "never price a live possibility too low" and does not say how low. On the alarm
the answer is exact.

**Theorem.** Name a schedule f(n) in advance. "From some day on, the price is at least f(n)" is
forced exactly when f has a finite total.

So f(n) = 1/n² is forced as a lower bound, and so is 1/n^1.01. The schedule 1/n is not. Insurance
must cost more than every affordable schedule, and nothing more can be demanded. Universal priors
have a similar property: they stay above every computable schedule with a finite total, up to a
constant factor. The class of traders decides which schedules count as "named in advance".

### When must two reasoners agree?

Put two markets side by side on the same claims, and let traders read both sets of prices.

*Example.* One market says 1/3 that there is life on some planet nobody will ever visit. The other
says 2/3. If a single trader can work in both, it buys at 1/3 and sells at 2/3 and gains every day,
whatever the truth is. If every trader works in only one of them, nobody gains anything, and the
two can go on forever.

| | Claim settles by the next day | Claim settles some day | Claim never settles |
|---|---|---|---|
| **A trader works in both markets** | agree, finite total | agree, finite total | agree, finite total |
| **Each trader works in one, and sees both** | agree, finite total | agree | may differ forever |

"Finite total" means that the squared price differences have a finite sum. "Agree" means that the
prices differ by any fixed amount on only finitely many days.

**Who does the work in the second row?** Two traders, one in each market. Each bets toward the
other market's price. Their two growth factors multiply to more than 1 whatever the answer is, so
if the markets keep differing, one of the two traders becomes unboundedly rich. Neither trader
knows anything in advance: an answer is used only after it is out.

**Slow answers.** Money in open bets is not free for the next bet, so a trader has to wait. The
trick is to stake only a share of the free money, and only when the prices really differ. Every
bet returns some day, so the money is free again when a later difference comes. Agreement
survives any delay. My proof loses the finite total here, and I do not know whether it must.

**Mixed questions are not covered.** The second row of the table needs *every* claim in the
sequence to settle. The traders in the proof stake all their free money on one large difference. If
that claim never settles, the money is gone and later disagreement goes unpunished. The next
section is about this case.

**A warning about "forced".** For one fixed truth, some trader simply knows the answers. It forces
the prices to be right *before* a prompt claim settles, and then agreement is trivial. That is why
the theorems are stated for two explicit traders who know nothing in advance.

**What this suggests, as a reading and not a result.** Watching each other makes two reasoners
agree where the world answers. Where it never does, agreement needs somebody who can hold both
sides of a deal at once. For a human and an AI, values and untested claims are in that last
column. So the useful question may be what could play the part of that trader.

Such a trader makes the two *reports* agree. That gives no reason to think either is right. And if a
price stands for a rate of exchange and not a belief, prices can meet while tastes stay different,
as in ordinary trade. What a price means when the claim is a value has to be settled first.

### How much disagreement can unanswerable questions protect?

*Example.* Each day brings a new question. Three in ten are never answered, and nobody can tell
which. The other questions turn out yes or no like fair coins. A cautious market treats an
unanswerable question as probably false, and a hopeful one treats it as probably true. On a new
question the first says 0.36 and the second 0.64. The gap of 0.28 holds every day, also on the
questions that do get answered. No honest trader who works in one of the markets can end it.

**Theorem.** Let a share u of the questions go unanswered. Traders are honest: they never use a
future event. Each works in one market and sees both.

* **A gap above u is punished.** Two fixed traders force this. For every a below e, the number of
  days with a gap of at least e, times a, is at most the number of unanswered questions plus a
  constant. So the gap cannot stay at any level above u.
* **A gap below u survives.** Take any g < u and any countable family of honest traders. Some
  course of events has a share u of unanswered questions, and on it two markets resist the whole
  family and stay g apart on every new question.

So the share of unanswerable questions is exactly the largest gap that can last.

*Why.* An answered question pays the two traders the gap. An unanswered one costs them at most one
minus the gap, because they set that much aside for good. At gap e the average is
(1−u)e − u(1−e) = e−u. In the other direction, each market is a fair price under its own belief about
unanswerable questions. Those beliefs can differ as much as they like, since nothing tests them.

*What the theorem assumes.* In the second half, which questions go unanswered must look random to the
traders. If they could recognize such questions, they would skip them. The first half counts an
answer that takes longer than a day as missing.

#### What the gap is about

**An earlier version of this page said that unanswerable questions protect disagreement on testable
ones. That was wrong.** Take the example apart. Both markets give 0.35 to "it will be answered yes".
The cautious one adds 0.01 for "true but never answered", and the hopeful one adds 0.29. If a
question does get answered, both would have said 1/2. They differ only about what nobody will see.
The price of "true" mixes the two parts, so the gap shows up on every question.

**Theorem.** Let the markets also price "by tomorrow the answer is yes", and the same for no and for
"no answer yet". These claims always settle by the next day. So two honest traders force agreement
on them, and the squared differences have a finite total, *whatever share of questions goes
unanswered*.

So two strong reasoners who watch each other agree on what will be seen. They can keep a difference
about what will not be seen, and a price for "true" can hide up to u of it inside a number that looks
testable. The practical advice is about how to ask: ask for the answer you will see, and not only for
the truth.

Not proved: that both can happen at once in this richer language, with agreement on what is seen and
a lasting gap of up to u on "true". The example suggests it.

## The ideal space for random outcomes

Now leave the *outcomes* open too. A **history** is a sequence of rounds. A price in [0,1] is
announced, then traders bet, then a yes or no is revealed. A trader is any causal rule that never
goes into debt, with no continuity condition. A set of histories is *caught* if one trader becomes
infinitely rich on all of it. In the **ideal space**, two open tests are the same when they differ
by a caught set.

**Theorem A.** The ideal space is the union, as sublocales, of the random spaces of all
forecasters. In words: a trader catches the difference between two tests exactly when every honest
forecaster gives it probability zero.

Its slices show what the pieces are:

| Hold fixed | What remains |
|---|---|
| nothing | all forecasters at once |
| the forecaster | the random space of that forecaster |
| the answers | only points: markets with finite total surprise |
| nothing, but keep prices between 1/10 and 9/10 | not empty, and no points |

Total surprise is finite when the prices given to what actually happened have a positive product.
So a single history resists every trader only if its market already knew almost everything. The
pointless part comes from leaving the outcomes open. It is randomness of the world and not
uncertainty about logic. The third row is why this space is no account of reasoning.

**Theorem B.** Put two markets side by side on the same answers, with traders who see both. If the
squared price differences have an infinite total, one of two fixed traders becomes infinitely
rich, whatever the answers are. Both traders use one rule: bet as if the true chance were the
average of the two prices. So an all-knowing market and an honest coin market can each be ideal
alone, and not in view of each other. What matters is *who can see what*.

### Is the space more than a name?

This was the risk I took most seriously, and it has partly come true. Theorem A says that a
statement about open tests holds on the ideal space exactly when it holds almost surely for every
forecaster. The space adds no new truths of that kind. What it adds is the slices, which show at a
glance that the randomness comes from the outcomes. Theorem B is a theorem about traders and does
not need the space.

## Convergence without deadlines

On the alarm, "no deadline" is not only a gap in our knowledge. Traders punish any rate of
convergence announced in advance.

For one claim and one accuracy, a smaller report than a deadline works: **the total number of
future large swings**. Wait until that many have happened. Conversely a deadline lets you count
them. Whether a bounded reasoner can ever have those few bits is open.

## What was known already

* Vovk, [Prequential probability](https://arxiv.org/abs/0905.1673): the traders' upper probability
  is the supremum over forecasters, on all analytic sets. Theorem A rests on the case of countable
  unions of closed sets, which is proved directly.
* Vovk and Shen, *Prequential randomness* (2008): the version for computable tests.
* Vovk, [Merging of opinions](https://arxiv.org/abs/0705.0372): sharper relatives of Theorem B.
* Simpson, *Measure, randomness and sublocales* (2012): the random space of a single measure.
* A forum result attributed to Diffractor, *No constant distribution can be a logical inductor*,
  seems to be a relative of the alarm. I have seen only a secondhand description.

I did not find the ideal space, or the exact condition for one trader to beat every market. My
search was short, so treat that as weak evidence of novelty.

## Proved, argued, guessed

**Proved in Lean, standard axioms only**

* In Rati, [SilentAlarm.lean](../../Rati/LogicalInduction/SilentAlarm.lean): the alarm trader, and
  the two demands on rates.
* In Rati, [Dichotomy.lean](../../Rati/LogicalInduction/Dichotomy.lean): the exact condition
  (`no_market_iff`, `resists_all_iff`), that the paper's setting is always the first case
  (`neverFinite_of_finite_facts`), the truth-quoting market (`truth_resists`), the free
  beginning (`resisted_from_any_start`) and the thin set (`cheap_resisted`).
* In Rati, [Forced.lean](../../Rati/LogicalInduction/Forced.lean): forced properties hold together
  (`forcedBy` and its instances), each market lacks one (`avoids_forced`), the price of insurance
  (`insurance_iff`), and what typical price sequences do (`typical_dear`).
* In Rati, [ForcedAgreement.lean](../../Rati/LogicalInduction/ForcedAgreement.lean): the table on
  agreement (`arbitrage_forced`, `prompt_agreement`, `late_agreement`, `agreement_forced`,
  `never_settled`, `disagreement_allowed`), the traders' ignorance (`bettor_honest`), and the
  warning (`foreknowledge`).
* In Rati, [GapThreshold.lean](../../Rati/LogicalInduction/GapThreshold.lean): the largest lasting
  gap. Above the share: `gap_punished`, `honest_punish`, `honest_close`. Below it: `gap_survives`,
  `gap_rivals`. What the gap is about: `quote_new`, `seen_agreement`.
* In LocaleLean, branch `claude/ideal-inductors`, folder `LocaleLean/Game`: Theorem A
  (`ideal_eq_iSup_ran`), the slices (`fix_forecaster`, `fix_answers`, `unsure_ne_bot`,
  `unsure_no_points`), the points (`point_iff`) and Theorem B (`disagree_rich`). Rati does not
  depend on LocaleLean.

**Argued, not checked in Lean**

* For the paper's rule, take any Borel set of markets. Either one continuous trader exploits all
  of it, or there is a method that turns every continuous trader into a market in that set
  resisting it. This follows by treating trader and market as players in an infinite game and
  using Borel determinacy. It would describe the paper's space completely: the sets that matter
  are those within which a logical induction algorithm can stay.

**Guessed**

* The ideal space of random outcomes, for claims that settle late.
* That the known results on extra price reports for random coins carry over to the ideal space.

## Open problems we are tracking

Each has a statement sharp enough to try in Lean.

1. **Both at once.** Prove `gap_survives` in the language that can also speak about answers. The two
   markets should agree exactly on what will be seen and stay g apart on "true". *Not started.*
2. **Does waiting cost the finite total?** Find markets that resist every honest trader working in
   one market, on claims that all settle, where the squared differences have an infinite total. Or
   show that there are none. *Not started.*
3. **How little trade is enough?** Arbitrage by one trader forces agreement on everything. Suppose
   that trader may move only a limited amount, or only on some claims. Which agreement is left on
   claims that never settle? This is the question closest to the main aim. *Not started.*
4. **Insurance beyond the alarm.** `insurance_iff` treats one alarm. State and prove it for any
   sequence of exclusive claims, and then for claims that are not exclusive. *Not started.*
5. **The game.** For any Borel set of markets, one trader exploits all of it, or a method finds a
   resisting market inside it. Mathlib seems to lack Borel determinacy, so start with closed sets
   or look for a direct proof. *Argued, not in Lean.*
6. **Random outcomes with late answers.** The purse in `ForcedAgreement.lean` handles late money
   for two traders. Can it carry Theorem A to late claims? *Not started.*
7. **Swings and deadlines.** Write down in Lean that the number of future large swings and a
   deadline can each be computed from the other. *Argued, not in Lean.*

## What I now believe differently

* I expected causality to be the hard condition. It is not enough. One causal trader, knowing
  nothing about the truth, beats every market whenever uncertainty stays infinite.
* I expected the alarm to be a special trick. It is the general case, and the only escape is that
  uncertainty becomes finite.
* I expected the ideal to be "all traders" in place of "countably many". The win condition matters
  more. One choice leaves nothing and the other leaves near-omniscience.
* I expected the paper's own space to be about typical markets. It avoids them.
* An ideal space needs randomness in the outcomes. Ignorance about fixed facts does not supply it.
* I expected that watching each other might be enough for agreement everywhere. It is enough only
  where answers arrive, however late.
* I expected "how open-minded?" to have no answer inside the criterion. For exclusive claims it has
  an exact one, once we say which schedules can be named in advance.
* A share u of unanswerable questions protects a gap of up to u in the price of "true", and the bound
  is exact. I first took this for disagreement about testable matters. It is not: the two agree on
  every answer that will be seen.
