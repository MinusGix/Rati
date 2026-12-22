# Reasoning without a boundary

Most decision theory starts by cutting the world in two: an agent here, everything else there. This project tries not to start that way.

There are two aims, and they need each other.

* **Find the patterns.** There is probably a natural notion of what an agent is, and of what counts as a part, a copy or an observation. We would like to find it instead of assuming it.
* **Decide sensibly anyway.** A good decision theory should still work where nothing is cleanly an agent. We want to put a reasoner in such a world and say what it would be sane for it to do.

The method is to build small worlds out of ordinary stuff: places, contents and a law. Then every question about bets, copies or predictions is a question about what happens in the world.

This page says which claims are **proved** in Lean, and which are **guesses**. The Lean is in [`Rati/Patterns`](../Rati/Patterns.lean), seven short files. The older work it replaces is described in [the audit](threads/PATTERN_PHYSICS_AUDIT.md).

## Two points of view

Many confusions come from mixing two views of the same world.

* **Outside.** We hold the whole world in our hands. We can compare it with other worlds, consider any bet, and ask mathematical questions about what is inside.
* **Inside.** Something in the world can only use what reaches it, and only faces what can happen to it.

Both are legitimate and they can disagree. The four sections below are four places where they do.

### Dutch books: flawed, or actually exploitable?

A Dutch book is a set of bets, each acceptable to you, that together lose whatever happens. From outside we can consider every bet. Inside, someone has to offer the bet, and something has to settle it.

> **Proved** (`prices_safe_iff`). Your prices cannot be exploited exactly when some probability agrees with them on every ticket *that can be settled*. The other prices can be anything.

So an outside flaw can be harmless. It becomes an inside flaw when the world contains someone able to use it.

This also limits what betting can teach.

> **Proved** (`same_prices_iff_same_view`). Suppose the settler sees only part of the world. Betting with them can fix how likely each thing they may see is, and nothing more.

### Anthropics: how common am I?

Toss a coin. After heads you wake once. After tails you wake twice and cannot tell the wakings apart. At each waking you may bet on heads.

> **Proved** (`Tickets`). The fair price is the share of honored tickets that win. How the world is divided into places or observers matters only through how many tickets it honors.

If every waking is paid, the outside answer is 1/3. If one ticket is honored per world, it is 1/2. The inside answer can be different again:

| Who can deal with you | Which prices for heads are safe |
|---|---|
| Only someone at the wakings | **Any price from 0 to 1** (`wakings_alone`) |
| Someone who can also deal before the toss, at the fair price of 1/2 | **Exactly one:** 1/3 if every waking is paid, 1/2 if one per world (`wakings_and_sunday`) |

Wrong prices still lose money *on average* in the first case. But nobody can make you lose for certain. What pins the answer down is a deal that connects the time before the coin with the time after it.

None of this needs an observer. Something pays out when it detects a certain pattern, and the pattern need not be anyone. *Still open:* does anything in the world single out a way of counting when nobody is paying?

### "Suppose the predictor is always right"

This can mean two things.

* **Assumed from outside.** We throw away every history where the predictor is wrong.
* **Installed inside.** The world contains a device that makes announcements. It might fail.

An installed device always gives exactly one history. An assumption may leave none: an agent that hears the prediction and does the opposite contradicts it.

> **Proved** (`always_right_iff`). A predictor can be right about every rule exactly when the rule hears *nothing at all* about what was predicted. It does not matter how clever the predictor is, or that it has read the rule.

If anything leaks, the assumption quietly excludes some rules (`assumed_empty_iff`). When we then say "the agent should do X", we are comparing rules in different sets of worlds. Installing the device inside always gives a coherent story. The price is that the predictor may be wrong in it.

There is also a middle case, a world whose rules contradict each other, but not right away.

> **Proved** (`coherent_iff`). Let each demand on the history concern finitely many places and times, with finitely many possible contents at each. If the demands cannot all be met, then some finite number of them already cannot.

So a contradiction is always finite. It need not have a *place*. Suppose the first cell is 0, each cell equals the one before, and cell 1000 is 1. The clash takes 1002 demands together, and dropping any one of them removes it.

*Still open:* a partial physics that blows up eventually. If the demands clash there is no complete history, so we must first say which partial history its inhabitants live in. Only then can we ask whether their reasoning is sound.

### Which things move with me?

"What if my rule were different?" needs an answer to "different where?" There may be a copy of me next door.

> **Proved** (`change_run_eq`, `best_iff`). If each place depends only on places near it, two ways of drawing the boundary recommend the same rules, as long as they differ only at places too far away to affect the score in time.

So a fuzzy boundary is often harmless. But not always. Take two twins who play a Prisoner's Dilemma and both cooperate. If only my rule can be changed, defecting is best. If both change together, cooperating is best.

> **Proved** (`twins_disagree`, `same_history`). In both cases the law of the actual world is the same. Add the thing that wrote the rule, wired to one twin or to both. Even then, everything that happens is the same in the two worlds, and the best thing to have written is opposite.

From outside we settle it by looking at the wiring (`written_run`). In that example the wiring is part of the law, so nothing inside was given a chance to see it. In a world made only of stuff, the wiring is stuff too.

> **Proved** (`note_tells`). Make the wiring ordinary state and let a note copy it. The twins still play the same forever, but the note says which case it is.

So here the twins' **behavior** does not reveal what moves with them. Something else might. What decides it is whether anything carries the state of the wiring to the twin, and that is limited by distance and time (`run_eq_of_reach`).

## What is a record?

A footprint is a record of a foot, whether or not anyone looks. So the definition should not mention a reader. It does need one other thing: a set of ways the world could have started.

> **Definition** (`Records`). A note is a record of a fact if, among the possible starts, what the note says settles what the fact was.

A record that lasts is one for which this stays true at later times. A shadow is a record too, but only until the thing moves.

A record must also be somewhere the thing could reach, provided the thing could have been different while all else was the same (`Records.reaches`).

**The surprise is how much depends on the possible starts.** Suppose the world is reversible, as basic physics seems to be: nothing is ever truly erased. And suppose nothing is ruled out at the start.

> **Proved** (`no_copies`). Then no fact that varies has records in two places at once. A thing and a note about it cannot both exist.
>
> **Proved** (`no_evidence`). In a finite world of this kind, with all starts counted equally, there is not even slight evidence. At every later time, what is here is exactly independent of what is there.

The reason is short. If two notes could say anything together, they could contradict each other. So they cannot both be reliable.

Yet our world is full of footprints. Something must have been ruled out at the start, and we can say how much. A blank page is a place known to be empty.

> **Proved** (`copies_cost`, `stamp_blank`). In a finite reversible world, making $k$ places surely hold the same thing takes at least $k-1$ blank places' worth of restriction on the start. For bits, that is also enough: a reversible stamp makes the copies.

The bound holds at every later time, so such a world has a fixed budget. Blank pages can be moved around but never made. If overwriting is possible, copies can be made from any start (`overwrite_records`), because overwriting forgets what was on the page.

This is close to known physics: Landauer's principle about the cost of erasing, and the idea that memories depend on the universe having started in a special state. What I find useful is what it says about our questions.

* **Observers are not free.** An exact copy of an observation is a record in another place, so it uses up blanks. A finite reversible world limits how many copies there can be. *Not yet worked out:* what this does to counting in anthropics.
* **A note cannot vouch for itself.** Trusting any note means assuming something about the past, such as that the page was blank before. Whoever could write on it first can forge it. If every start is possible, so is a page that was always written on. A reasoner inside has to bring this assumption along. This is where the worry about false memories and Boltzmann brains enters.
* **Erasing appears again.** In [the audit](threads/PATTERN_PHYSICS_AUDIT.md), being able to erase a part made it a part. Here it makes records possible.

### A record can be a coincidence

Two coins that happen to start out alike are records of each other in this sense. Nothing passed between them. So a record only *carries information*. To call it an **observation**, we also ask that the note **follows** the thing: had the thing alone been different, the note would have been different (`Observes`). The two halves are independent.

| Case | Carries information? | Follows it? |
|---|---|---|
| Two coins that start out alike (`coincidence`) | Yes | No |
| A reversible stamp on a page with unknown writing (`unknown_page`) | No | Yes |
| Two notes with one author, each about the *other* (`common_cause`) | Yes | No |
| Either of those notes, about the author | Yes | Yes |

If the thing could have been different while all else was the same, every record of it is an observation (`Records.observes`). The limits above hold for all records, so they hold for observations.

The price is that "had it been different" is back, and with it the question of who chooses the changes. It seems better to have that in sight.

For the twins, the note is a record of the wiring at every later time (`note_records`), and what the twins do is not (`play_does_not`).

## Learning what moves with me

I meet someone. We compare our answers to some old questions, and they agree. Now we both face a new question: help the other, at a cost, or not. Should I help those who pass the test?

They may be a **copy**: whatever wrote my rule wrote theirs too, so changing my answer changes theirs. Or they may be a **stranger** who has agreed with me so far. A stranger's answer stays what it is.

> **Proved.** One difference shows there was no shared author (`difference_refutes`, for exact copies). No amount of agreement shows that there was one, even on every question there is (`agreement_never_proves`).

So behavior alone is never a record of who moves with me. Something has to be assumed about coincidences. Given that, the question has an exact answer. Let being helped be worth $v$ and helping cost $g$. Rough copies pass the test with some probability, and *slip* on the new question, doing the opposite of my rule, with probability $s$.

> **Proved** (`trust_iff`). Helping everyone who passes is best exactly when
>
> $$g\cdot(\text{copies who pass}+\text{strangers who pass})\ \le\ v\,(1-2s)\cdot(\text{copies who pass}).$$

This judges the rule from outside, by its average result. It never asks what I should believe on seeing the test. What it says:

* **Odd agreement is worth more.** Only the strangers who pass count against trust. If strangers answer by tossing coins, each question halves them (`chance_coins`). In a Prisoner's Dilemma where copies are one pair in a thousand, ten questions are enough (`trust_twins`). Agreeing on things everyone agrees on shows nothing.
* **There is a floor.** No test removes those who were written separately and came out the same (`chance_ge`). If they never look at me, they act just as I do and still do not move with me.
* **Copies need not be exact, but there is a limit.** They must follow my change more often than not, by enough: $v(1-2s)\ge g$. Below that, certainty that the other is a copy does not help (`too_rough`). In the Prisoner's Dilemma here ($v=2$, $g=1$), copies may slip up to a quarter of the time.

### Following, wherever it comes from

There is a third kind of other: someone who **reads** me, and helps those they expect to help. They were written separately, and still they move with me. This may matter more between people and AIs than shared authorship does. It is also where the project's modal agents belong.

> **Proved** (`follow_iff`). Take any mixture of others. For each kind, let its *following* be how much likelier it is to help if my rule helps. Helping is best exactly when $g \le v\cdot(\text{average following})$.

An exact copy or a perfect reader has following 1. A copy that slips has $1-2s$. Someone who ignores me has 0. Someone who does the opposite has $-1$. The reason they follow makes no difference.

**Being alike and moving together are different things.** Someone can pass every test and be a stranger. A poor likeness can still move with me often enough to matter. For decisions, only the second counts, and this gives a measure of it.

I cannot test for copies by varying my own behavior with a private coin. That shows what follows the coin. A copy follows my rule's *author*, and I am not the author. *Argued, not in Lean.*

## Imitators

An imitator studies me first. It can pass every test I would think of, and then do something else when it counts. More tests do not help if it knows which question is real. So hide that: ask several questions, and let only one of them be real.

> **Proved** (`guess_of_imitator`, `imitator_of_guess`). An imitator can fool me **exactly as often as it can guess which question is real** from what reaches it.

This holds for any imitator, however clever, with no assumption about what imitators are like. To pass the tests and differ only on the real question, it has to pick out the real question. That is all there is to it, in both directions. When questions come one at a time, it needs an alarm that rings at the real one and at no other (`alarm_iff`).

So the question about trust has become a question about records: does anything that reaches the imitator tell it which one is real?

* **If nothing does,** and the real question is drawn evenly from $n$, it fools me at most once in $n$ times.
* **Small leaks add a small amount** (`leak_bound`). Let the *leak* be how much likelier some signs become because a question is real, on average. The chance of being fooled is at most $1/n$ plus the leak. More tests shrink the first part and never the second. An imitator that acts only on the giveaway signs can use a leak however many tests there are.
* **Distance is a guarantee** (`out_of_reach`). If whatever settles which question is real cannot reach the imitator before it has answered, then at most one choice of the real question lets it fool me. The simplest way is to choose *after* all the answers are in. That works only for answers that can wait.

### Dealing with someone unknown

Suppose I help whoever passes every test, at cost $g$, and being helped is worth $v$.

> **Proved** (`dealing`). My average result is $(v-g)$ times the share who pass, minus $v$ times the chance of being fooled.

If nothing leaks and $v\ge g$, I lose at most $v/n$ on average, *whoever they are*. This compares helping with walking away. It does not compare it with cheating them on the real question. If I did that, I would be the imitator.

### A whole lifetime of real questions

There may be many rounds, each with its own real question among $n$. Suppose one failed test ends all dealings for good.

> **Proved** (`lifetime_even`). If nothing leaks and the real question is drawn evenly each time, no imitator can expect to fool me more than $1/(n-1)$ times over **any** number of rounds.

Each attempt probably ends the game, so there is little to gain however long the imitator waits. This holds even if I never notice being fooled, and even if it learns every past real question. It assumes that "for good" means it: the same one must not come back under another name.

Leaks change this, and what matters is not how much leaks on average.

> **Proved** (`lifetime_le`). If no sign that could ever appear makes any question real with probability above $c$, the total is at most $c/(1-c)$, over any number of rounds.
>
> **Proved** (`clear_sign`). If a clear sign appears with probability $e$ in each round, an imitator that waits for it is never caught, and expects to fool me $k\cdot e$ times in $k$ rounds.

**So over a lifetime the worst sign counts, not the average one.** Many faint hints do little harm. One clear sign in a thousand rounds defeats everything, because a patient imitator can wait for it. Differential privacy measures leaks by the worst case for a similar reason. The hub thread suggested both the extension to many rounds and this split.

### Acts that cannot wait

Choosing afterwards is no use when an act takes effect at once. If the other can be copied and frozen, there is another way: ask for the **rule**, not the answer. Let separate copies answer each question. No news of the choice can reach them.

> **Proved** (`frozen`). A frozen rule that could fool me about two different questions must be using a difference in how each *looks* when it is real.

So the only leak left is in the question itself. This fits software and does not fit people. It ends when the rule can change afterwards.

### What this does not cover

* A low chance of being fooled is not enough when one failure is a disaster.
* I must know which answers to expect, and the tests must look real. High stakes that cannot be faked are themselves a leak.
* It catches those who behave until it counts. Someone who behaves always, for bad reasons, is not caught, and in these questions does no harm.

Choosing afterwards which case counts is an old idea. Cryptographers call it cut and choose. What is added here is the exact match with guessing, and that the leak is a physical matter of what reaches whom.

## What comes next

**1. Put the bookmaker in the world.** Above, the set of deals that can happen is given. It should follow from the law: who can reach whom, what they see, and when. Then "you would never be exploited in practice" becomes a statement about distance and time.

**2. Where do the assumptions come from?** Learning about copies starts from some weight on "this is a copy" and some idea of what strangers do. Both are given from outside so far. *Guess:* the cost of copies should say something about the first.

**3. Clear signs that cannot be avoided.** Some real decisions cannot be made to look like tests. What can be done about someone who may be waiting for one?

**4. Better, from inside.** So far "better" means that we compare the histories from outside. A reasoner has to do the comparing itself, with limited time and with itself as part of what it reasons about. That needs more than this page has.

## Where a boundary may still be hiding

Places where these files still take something as given. The hub thread pointed out most of them.

* **Who can make the changes?** A rule is "changed" by us, from outside. `written_run` is a first step: the change is made by something in the world. But we still choose what it is wired to. In the end, the available changes should be what one region of the world can do to another.
* **Who decides what gets paid?** Tickets avoid the word "observer", but choosing which places are paid is the whole dispute between 1/3 and 1/2. Records say what could be paid for. They do not say which records count.
* **Which starts are possible?** A record is only a record relative to these. So far we choose them from outside.
* **What makes a pattern more than a part?** Two memory cells can be erased separately, and nobody would call them agents. A proposed property should be tried on a rock, a flame, a thermostat and a copied program. Perhaps it only comes in degrees.

## Running it

```sh
lake build Rati.Patterns
```

| File | What it contains |
|---|---|
| [World](../Rati/Patterns/World.lean) | Places, laws, changing a rule, the twins |
| [Tickets](../Rati/Patterns/Tickets.lean) | Bets settled by physics |
| [Book](../Rati/Patterns/Book.lean) | Dutch books that can happen |
| [Record](../Rati/Patterns/Record.lean) | Records, observations, and what copies cost |
| [Copies](../Rati/Patterns/Copies.lean) | When to trust a likeness |
| [Hidden](../Rati/Patterns/Hidden.lean) | Imitators, and hiding which question is real |
| [Story](../Rati/Patterns/Story.lean) | Assumed and installed predictors, contradictions |
