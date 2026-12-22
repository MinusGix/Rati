# Reasoning without a boundary

Most decision theory starts by cutting the world in two: an agent here, everything else there. This project tries not to start that way.

There are two aims, and they need each other.

* **Find the patterns.** There is probably a natural notion of what an agent is, and of what counts as a part, a copy or an observation. We would like to find it instead of assuming it.
* **Decide sensibly anyway.** A good decision theory should still work where nothing is cleanly an agent. We want to put a reasoner in such a world and say what it would be sane for it to do.

The method is to build small worlds out of ordinary stuff: places, contents and a law. Then every question about bets, copies or predictions is a question about what happens in the world.

This page says which claims are **proved** in Lean, and which are **guesses**. The Lean is in [`Rati/Patterns`](../Rati/Patterns.lean), four short files. The older work it replaces is described in [the audit](threads/PATTERN_PHYSICS_AUDIT.md).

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

## What comes next

**1. Put the bookmaker in the world.** Above, the set of deals that can happen is given. It should follow from the law: who can reach whom, what they see, and when. Then "you would never be exploited in practice" becomes a statement about distance and time.

**2. The hard question: when can something inside learn what moves with it?** Its own behavior may not be enough. Then it needs a trace of the wiring. Any difference between two laws can be written as one more bit of state, so the question is always the same: does that bit touch anything besides what *would* have happened? If it does, a record is possible. If it does not, looking cannot help. Then only assumptions about which worlds are likely, or reasoning about one's own code, could decide. The first goal is one world of each kind.

**3. Rough copies.** Real copies are never exact. The audit suggests what a part is: something you can overwrite while leaving the rest alone, faster than the rest leaks in. *Guess:* this gives boundaries that agree well enough for decisions, even if they do not agree exactly.

**4. Better, from inside.** So far "better" means that we compare the histories from outside. A reasoner has to do the comparing itself, with limited time and with itself as part of what it reasons about. That needs more than this page has.

## Where a boundary may still be hiding

Three places where these files still take something as given. The hub thread pointed them out.

* **Who can make the changes?** A rule is "changed" by us, from outside. `written_run` is a first step: the change is made by something in the world. But we still choose what it is wired to. In the end, the available changes should be what one region of the world can do to another.
* **Who decides what gets paid?** Tickets avoid the word "observer", but choosing which places are paid is the whole dispute between 1/3 and 1/2. What is missing is a physical account of observation. The smallest case: when does one bit in the world count as a *record* of another?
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
| [Story](../Rati/Patterns/Story.lean) | Assumed and installed predictors, contradictions |
