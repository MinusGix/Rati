# How much of the past must survive to rank every continuation?

Suppose the first three uses of something are enjoyable. Further uses leave me indifferent. You can tell me whether I would enjoy one more with a single bit. Can you keep that bit correct as I keep using it?

| Uses so far | Ask now | After one more | After two more | After three more |
|---|---|---|---|---|
| 0 | Yes | Yes | Yes | No |
| 1 | Yes | Yes | No | No |
| 2 | Yes | No | No | No |
| 3 or more | No | No | No | No |

Each entry answers whether the **next** use strictly helps. The first column has two answers. The table has four distinct rows. If you merge any two rows, some common continuation makes you give the wrong answer. Four states suffice, since you can store how many valuable uses remain and decrement on each use.

**The minimal state is the row of answers to every possible future comparison.** Its size is the number of distinct rows that histories can actually produce. We can often represent a row by something much smaller than a table, such as a counter.

[TemporalCompression.lean](../Rati/Bridge/TemporalCompression.lean) proves the characterization. [PreferenceMemory.lean](../Rati/Bridge/PreferenceMemory.lean) checks the bounds for arbitrary caps and a case with no finite bound. Run `lake build examples/TemporalCompression.lean` to check the [table and examples](../examples/TemporalCompression.lean).

If small mistakes are acceptable, [approximate temporal compression](APPROXIMATE_MEMORY.md) asks when a finite register suffices and how repeated decisions change the answer.

## The state and its update

Let $P_h(a,b)$ mean that after finite history $h$, plan $a$ is weakly below plan $b$. We can ask about both directions, preserving the distinction between a tie and an incomparable pair. The plans can be infinite. There is no assumption about adding or even measuring utilities.

The column index is a triple $(z,a,b)$. Here $z$ is any finite sequence of observations that might arrive before the comparison, including the empty sequence. Define

$$
S_h(z,a,b)=P_{hz}(a,b).
$$

Two histories share a state exactly when these functions agree everywhere. Equivalently, for every common intervening sequence they yield the same ranking over plans.

* **Necessity.** Starting from the same state, a deterministic update must give the same result after the same $z$. Any differing comparison witnesses a missing distinction.
* **Sufficiency.** To read the ranking, use $z$ empty. To update after event $x$, use $S_{hx}(z,a,b)=S_h(xz,a,b)$. The new table is determined by the old one.
* **Minimality.** Pick one history for each distinct row. Every correct machine must send those histories to different states. Conversely, give each realized row any distinct label and use the update above. Unreachable labels can be handled arbitrarily.

This is the Myhill–Nerode construction applied to comparison answers. For the single-language version see [mathlib's left quotients](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Computability/MyhillNerode.lean). In Rati, `profile_step`, `canonical` and `capacity_iff` establish the update, coarsest partition and exact capacity. With $m$ finite states a fixed-width binary register needs $\lceil\log_2 m\rceil$ bits. This counts persistent state only. It supplies no algorithm for deciding an arbitrary preference on infinite streams or for discovering whether two tables coincide.

## Why the decision-memory reduction is exact

Use the [decision task](DECISION_MEMORY.md) with the past as context, $(z,a,b)$ as query, a constant observation and a unique correct truth value. `fits_iff` proves that fitting this one-shot task into $n$ messages is equivalent to maintaining the current ranking online with $n$ states. A particular one-shot encoder can retain irrelevant details that it cannot update. Recoding it by the rows above removes those details.

This also explains why [a single handoff can be easier than streaming](STREAM_MEMORY.md#why-compressing-the-past-once-is-easier) in other decision tasks. Our decoder must reproduce every comparison exactly, with every delay represented in the query. If a decoder only has to select an acceptable action, it can sometimes answer identically under a tie and a strict preference. If later observations are supplied for free, it may recover distinctions from them. Either change calls for the more general decision-memory analysis.

Here all histories and all common extensions are allowed. No clock is provided. A deadline, free time signal, restrictions on possible observations or a history-dependent menu can change the answer. If feasibility itself matters, include it among the judgments to preserve.

## When today's ranking is already the minimal state

There is an exact one-step test (`current_iff`). For every pair of histories and every new observation,

$$
P_h=P_k\quad\Longrightarrow\quad P_{hx}=P_{kx}.
$$

If the test holds, induction gives agreement after arbitrary delays. If it fails, keeping only today's ranking loses information after one step.

In particular, suppose $R$ compares completed infinite histories and we can compare **all** infinite tails. Then $P_h(a,b)=R(ha,hb)$, so

$$
P_{hx}(a,b)=P_h(xa,xb).
$$

The comparison you will need tomorrow is already among the ones you could ask today. `streams` proves this for any relation on infinite streams. `prepend_closed` generalizes it to other plan spaces. This conclusion uses a fixed underlying preference and the ability to prepend the observed event to either plan. A later self that revises its preferences need not obey this identity.

The three-use example makes the difference concrete. Comparing just “take” and “skip” hides how close we are to satiation. Comparing two uses with three distinguishes someone with three useful uses left from someone with two. For a cap $K$, `Satiation.plans_iff` and `Satiation.profile_iff` show that the current ranking over all finite plans and the delayed rankings of the binary choice identify exactly the same counter. `Satiation.fits` proves the minimum of $K+1$ online states, including the zero cap.

## Even a binary ranking can require unbounded memory

Consider a stream of unit credits and debits. An audit is strictly preferred to skipping it whenever the balance is nonzero. At zero there is a tie. A single bit tells us everything about today's ranking.

For any two different balances, append enough credits or debits to cancel the first. Now the first history gives a tie and the second gives a strict preference. Every balance must therefore be distinguishable. Storing the signed balance suffices, since it can be updated by adding or subtracting one. `Balance.minimal` and `Balance.unbounded` prove these claims. Neither the order of the old transactions nor their separate counts need survive.

## Compressing a block before we know its past

A running agent knows its incoming state. An archive of a segment may have to work after any past. The minimal summary of a block $u$ is then its transformation of reachable states,

$$
T_u(S_h)=S_{hu},\qquad T_{uv}=T_v\circ T_u.
$$

`block_eq_iff` shows that two blocks induce the same transformation exactly when they give the same rankings in **every** preceding and following context. `block_append` allows blocks to be combined without replaying them.

For example, suppose a switch starts off and its position determines which of two plans is favored. Resetting it and toggling twice produce the same state from the start. They behave differently after a preceding toggle. The [switch example](../examples/TemporalCompression.lean) checks both claims. A stored block must distinguish reset from identity even though the running agent can forget that distinction once it knows the result.

Finally, `split_iff` connects this to [timestep granularity](TIME_GRANULARITY.md). Inserting a boundary into an unchanged episode preserves the minimal state exactly when it preserves the rankings in all contexts. If shortening a record changes the minimal state, there is a concrete kind of evidence to look for — a continuation and a pair of plans whose comparison changes.
