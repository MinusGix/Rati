# What should a reasoner keep after setup?

A regular opponent accounts for two out of every three encounters. With one persistent slot and one batch of three matches, the cheapest plan remembers that opponent's answer. With three batches the cheapest plan **buys the same answer, uses it to calibrate the simulator, then forgets it**.

The mix of encounters has stayed fixed. The longer horizon makes a different use of the same evidence worthwhile.

## What has to be paid for?

This extends the [deadline game](DEADLINE.md). The regular opponent has a fixed but unknown type. Each fresh opponent can be either FairBot or an unconditional cooperator. A simulation finishes in two levels for one type and seven for the other. Which type is faster stays fixed across the workload.

Every decision must match PrudentBot's payoff in every possible world. We minimize the cost of doing so, with no prior over opponents. The workload is known in advance. Each match starts fresh, with the same persistent record. Transient results are cleared between matches.

The [example](../examples/Investment.lean) uses the following prices. They are assumptions about how to trade resources against one another.

| Operation | Setup charge | Charge per live use |
|---|---:|---:|
| Buy the reply to fixed defection | 7 if bought during setup | 7 |
| Build the proof engine and its specification interface | 6 once | 3 per search |
| Time a cooperative simulation of the regular opponent | 2 | — |
| Benchmark a known FairBot | 12 access + 2 simulation | — |
| Simulate the opponent against defection to depth 2 | — | 2, including timeout |
| Look up a compiled move | — | 0 |

The proof engine uses the [verified search](../Rati/Bridge/ResponseSearch.lean). Running it in setup also costs 3. Its result can be compiled into a single action bit and the engine released. If retained, the engine occupies one hardware slot for the workload. A slot can alternatively store one bit of data. This models contention for hardware. It makes no claim about the number of bits in an implementation of the engine.

The kit, retained hardware and live operation for each class of match are fixed before the hidden facts are observed. The live decoder may depend on the entire persistent message and the result of its operation. The model leaves transient setup workspace, Boolean operations and the fixed decoder uncharged. It excludes adaptive purchases, learning between matches and reconfiguring hardware mid-run.

## Why time a cooperative trial?

Write **A** for whether the regular opponent cooperates against defection and **L** for whether the unconditional cooperator is fast. Both types cooperate against cooperation. The timing measurement returns a timeout exactly when A and L differ.

So the three available facts are A, L and A XOR L. Any two recover the third. A timing measurement alone leaves both possible types in the slow case. Once A has been purchased for 7, spending another 2 on timing produces L for 9 in total. A separate reference would cost 14.

The resulting executable rule is simple. Simulate the response to defection. If it returns, use the opposite move. On timeout the opponent must be the slow type, so the stored calibration bit selects the move. That bit also works against strangers.

[Preparation](../Rati/Bridge/Preparation.lean) verifies these identities against the probe, virtual machine and proof search. It also verifies that a completed proof search and an external reply produce the same decision bit. The bit records the conclusion. It cannot serve as a proof certificate for an independent verifier.

## Exact cost for one slot

Let R count regular encounters, F count fresh ones, and N = R + F. Let P be the probe price (at least 3), B the engine build price and H the total price of benchmarking the reference. The cheapest ways to prepare the two bits are

```text
direct answer D = min(P, B + 3)
answer        A = min(D, H + 2)
layout        L = min(H, D + 2)
```

Here A and L denote the costs of the corresponding bits. The [one-slot theorem](../Rati/Bridge/OneSlot.lean) gives the minimum of four bills.

| What persists | Total cost | Example with R = 2n and F = n |
|---|---:|---:|
| Nothing, buy every reply | PN | 21n |
| Proof engine | B + 3N | 6 + 9n |
| Regular answer | A + PF | 7 + 7n |
| Calibrated timeout rule | L + 2N | 9 + 6n |

For positive batch counts, the regular answer wins at one batch, ties calibration at two and loses to calibration thereafter. The [checked example](../examples/Investment.lean) proves both cutoffs for arbitrary n. With strangers only, rent a probe for one encounter, retain the engine for two, tie the engine and calibration at three, and prefer calibration from four onwards.

At six regular encounters and three fresh ones the optimizer finds minimum bills of **63, 27 and 15** with zero, one and two slots respectively. The second slot lets the reasoner retain both products of the same setup. It saves twelve units of repeated simulation without another purchase.

## Why search only these records?

An encoder can compute any deterministic function of the setup transcript. [`compress`](../Rati/Bridge/Cache.lean) proves that it can be replaced at no extra space by the empty record, the regular answer, the calibration bit or both, while still supporting the same live operations.

* Direct lookup for the regular opponent forces the message to distinguish the two regular answers.
* Simulation against strangers forces the message to distinguish the layouts. Otherwise a timeout in one layout and a timeout in the other require opposite moves.
* Doing both requires four messages because the underlying bits can vary independently.
* If only regular simulation needs help, either bit suffices. The two slow cases force at least two messages and cannot be distinguished by timing alone.

[The optimizer](../Rati/Bridge/Investment.lean) enumerates 96 combinations of kit, cache and engine retention before filtering. It returns all tied minimum plans within this reduced family. The proofs establish that at least one winner exists, it fits, it achieves the target payoff, and no permitted arbitrary encoder and decoder can beat its bill.

```sh
lake build examples/Investment.lean
lake env lean examples/Investment.lean
```

Change `prices`, the workload or slot capacity to explore a different economy. Each printed row gives the counts of regular and fresh matches, followed by the winning live methods, setup price and total bill.
