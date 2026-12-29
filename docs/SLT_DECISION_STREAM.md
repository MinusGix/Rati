# Learning a prior from a noisy stream of decisions

A learner observes binary demonstrations in the [discount probe](SLT_VANISHING.md).
What can we infer about the learner by watching its decisions? Under
a fixed schedule of queries, **one reported bit per step** identifies
the distribution of reward magnitudes even if an adversary changes
a fraction of the bits with upper rate strictly below $1/2$.
At $1/2$ every pair of priors can have a common corrupted transcript.

The result is asymptotic. It uses countably many histories at known
signals, access to the learner's choice before training, and a schedule
with very long blocks. It gives no finite horizon for distinguishing
two nearby laws.

## The experiment

* The learner has a probability prior on $[-1,1]$ and uses the model
  $xy$ with reward $x$ and an independent uniform amplitude $y$
  shared across all actions in a history. At price $p$ it deploys if
  the posterior mean of $x^2$ is strictly below $p$. Ties go to safety.
* For every rational signal $q\in(0,1)$ there is a row of demonstrations.
  The row follows a bounded predictable plan. All rows use the same
  reward prior. The result applies on histories with diverging squared
  probe strength in each row. The rows may be dependent.
* A [query](../RatiSLT/QueryTable.lean) gives a rational signal $q$,
  a rational price $p\in(0,1)$, and a flag. At step $n$ ask about the
  first $n$ actions of row $q$, or the empty record if the flag is set.
  Record one decision. The schedule is fixed before seeing any answers.
  The clock counts queries, with the demonstration histories available
  separately.
* Only the **reported choices** can be altered. For original stream $X$
  and received stream $Z$, [`Fits Z X e`](../Rati/Learning/BinaryReports.lean)
  means that for every $\epsilon>e$, all sufficiently long prefixes of
  length $n$ contain at most $\epsilon n$ errors. Their locations may
  depend on the entire original stream.

[`power_decoding`](../RatiSLTExamples/DecisionStream.lean) proves the
result for $d_i(q)=(i+1)^{-\alpha(q)}$ with $0\le\alpha(q)\le1/2$.
`critical_decoding` instantiates it on an explicit countable product of
independent action streams with every exponent $1/2$. Both hold almost
surely on one event for **all** normalized priors and allowed errors.

## Why decisions suffice

If two [conditional positive magnitude laws](SLT_COST_IDENTIFICATION.md)
differ, there is a [rectangle of signals and prices](../RatiSLT/DecisionGap.lean)
on which the two learners eventually give opposite decisions.
In one orientation, for all $q\in(a,b)$ the upper limiting cost of the
first learner is below $c$ and the lower limiting cost of the second
is above $d$, with $c<d$. [Every price](../RatiSLT/EventualPrices.lean)
in $(c,d)$ works. The eventual time can depend on the history and signal.

Even recording one [recurrent choice](../RatiSLT/RecurrentDecisions.lean)
at each point of a dense set of rational signal-price pairs is enough
to identify the conditional law. If both choices recur, either may be
reported. [`dense_answers_iff`](../RatiSLT/DecisionQueries.lean) allows
the two experiments to have unrelated plans and records.

The initial comparisons determine $\mathbb E_\mu[x^2]$. This equals
the probability of a nonzero reward times the second moment conditional
on nonzero reward. It therefore [determines the missing mass](../RatiSLT/MagnitudeMoment.lean),
including the degenerate case where all rewards vanish.
Equal magnitude laws give [exactly equal costs](../RatiSLT/InitialCost.lean)
on every common finite record, since the integrated likelihood is
even in the reward. The signs remain unidentifiable.
Adding [immediate reward comparisons](SLT_SIGNED_RECOVERY.md) recovers
the full signed prior at the same sharp error threshold.

## The schedule and its sharp error threshold

Enumerate all queries by a surjection $z$ from the natural numbers.
[Block $m$](../Rati/Learning/QuerySchedule.lean) covers positions
$(m+1)!\le n<(m+2)!$ and repeats $z(k)$, where
$(k,j)=\operatorname{unpair}(m)$ is Lean's natural-number pairing
inverse. Position zero uses the first query. Every query recurs in
arbitrarily large blocks. At the end of block $m$, the earlier
positions account for just $1/(m+2)$ of the prefix.

For distinct magnitude laws, at least one query eventually gives
opposite answers. At the ends of its late blocks, the fraction of
different bits [approaches one](../Rati/Learning/RepeatedQueries.lean).
A common transcript with error rates $e_1,e_2$ requires $e_1+e_2\ge1$.
This argument even allows different qualifying histories. For any
two streams, alternating their bits produces a transcript with
upper error rate at most $1/2$ relative to each. On common histories,
[`common_transcript_iff`](../RatiSLT/Transcripts.lean) gives the exact
criterion at every nonnegative error rate.

## Reading the bits

At the end of a block take a [majority vote](../Rati/Learning/QueryMajority.lean)
over the **entire prefix**, counting a tie as false. For a query that
eventually settles, these votes eventually give its true answer
whenever $e<1/2$. For an oscillating query no settling is required.

Call a price accepted for a query if affirmative votes recur along
the blocks for some index encoding it. [Take two price cuts](../RatiSLT/PriceRecovery.lean),
including $1$ as a fallback in each infimum.

1. The infimum of accepted initial prices gives the initial second moment.
2. For $0<r<1$, take the infimum of prices accepted on trained rows
   at rational signals $q>r$. This gives the upper limiting cost at $r$.

The second cut uses ordering and right continuity. A price below the
upper cost at $r$ is eventually rejected on every row to the right.
A price above it is eventually accepted on some such row.
[`matchesPrices_iff`](../RatiSLT/DecodedPrior.lean) proves that matching
the decoded initial cost and the rational upper costs is equivalent to
having the original magnitude law.

Each vote is finite. Recurrence and the infima use the infinite stream.
The factorial growth gives a simple worst-case guarantee and makes
the construction expensive even for small query indices.

Run `lake build RatiSLTExamples.DecisionStream` to check the proofs.
