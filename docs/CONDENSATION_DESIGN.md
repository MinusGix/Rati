# One archive for an unknown law and an actual observation

A survey records a sequence of readings. A statistician wants to estimate how common each reading is. An auditor later chooses a record uniformly at random and wants to use a particular instrument on **that record**. Keeping the histogram solves the statistician's problem perfectly. Shuffling that histogram can give the auditor a reading from a different record.

Can the same shared archive serve both users, keep two private reports lossless, and still approach the storage price of a designer who knows the law?

**Yes.** Fix the possible letters, the two report functions, a finite reference instrument $K$, a tolerated loss $t\ge 0$ and a length $n\ge 1$. Pick a deterministic encoder and both readers now. The law, its support, any hidden refinements and the auditor's decision problem can all come later.

## What the users get

Let $Z$ be a visible letter in an alphabet of size $N$. A hidden state can produce $Z$ by any map. The word consists of independent draws from an unknown common law $P$. The instrument $K$ assigns to each $Z$ a distribution on $d$ outputs. Each of the two reports is a function of $Z$.

| User | Available information | Guarantee |
| --- | --- | --- |
| Each original reader | Shared file and that reader's private file | Exact recovery of their actual report word |
| Statistician | Shared file alone | A fixed randomized rule produces a sample with exactly the original iid law, for every law |
| Auditor | Shared file and the independent uniform index $I$ | A fixed randomized rule simulates $K$ within total variation $t$ in each row, conditional on the actual state at $I$ |
| Later decision maker | The auditor's observation | At most $t$ loss of optimal expected reward against $K$ for every prior and every finite task with rewards in $[0,1]$ |

At $t=0$ the simulated channel **equals** the reference channel. The auditor's guarantee averages over the sampled index. An adversarial choice of index, several simultaneous queries, or a limit on what else the file reveals would require further arguments. Either reader of the public file may use fresh randomness. The storage map itself is a function.

[`universal_experiment`](../Rati/Condensation/UniversalExperiment.lean) puts the two public readers and the storage bound in one theorem. [`DesignTable.exact_read`](../Rati/Condensation/UniversalExperiment.lean) and the [Lean example](../examples/Condensation.lean) give the zero-tolerance statement with the **same** rule across laws. The choice of $K,t$ precedes storage.

## The cost of doing both jobs

Let $m_K(P,t)$ denote the [least one-draw price](CONDENSATION_MINIMAX.md#fix-the-tolerated-loss-instead) at which some auxiliary can simulate $K$ within $t$. The three bills charge a common file, each coalition's private information, and subtract the entropy of the reports that coalition originally had. Let $V_n$ be the largest total excess, in nats. Then

$$
0\le V_n-nm_K(P,t)\le
2\sqrt{nN}+N-1+B_{N,d}(n).
$$

With $b=Nd+2$, the encoding fee is

$$
B_{N,d}(n)=(Nb+N)\log(n+1)+1+\log\log(1+b^n)+\log(3+Nd).
$$

The bound is uniform even if the law changes with the length. It assumes no lower bound on the nonzero probabilities. The [lower bound](../Rati/Condensation/CoalitionWords.lean) already applies to randomized codes with arbitrary lossless private files subject to the decision guarantee alone. Thus the exact statistical reuse requirement and ignorance of the law add **zero limiting price per draw**. This is an existence theorem for entropy costs. It gives no efficient search procedure for the tables.

The quantifiers give another reading. Suppose a designer knowing $P$ can afford a different code for every bounded decision, with different lengths and vanishing slack. The [minimax result](CONDENSATION_MINIMAX.md) says that their limiting budget must cover $m_K(P,t)$. One table chosen before $P$ and before the task meets that budget up to the displayed fee and fitting error. Its price may vary with $P$.

## How to get one reader across all laws

1. **Remove redundant state names.** When several states have identical reports and identical target rows, average any candidate channel over them. Conversely, repeating one row has zero extra information cost. [`region_repeated`](../Rati/Condensation/RepeatedStates.lean) proves this for the full price and tolerance region. It gives a [well-defined price](../Rati/Condensation/DesignPrice.lean) at distributions with missing letters.
2. **Design on each histogram.** All arrangements of a given histogram are equally likely. Under this conditional distribution the average letter law is the empirical distribution $\widehat P$. [`dependent_design`](../Rati/Condensation/DependentDesign.lean) realizes its one-letter experiment by a deterministic file and a reader. The [cost comparison](../Rati/Condensation/ClassDesign.lean) keeps the common and private costs together before subtracting the original report entropies.
3. **Store a representative.** A public cell consists of words in one histogram with one file value. Name it by any word in that cell. The [resulting map](../Rati/Condensation/DesignTable.lean) satisfies $f(f(w))=f(w)$ and preserves the counts. The reader can infer which table to use. Combining classes adds [one copy of the histogram entropy](../Rati/Condensation/HistogramMixture.lean). The original word entropies cover the expected empirical report entropies by [concavity](../Rati/Condensation/ReportEntropy.lean).
4. **Mix the tests.** Score an output with any loss whose expected value is nonpositive throughout the allowed ball about each target row. A [linear test theorem](../Rati/Learning/SimulationTests.lean) recovers the row bounds by testing one state and one event at a time. The inequalities add across classes even when a letter is absent from some of them. [Conditional averaging](../Rati/Condensation/QueryProjection.lean) carries the guarantee back to finer hidden states.

## Where the square root enters

[`DesignTable.estimate`](../Rati/Condensation/DesignEstimate.lean) bounds the actual cost by the expected empirical optimum $n\,\mathbb E m_K(\widehat P,t)$ plus $B_{N,d}(n)$. The difference between that benchmark and the known-law optimum can be studied separately.

Take an optimal auxiliary $Q$ for $P$. Use its conditional channel at a new law $R$ supported inside the support of $P$. For each of the three bills there is a [fixed score](../Rati/Condensation/BudgetTransport.lean) $c(z)+s_i(z)$ whose mean at $P$ equals the original bill. Here $c$ charges the common information. Each $s_i$ uses the conditional log losses of the coalition's reports and subtracts the surprise of its original report. The same transported design keeps the requested simulation, and

$$
m_K(R,t)\le\mathbb E_R c+\max_i \mathbb E_R s_i+D(R\Vert P).
$$

The common term averages exactly. The relative entropy remainder costs at most $N-1$ in expectation after multiplication by $n$. The three residual scores have absolute values at most $-\log P(z)$, $-\log P(z)$ and $-2\log P(z)$ respectively. Bounding the positive deviations of their sums gives $2\sqrt{nN}$ in total. See [the envelope](../Rati/Condensation/DesignEnvelope.lean) and [the empirical bound](../Rati/Condensation/EmpiricalDesign.lean).

[Agreed weights for the three bills](CONDENSATION_WEIGHTS.md) give a uniform logarithmic allowance $B_{N,d}(n)$ even with an instrument. The fit of the weighted price is free once the original report entropies are credited at the end.

The square root bounds the effect of switching which bill is largest. [A sharp test for the fitted price](CONDENSATION_CRITERION.md) identifies when its bias actually has this order. Even then the storage penalty can be zero. In the [unconstrained archive problem](CONDENSATION_ADAPTATION.md) a special property of its optimal experiments aligns the three first-order terms, giving a logarithmic bound at every fixed source and [uniform $o(\sqrt n)$ overhead](CONDENSATION_UNIFORM.md). An arbitrary reference can prevent those adjustments.
