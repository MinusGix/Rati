# Markets in General, Exploitation and Caution

Many constructions here let predictors bet against each other: logical inductors, multiplicative weights, Bayesian mixtures, defensive forecasting, and lately the trackers that follow changing values. This note collects what they share, what it protects against, and what it does not.

Theorem names refer to `Rati/Market/`. Questions are marked as such.

## 1. One idea

A market **clears** if no round creates wealth: whatever happens, the gains of some traders are paid by the losses of others (`Basic.lean`, `Clears`). This is the only demand on the prices. It does not matter what is traded or how the prices are found.

- Nobody then ever holds more than all held at the start (`Clears.wealth_le`), so nobody beats the prices by more than the inverse of its share (`Clears.growth_le`). With a small tax that is handed out again, this holds from every moment on (`Clears.growth_from_le`).
- To show that prices have some good property, find a trader who would get rich if they did not have it, and give this trader a share. The property then holds up to the logarithm of the share.

There are two ways to make prices clear.

| Way | Examples | Theorem |
|---|---|---|
| Take the average, weighted by wealth | Bayes' rule, multiplicative weights, trackers, `Values/BayesianTeam.lean` | `weighing_clears`, `trackerRun_wealth` |
| Search for a price at which demand cannot win | logical induction, defensive forecasting | `exists_clearing_price`, `isLogicalInductorStream_of_clears` |

## 2. Averages can hide something very bad

A forecaster that is good on average can be wrong again and again in one place, and somebody who knows the place can use it. Three kinds of harm behave differently.

| Harm | Protection | Theorem |
|---|---|---|
| It repeats in an area we watch | Cheap: a logarithm of the area's share. The bound depends on the size of this area only | `guarded_profit_le`, `exists_unbiased_everywhere` |
| It repeats in an area nobody watches | None. For every forecaster there is an exploiter that wins in every round | `unwatched_wins`, `contrarian_wins` |
| Once is too often | None from any record of good forecasts | `first_time` |

For the third kind an agent has to be **cautious**: act only if every hypothesis that has not been refuted approves (`Caution.lean`).

- With probability at least `1 - δ` it then never does anything bad, in any round, including the first (`never_very_bad`).
- This costs only about `log (1 / δ)` rounds of holding back, if the danger shows in what can be seen meanwhile (`price_of_caution`).
- If it does not show, the agent can be held back for ever (`hidden_danger`). So it matters most whether there are safe ways to look.

## 3. What this says about concepts

An area can be watched only if it can be named. When a learner splits a concept (`Values/AsymmetricSharedOntologies.lean`), the parts become areas that can be protected. Before the split, a loss in one part can be hidden by a gain in another, since only the average over the concept is kept.

Naming is cheap and learning is not. Watching `k` parts costs a term `log k`, while learning the values of all of them takes `k` times as many questions (`Values/SplitCost.lean`). The first keeps the errors in a part from adding up in one direction, and the second finds out what the part is worth.

## 4. Questions

1. **Countably many traders.** With shares `2 ^ (- length of description)` the price for an area would be the length of its description, so harm would be prevented in proportion to how simply it can be described. The finite case is proved here. For squared errors `Values/BayesianTeam.lean` has an infinite list of methods that join over time (`everyone_error_le`), and logical induction has the countable case for its own construction.
2. **Who proposes new areas?** An exploiter that starts to win points to an area that is missing from the list. Can a market be built that adds it, with a bound on what is lost before?
3. **Caution inside the prices.** A gap between buying and selling prices could widen where little evidence has been staked. Is acting on the worse price then the same as acting on unrefuted hypotheses?
4. **Exploiters that influence the payoffs.** Here payoffs do not react to prices. `PerformativeOmniprediction.lean` treats such reactions for calibration.
5. **Many claims at once.** The search for a clearing price here is for one payoff at a time.
