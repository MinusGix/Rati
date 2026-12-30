# Singular learning theory in Rati

Suppose a coin always lands heads. A learner models the probability of heads as
$\exp(-(xy)^2)$. Either parameter can explain the data perfectly by being zero.
The excess loss is $x^2y^2$, and the area of the nearly perfect fits in
$[-1,1]^2$ scales as $\sqrt{\varepsilon}\,|\log \varepsilon|$.
The learning coefficient is $1/2$ and the multiplicity is $2$.

The [product coin](../RatiSLTExamples/ProductCoin.lean) proves this for any positive
number of factors. The coefficient stays $1/2$ and the multiplicity counts the
factors. The result holds for every fixed positive batch size. It uses sublevel
volumes directly. The coin assigns zero probability to tails at a perfect fit,
so the example makes no claim about the hypotheses of the general free energy theorem.

[Logical induction and search work](LOGICAL_SLT.md) gives two operational
interpretations of reciprocal evidence. It is the maximal surviving capital
at posterior-predictive prices and the optimal expected draw budget for a
likelihood test. The same analysis prices [reusable concepts](LOGICAL_SLT.md#which-concepts-pay-for-themselves)
and identifies a sharp distinction between live and settled gains.

## Which experiments help a decision?

[Decision-relevant SLT](SLT_DECISIONS.md) measures sublevel volumes under
the prior and under the prior weighted by a cost. The exponent differences
give a posterior cost rate, including for noisy IID observations.
[Moments across datasets](SLT_EMPIRICAL_MOMENTS.md) give sharp rates for
posterior losses and identify when the same argument controls mean costs.
[Forecast mixtures](SLT_CENTRAL.md) give an exact test for the unit
central condition and a temperature range for sharp arithmetic rates.
[An atom at the truth](SLT_SPIKE.md) gives an exact logarithmic
correction to the ordinary posterior mean at the temperature boundary.
[The averaged posterior cutoff](SLT_CUTOFF.md) locates the alternatives
that contribute to this mean and gives the leading constant.
[Moving prior atoms](SLT_MOVING_ATOM.md) replace the fixed threshold
by one determined by the atom mass relative to the concentration volume.
[Discount mismatch](SLT_IRRATIONALITY.md) applies it to reward inference.
Two probes can have identical evidence for every sample and lead to
different actions with high probability.
[Vanishing mismatch](SLT_VANISHING.md) asks how much information remains
as the demonstrator approaches the correct discount.
[Nonlinear responses](SLT_RESPONSE.md) separate the unknown reward
and mismatch amplitude. The first two derivatives have different
learnability thresholds, even on one adaptive action history.
[Continuous priors](SLT_CONTINUOUS_PRIORS.md) characterize which
posterior distributions concentrate, including when the action
history decides which derivatives are visible.
[Reward precision](SLT_PRECISION.md) shows when the posterior keeps
a density and every shrinking reward report loses coverage.
[Decision value](SLT_RESIDUAL_VALUE.md) shows how a finite action
history can outperform knowing every exactly learnable quantity.
[Population identification](SLT_POPULATION.md) determines the mixing
law from finite record probabilities, including at fast decay.
[Independent panels](SLT_PANELS.md) give sharp requirements on the
number of people and actions needed to estimate a feature distribution.
[One bit per person](SLT_ONE_BIT.md) separates a common question
for the mean from a growing list for the distribution. [Noisy links](SLT_LINKS.md)
show why missing answers can be more useful than incorrect ones.
[Population means](SLT_PANEL_MEANS.md) characterize when a table of
scores suffices and why even mean reward can require long records.
[Fresh panels](SLT_BATCH_MOMENTS.md) give the sharp thresholds to
estimate each population moment as every action becomes less informative.
[Pooling before transmission](SLT_BATCH_BITS.md) can recover a whole law
where even adaptive individual questions reveal only constants consistently.
[Two actions per person](SLT_POPULATION_LISTS.md) can distinguish every
fixed pair while leaving even the third moment unlearnable.
[One known price takes one tailored question](SLT_PRICE_QUESTIONS.md).
Two different prices require two questions on a fresh panel.
Those two suffice for every fixed positive price.

[Keeping one bit from each person](SLT_RETAINED_BITS.md) can match all local
feedback, even with noisy links. With two actions, four of the sixteen
fixed questions suffice to attain the general threshold.
[Keeping old panels](SLT_RETAINED_PANELS.md) can make the entire law
learnable with just two actions from each new person.
[Finite-sample precision](SLT_PANEL_RATES.md) follows within a factor
of four from comparing two populations, even for irregular schedules.
[Moment rates](SLT_MOMENT_RATES.md) give the exact orders of error
for power-law mismatch and polynomial growth in the number of people.
[Two individually learnable priors](SLT_POOLED_PRIOR.md) can have a
mixture whose posterior retains a positive decision error forever.
[Choosing an action](SLT_ACTIONS.md) requires agreement on payoff
differences between essential actions for expected utility.
[Worst prior regret](SLT_MENU_RATES.md) is of the same order as the
largest estimation error for these differences in a fixed menu.
[Polynomial payoffs](SLT_POLYNOMIAL_RATES.md) give an explicit formula
in the coefficients, including for changing menus with stable winners.
[A small cost asymmetry](SLT_PREDICTION.md) can double the required
record length and halve the critical decay exponent.
[Moving costs](SLT_MOVING_COST.md) reveal when the effect of this
asymmetry overtakes sampling noise.
[Finite prediction bounds](SLT_PREDICTION_RATES.md) separate the
uncertainties of the first two moments for arbitrary panel designs.
[Spending two actions](SLT_EQUAL_ACTIONS.md) on one person or two
can change the regret rate even as prices approach equality.
[Two-action regret](SLT_BINARY_RATES.md) is controlled by the
stakes of close populations favoring opposite decisions.
[Equal and opposite stakes](SLT_BALANCED_MARGIN.md) give sharp
universal constants, with a single bit attaining the lower bound.
[Relative regret](SLT_RELATIVE.md) shows when learning removes
nearly all the original risk as prices change.
[Arbitrary positive prices](SLT_UNIFORM_PRICES.md) give a sharp test
for how fast a wrong prediction can grow more expensive.
[The fraction of risk saved](SLT_VALUE_LIMITS.md) distinguishes partial
learning from losing all relative value at extreme prices.
[Learning under every fixed prior](SLT_ENDPOINT_TEST.md) at a growing
price depends only on alternatives close to a single state.
[A cube-root price](SLT_FIXED_PRICE_PRIORS.md) lets every fixed prior
learn while the worst prior loses all relative value.
[One rule for every fixed prior](SLT_COMMON_RULE.md) has a stricter
price threshold than allowing a separate rule for each prior.
[The posterior under endpoint data](SLT_ENDPOINT_POSTERIOR.md) determines
the limiting regret of a particular prior.
[Cost-weighted volume](SLT_WEIGHTED_PRICE.md) gives sharp price thresholds
when the experiment can separate alternatives at a common scale.
[For retained sign records](SLT_PREDICTION_VOLUME.md), that scale depends
on the sum of squared mismatches over all signs.
[Priors with identical distributions of the mean](SLT_EQUAL_MEAN_PRIORS.md)
can give opposite limits for the value of the very same records.
[Using one rule across two priors](SLT_RISK_BUDGET.md) can force
unbounded regret even when a prior-specific rule has bounded regret.
[Posterior distributions can merge](SLT_POSTERIOR_MERGING.md) while
the Bayes factor tends to one and the optimal actions disagree.
[Arbitrarily close equivalent priors](SLT_EQUIVALENT_PRIORS.md) can lead to
agreement on almost all records while switching rules costs unbounded regret.
[A prescribed miss probability](SLT_CONFIDENCE.md) changes the effective
exposure and can make knowing the prior unnecessary at the price boundary.
[Optimizing regret without a miss constraint](SLT_REGRET_CORRECTION.md)
gives a logarithmic correction and, near the critical price, an iterated logarithm.
[A shrinking point mass](SLT_MOVING_SWITCH.md) can still impose the full
logarithmic penalty on a decision with a moving threshold.
[One KL divergence at the switch](SLT_SWITCH_INFORMATION.md) determines
the regret rate even through the transition between regimes.
[Information in a whole record](SLT_RECORD_INFORMATION.md) gives a closed
formula and a sharp criterion for using four times exposure.
[A common score for nearby populations](SLT_COUPLED_LIKELIHOOD.md)
controls the random log likelihood under changing sampling laws.
[A finite interval for Bayes risk](SLT_FINITE_PROFILE.md) separates
the effects of score variance and displacement of the decision cutoff.
[The exact Fisher profile](SLT_FISHER_PROFILE.md) gives the leading
constant and the frequency of the high action for a moving prior and price.
[The width of the price transition](SLT_TRANSITION_WIDTH.md) explains
when a prior atom costs one logarithm, part of one, or a bounded factor.
[The exact constant](SLT_TRANSITION_CONSTANT.md) combines price and
prior displacement and gives a vanishing atom with any limiting cost factor.
[False alarms and prior mismatch](SLT_ALARM_FRONTIER.md) give a sharp
tradeoff for every randomized learner and compare two learners on a common law.
[The protection from the uniform prior](SLT_PROTECTION_FLOOR.md) gives the
exact log false-alarm probability, including when the atom disappears.
[Agreement in relative entropy](SLT_PRIOR_KL.md) controls entire posterior
distributions while the regret ratio can diverge at any prescribed log rate.
[An interval of prior weights](SLT_INTERVAL_DECISION.md) has an exact
finite minimax solution and a single posterior achieving the sharp limiting ratio.
[KL uncertainty about a rare population](SLT_KL_RADIUS.md) gives different
sharp ratios depending on which prior comes first in the divergence.
[Grouping equally many signs by person](SLT_GROUPING_GAIN.md) can improve
regret by one full logarithm, the sharp bound at fixed prior.
[Where the posterior switches actions](SLT_EFFECTIVE_SWITCH.md) gives
the limiting regret curve and the leading coefficient above threshold.
[Worst conditional regret](SLT_SEGMENT_MAXIMUM.md) tells when one
posterior rule learns uniformly over the entire contamination family.
[No fixed population witnesses the worst loss](SLT_WORST_POPULATION.md)
locates the moving populations and calculates their limiting regret.
[The price of learning every population](SLT_REGRET_FRONTIER.md)
gives the best average exponent at each worst-regret budget.
[One prior rule for changing prices](SLT_ADAPTIVE_PRIOR.md)
attains every feasible average exponent under uniform success.
[Matching each prior's Bayes rate](SLT_SHARED_RATES.md) may be possible
on every finite prefix and impossible on the whole list.
[Identical quadratic budgets](SLT_EQUAL_BUDGET.md) can give
arbitrarily different rates of learning the same decision.
[Matching the number of people too](SLT_MATCHED_PANELS.md) leaves
an arbitrary gap when budgets agree after every two panels.
[Choosing one question before seeing the menu](SLT_TABLE_DECISIONS.md) can
prepare us for both sign prediction and a choice with many tied optimizers.
[One question for everyone](SLT_COMMON_QUESTION.md) forces the target
to depend on one population average. [A two-action example](SLT_GATE.md)
prices the precision of private coins and shows when two questions are necessary.
[Counting the questions](SLT_DIMENSION.md) works for any continuous decision.
Summing ten moments costs one question. Squaring each before adding costs ten.
[One follow-up](SLT_FOLLOWUP.md) cuts the questions used for mean absolute
deviation from a growing list to two. The list of possible follow-ups must grow.
[One adaptive history](SLT_ANYTIME.md) gives a pathwise criterion and
a whole interval of safe prices on which two learners disagree.
[Repeated decisions](SLT_SWITCHING.md) gives exact switching thresholds
and the full curve of joint limiting costs on that history.
[Decision frequencies](SLT_FREQUENCY.md) give the long-run fraction of
deployments and disagreements when each doubling of information gets
equal weight.
[Gaussian score frequencies](SLT_FISHER.md) extend this averaging
rule to every true signal under adaptive probes using Fisher information.
[Posterior ranks](SLT_POSTERIOR_RANKS.md) turn a pathwise Gaussian
approximation into repeated coverage for every interior signal.
[Ordinary counts](SLT_SIGNAL_COUNTS.md) give every subsequential
coverage fraction at critical decay and classify the limiting deployment
curves across prices and prior odds.
[Four weighting rules](SLT_FISHER_RUNS.md) show how the same posterior
can give stable coverage in logarithmic Fisher time and every limiting
coverage fraction under three other sampling rules.
[Power schedules](SLT_POWER_CURVES.md) permit any monotone limiting
deployment curve below the critical exponent. At the critical exponent
only a single cutoff is possible.
The [largest error across prices](SLT_POWER_CURVES.md#what-does-the-current-posterior-tell-us-about-past-decisions)
then tracks the current rank and has no limit point below one half.
[Empirical report distributions](SLT_REPORT_LAWS.md) characterize which
histories can coexist with a given current posterior.
[Long runs](SLT_RUNS.md) give every subsequential frequency between
zero and one under information weighting, and under ordinary counts
for decreasing mismatch magnitudes.
[Matching prices](SLT_ALIGNMENT.md) let two learners agree on almost
all incoming information while their deployment shares oscillate.
At [critical decay](SLT_CRITICAL_PRICES.md), even matched prices
can disagree on nearly every decision by ordinary count.
[Reciprocal prices](SLT_RECIPROCAL.md) restore agreement by count
at every positive cutoff and tolerate errors below the square-root scale.
[Local path support](SLT_LOCAL_SUPPORT.md) describes the score after
it returns to a decision threshold, down to individual raw score units.
[Matching the slopes](SLT_TANGENT.md) determines exactly when two
price shifts of this size preserve agreement by count.
[Joint deployment curves](SLT_CURVES.md) classify all shares the
two learners can attain on one subsequence across every shift.
[At zero](SLT_ORIGIN.md) a fourth-power estimate explains the failure
of reciprocal calibration and gives a corrected price.
[Signed transfer decisions](SLT_SIGNED.md) relate the two deployment
curves to the immediate action a learner prefers under a tilted prior.
[Balanced priors](SLT_IMBALANCE.md) can give opposite strict action
preferences with identical evidence and identical reward magnitudes.
[General reward priors](SLT_REWARD_SUPPORT.md) separate direct recovery
at a support point from latent recovery by an infinite inverse moment.
[A boundary atom](SLT_REWARD_EDGE.md) can keep both the deployment
decision and the preferred action switching at a nonzero signal.
[The exact criterion for all finite priors](SLT_COST_LIMITS.md) includes
misspecified rewards. An arbitrarily small change to a diffuse prior can
prescribe any countable set of exceptional signal magnitudes in $(0,1)$.
[A diffuse prior near the uniform law](SLT_ENDPOINTS.md) can keep
immediate choices reversing while the squared reward settles.
Every mixture of the two extreme rewards is a possible posterior limit.
[Decision frequencies at the outer radius](SLT_ENDPOINT_FREQUENCIES.md)
can oscillate even under logarithmic Fisher weights. A mixed
acceptance share at a single price identifies the limiting posterior
mixture along those observation times.
[The positive share in prior tails](SLT_TAIL_BALANCE.md) bounds
all limiting mixtures and can force convergence under a drifting
signal. [Single-action updates](SLT_TRACKING.md) vanish on every
history, including adversarial records.
[Arbitrarily small deterministic drift](SLT_DRIFT.md) realizes
the full interval permitted by the prior. A single test with fair
actions suffices to check the probing rule.
[Identification from action histories](SLT_IDENTIFICATION.md) locates
the histories on which two signals remain possible and gives the
limiting Bayes error for every prior on the pair.
[The cost of silence](SLT_DISCLOSURE.md) measures how much decision
value survives on histories that never identify the signal. A late
stop can leave half the histories inconclusive while the decision
value approaches that of perfect information.
[The value of waiting](SLT_INFORMATION.md) bounds the benefit of
every future observation using remaining information. A finite
reward example learns the sign while retaining the entire prior
uncertainty about magnitude.
[Learning an optimal action](SLT_OPTIMAL_ACTIONS.md) depends on which
rewards survive together on a history. A learner can eventually
shortlist two out of three reward gaps correctly even when every
nonconstant fixed label remains uncertain.
At [a fixed price](SLT_CROSSING_PRICES.md), repeated decisions on both
sides at a positive margin are possible at most at one magnitude.
The limiting cost interval determines the deployment share there.
[Recovering the reward prior](SLT_COST_IDENTIFICATION.md) takes just one
subsequential cost per positive rational signal below one. These costs
determine the conditional distribution of nonzero reward magnitudes.
[One bit per query](SLT_DECISION_STREAM.md) recovers the entire magnitude
law using initial and trained decisions. A fixed schedule tolerates any
upper reporting error rate strictly below one half.
[Immediate reward comparisons](SLT_SIGNED_RECOVERY.md) added to the
same schedule recover the full signed prior at the same error threshold.
[Large excursions](SLT_PEAKS.md) recover one learner’s cost from the
other’s and locate the upper correction to the latent price.
A [series test](SLT_BOUNDARY.md) identifies exactly when both learners
keep choosing safety at corresponding growing normalized prices.
The [iterated logarithm corrections](SLT_ITERATED.md) determine
the switching thresholds at every fixed finite depth.
[Small interventions](SLT_INTERVENTIONS.md) show how reversing a known
discount adjustment can separate an unknown reward from a shared bias.
[Unequal adjustments](SLT_RARE_RECORDS.md) give an experiment where a
vanishing fraction of action records accounts for nearly all the mean
posterior cost.
[Getting the speed wrong](SLT_CALIBRATION.md) can drive the learner to
the wrong reward with increasing confidence. A fixed safe price can
reverse two recommendations on the same record.
[An unknown speed](SLT_UNKNOWN_SPEED.md) reduces a fresh batch to the
three reward signs for a broad class of decision problems.
[At exactly zero reward](SLT_ZERO_SPEED.md), two speed priors with
the same limiting experiment give opposite decisions on the same data.
[Keeping a history](SLT_HISTORY_SPEED.md) recovers the reward at every
speed through the critical exponent using two integer counts.
[Knowing a range of speeds](SLT_SPEED_BANDS.md) gives different minimax
rates for estimating reward, deciding its sign and pricing safety.
[Prior mass above that exponent](SLT_HISTORY_BOUNDARY.md) changes
which explanation of a fair history receives the posterior mass.
[Two terms in free energy](SLT_HISTORY_EVIDENCE.md) explain how a learner
can recover the reward while becoming confident in the wrong speed.
[Model selection and decisions](SLT_MODEL_CHOICE.md) shows when a model
with vanishing posterior probability still changes the recommendation.
[With a null model](SLT_NULL_CHOICE.md), the effect of adding a latent
model has different thresholds on typical records and in mean cost.
[A single score](SLT_RECORDS.md) approximates posterior cost uniformly
in both model weights, even when the learner selects them from the data.
[The probability of a reversal](SLT_DISAGREEMENT.md) identifies the latent
weight scale and determines which safety price maximizes disagreement.
[Averaging relative changes](SLT_AVERAGES.md) identifies a different
scale of prior odds from the relative change in average costs.
[The next term in latent risk](SLT_LATENT_PRICE.md) gives the Euler constant
in the mean and [certifies the majority](SLT_LATENT_PRICE.md#certified-majorities)
of records below the mean and the leading price.
[Recovering both prior weights](SLT_PRIOR_RECOVERY.md) uses those two
averages to measure the influence of a vanishing prior atom.
[Opposite limits](SLT_MOVING_ODDS.md) characterizes when the two
averages tend to one and zero, with a uniform formula for moving odds.
[Records carrying the mean](SLT_RECORD_SHARES.md) gives observable
score thresholds and a general simulation rule for cost-weighted data.
[Record selection](SLT_RECORD_SELECTION.md) gives sharp bounds on
retained risk at a given posterior mass and characterizes equality.
[All three models](SLT_THREE_MODELS.md) give a mean and score distribution
for every positive reward power, even with growing latent prior odds.
[Hidden reward](SLT_HIDDEN_REWARD.md) identifies the odds at which
signal loss misses a prescribed fraction of reward loss.
[One posterior cutoff](SLT_POSTERIOR_CUT.md) minimizes both losses
at any sample size and gives sharp differences between retained shares.
[The remaining decision gap](SLT_ENTROPY.md) has a second prior threshold
and an entropy curve when the leading shares agree.
[The least favorable odds](SLT_SADDLE.md) determine one score cutoff
that maximizes the guaranteed saving without knowing the latent prior.
[A randomized version](SLT_UNKNOWN_ODDS.md) extends this guarantee
to growing latent odds and moving null weights.
[The single-threshold criterion](SLT_ONE_CUT.md) gives the exact
range where a deterministic cutoff suffices, including absolute
and squared loss for equal null and direct weights.
[Rounding on full records](SLT_ROUNDING.md) recovers the same guarantee
without randomization even when no single threshold can work.
[Power crossings](SLT_POWER_CROSSING.md) classify when the same score
orders two reward losses and give an example where their shares cross.
[Adaptive model weights](SLT_ADAPTIVE_ODDS.md) give the exact budget
at which a record-dependent choice can reverse the two averages, including
[one rule for all positive critical scales](SLT_ADAPTIVE_ODDS.md#one-rule-when-the-latent-odds-are-unknown).
[At a nonzero signal](SLT_NONZERO.md), a learner can recover both
the signal and the speed while model selection and averaging still
lead to opposite decisions.
[Sharp posterior rates](SLT_SIGNAL_RATES.md) separate the cost of
estimating speed from the effect of a vanishing signal density on
model probabilities and decisions at a moving price.
[Which decisions can a history settle?](SLT_HISTORY_DECISIONS.md)
classifies pointwise learning from all the actions or just two integers.
[Estimating the speed](SLT_SPEED_RESOLUTION.md) gives the minimax
error and the exact threshold for signals shrinking with the horizon.
[Safe stopping](SLT_STOPPING.md) characterizes irreversible decisions
and shows why a known signal floor can change whether a learner can commit.
[Waiting for a safe sign decision](SLT_WAITING.md) gives the optimal
leading exponent and the exact threshold for finite moments.

## Build and test

Run the following commands at the Rati root with [elan](https://github.com/leanprover/elan)
installed. Lake uses Lean and Mathlib 4.36 for all targets.

```sh
lake exe cache get
lake build RatiSLT RatiSLTExamples
```

| Command | Scope |
| --- | --- |
| `lake build` | Rati's default library |
| `lake test` | Rati's ordinary examples |
| `lake build RatiSLT.Blackwell` | Blackwell comparison and its dependencies |
| `lake build RatiSLTExamples.ProductCoin` | Singular coin example |
| `lake build RatiSLT.IID` | Finite-alphabet sample posterior theorem |
| `lake build RatiSLT.FiniteMoments` | [Posterior moments across datasets](SLT_EMPIRICAL_MOMENTS.md) |
| `lake build RatiSLT.BoundedCosts` | [Central condition and forecast mixtures](SLT_CENTRAL.md) |
| `lake build RatiSLT.SpikeFinite` | [First moments with a prior atom](SLT_SPIKE.md) |
| `lake build RatiSLT.FiniteLeading` | [Exact constants for ordinary IID posteriors](SLT_CUTOFF.md#finite-alphabet-iid-data) |
| `lake build RatiSLT.MovingFinite` | [Averaged posteriors with moving prior odds](SLT_MOVING_ATOM.md) |
| `lake build RatiSLTExamples.AtomicSchedules` | [A zero-reward atom and vanishing mismatch](SLT_SPIKE.md#how-much-history-to-retain) |
| `lake build RatiSLTExamples.NullPrice` | [Model choice with a zero-reward atom](SLT_NULL_CHOICE.md) |
| `lake build RatiSLTExamples.MeanProfile` | [Averaged posterior and exact mean profile](SLT_CUTOFF.md) |
| `lake build RatiSLT.LocalProfile` | [One record and arbitrary model odds](SLT_RECORDS.md) |
| `lake build RatiSLTExamples.RecordProfile` | [Optimal price and reversal probability](SLT_DISAGREEMENT.md) |
| `lake build RatiSLTExamples.EffectCalibration` | [Two ways of averaging a change in risk](SLT_AVERAGES.md) |
| `lake build RatiSLTExamples.LatentCorrection` | [The first random term and price calibration](SLT_LATENT_PRICE.md) |
| `lake build RatiSLTExamples.PriorRecovery` | [Two prior weights from two averages](SLT_PRIOR_RECOVERY.md) |
| `lake build RatiSLTExamples.MovingOdds` | [Opposite limits and the log-log transition](SLT_MOVING_ODDS.md) |
| `lake build RatiSLTExamples.RareRecords` | [Which records carry the mean](SLT_RECORD_SHARES.md) |
| `lake build RatiSLTExamples.RecordSelection` | [Which records to retain](SLT_RECORD_SELECTION.md) |
| `lake build RatiSLTExamples.ThreeModels` | [Reward risk after adding the latent model](SLT_THREE_MODELS.md) |
| `lake build RatiSLTExamples.HiddenReward` | [Signal and reward losses](SLT_HIDDEN_REWARD.md) |
| `lake build RatiSLTExamples.ThreeReports` | [One cutoff and three distances](SLT_POSTERIOR_CUT.md) |
| `lake build RatiSLTExamples.PowerCrossing` | [Ordering two reward losses](SLT_POWER_CROSSING.md) |
| `lake build RatiSLTExamples.Entropy` | [The gap after the leading shares agree](SLT_ENTROPY.md) |
| `lake build RatiSLTExamples.LeastFavorable` | [A cutoff for unknown odds](SLT_SADDLE.md) |
| `lake build RatiSLTExamples.UnknownOdds` | [A sharp guarantee for growing odds](SLT_UNKNOWN_ODDS.md) |
| `lake build RatiSLTExamples.OneCut` | [When one score threshold suffices](SLT_ONE_CUT.md) |
| `lake build RatiSLTExamples.Deterministic` | [A deterministic rule beyond one cutoff](SLT_ROUNDING.md) |
| `lake build RatiSLTExamples.AdaptiveAverages` | [Selection and the optimal score cutoff](SLT_ADAPTIVE_ODDS.md) |
| `lake build RatiSLTExamples.UniversalReversal` | [Least common budget and harmonic mean](SLT_ADAPTIVE_ODDS.md#one-rule-when-the-latent-odds-are-unknown) |
| `lake build RatiSLTExamples.EmpiricalProbes` | Noisy probes and decisions |
| `lake build RatiSLTExamples.WeakLimits` | Vanishing mismatch, thresholds and prior limits |
| `lake build RatiSLTExamples.Critical` | Gaussian posterior limit in the critical batch |
| `lake build RatiSLTExamples.RetainedHistory` | Almost sure threshold along a retained history |
| `lake build RatiSLT.ProbeRisk` | Prior-free estimation bounds and threshold |
| `lake build RatiSLTExamples.PriorDecisions` | Prior sensitivity and opposite decisions |
| `lake build RatiSLTExamples.RewardSupport` | [Support, inverse moments and residual cost](SLT_REWARD_SUPPORT.md) |
| `lake build RatiSLTExamples.FeedbackRates` | [Finite information and learning under feedback](SLT_FINITE_HISTORY.md) |
| `lake build RatiSLTExamples.PosteriorRanks` | [Repeated coverage at the critical decay rate](SLT_POSTERIOR_RANKS.md) |
| `lake build RatiSLTExamples.EdgeDecisions` | [A reward decision that keeps switching](SLT_REWARD_EDGE.md) |
| `lake build RatiSLTExamples.UnstablePriors` | [All finite priors and prescribed exceptional signals](SLT_COST_LIMITS.md) |
| `lake build RatiSLTExamples.EndpointChoices` | [All endpoint mixtures with a diffuse prior](SLT_ENDPOINTS.md) |
| `lake build RatiSLTExamples.DriftingReward` | [Stability under drift and the sharp power threshold](SLT_DRIFT.md) |
| `lake build RatiSLTExamples.PartialLearning` | [Identification, stopping and the cost of a wrong decision](SLT_IDENTIFICATION.md) |
| `lake build RatiSLTExamples.DelayedPower` | [The exact decision cost of erasing inconclusive histories](SLT_DISCLOSURE.md) |
| `lake build RatiSLTExamples.FiniteReward` | [Information, posterior changes and finite reward decisions](SLT_INFORMATION.md) |
| `lake build RatiSLTExamples.ExclusionMDP` | [Optimal actions, precision and lists under vanishing mismatch](SLT_OPTIMAL_ACTIONS.md) |
| `lake build RatiSLTExamples.CurvedReward` | [Nonlinear responses and the quarter-power reward threshold](SLT_RESPONSE.md) |
| `lake build RatiSLTExamples.DiffuseReward` | [Posterior concentration for continuous and correlated priors](SLT_CONTINUOUS_PRIORS.md) |
| `lake build RatiSLTExamples.RewardPrecision` | [Residual posterior uncertainty and shrinking reports](SLT_PRECISION.md) |
| `lake build RatiSLTExamples.RewardValue` | [Prediction gains beyond the exactly learnable product](SLT_RESIDUAL_VALUE.md) |
| `lake build RatiSLTExamples.PopulationValue` | [Population identification and nonmonotone tasks](SLT_POPULATION.md) |
| `lake build RatiSLTExamples.RewardSurvey` | [How many different questions?](SLT_ONE_BIT.md) |
| `lake build RatiSLTExamples.RewardReliability` | [When erasures permit learning and flips do not](SLT_LINKS.md) |
| `lake build RatiSLTExamples.RewardPanel` | [Uniform recovery from panels of demonstrators](SLT_PANELS.md) |
| `lake build RatiSLTExamples.TwoRewards` | [Scoring records for mean reward](SLT_PANEL_MEANS.md) |
| `lake build RatiSLT.CommonDecisions RatiSLT.BatchCommon` | [Exactly which decisions one common question can learn](SLT_COMMON_QUESTION.md) |
| `lake build RatiSLTExamples.QuestionCount` | [The minimum number of preassigned questions](SLT_DIMENSION.md) |
| `lake build RatiSLT.HistoryPrepared RatiSLTExamples.AdaptiveDeviation` | [What one follow-up buys and when feedback cannot save questions](SLT_FOLLOWUP.md) |
| `lake build RatiSLTExamples.TwoActionGate` | [Dense lists, a sharp private coin budget and two questions for variance](SLT_GATE.md) |
| `lake build RatiSLTExamples.PanelPooling` | [When one bit matches a whole record and when pooling helps](SLT_BATCH_BITS.md) |
| `lake build RatiSLTExamples.RetainedGate RatiSLTExamples.RetainedPowers` | [One bit per person, kept over time](SLT_RETAINED_BITS.md) |
| `lake build RatiSLTExamples.TableDecisions` | [Which decisions should we save a bit for?](SLT_TABLE_DECISIONS.md) |
| `lake build RatiSLT.HistoryChoices RatiSLTExamples.PriceGrid` | [The number of questions and private seed outcomes needed for a decision](SLT_PRICE_QUESTIONS.md) |
| `lake build RatiSLTExamples.PanelPowers` | [Which moments and decisions survive in fresh panels](SLT_BATCH_MOMENTS.md) |
| `lake build RatiSLT.AvailableMoments` | [Why a large panel cannot replace repeated actions](SLT_BATCH_MOMENTS.md#why-a-large-panel-cannot-replace-repeated-actions) |
| `lake build RatiSLTExamples.TwoActions` | [Fixed pairs, countable lists and all populations](SLT_POPULATION_LISTS.md) |
| `lake build RatiSLT.PairTesting` | [Exact testing thresholds for overlapping and mutually singular populations](SLT_PAIR_TESTS.md) |
| `lake build RatiSLTExamples.OneAction` | [Why one action can reveal the third moment and hide the second](SLT_POPULATION_LISTS.md#a-single-action-can-reveal-a-higher-odd-moment) |
| `lake build RatiSLTExamples.PriorContrast` | [Which decisions the posterior learns under countable and atomless priors](SLT_PANEL_POSTERIOR.md) |
| `lake build RatiSLTExamples.ThirdRisk` | [Exact limiting minimax error from a missing observation](SLT_PANEL_MINIMAX.md) |
| `lake build RatiSLT.MomentRisk` | [Polynomial approximation and exact error for the first missing moments](SLT_PANEL_MINIMAX.md#polynomial-scores-and-the-first-missing-moments) |
| `lake build RatiSLTExamples.RetainedPanels` | [Learning the population from accumulated short records](SLT_RETAINED_PANELS.md) |
| `lake build RatiSLT.PooledModulus` | [Finite-sample minimax and posterior errors for independent panels](SLT_PANEL_RATES.md) |
| `lake build RatiSLTExamples.PowerRates` | [Sharp rates for every moment under power-law decay](SLT_MOMENT_RATES.md) |
| `lake build RatiSLTExamples.PolynomialRegret` | [Sharp regret rates from polynomial payoff differences](SLT_POLYNOMIAL_RATES.md) |
| `lake build RatiSLTExamples.EqualActions` | [One pair versus two singles at equal action budgets](SLT_EQUAL_ACTIONS.md) |
| `lake build RatiSLT.PooledMenu` | [Regret rates from the precision of essential payoff differences](SLT_MENU_RATES.md) |
| `lake build RatiSLTExamples.HiddenSpread` | [Exactly what a particular prior learns and how mixture can break it](SLT_POOLED_PRIOR.md) |
| `lake build RatiSLTExamples.ActionWitness` | [Finite decisions with ties and sharp prior support bounds](SLT_ACTIONS.md) |
| `lake build RatiSLTExamples.PredictionPrice` | [Learning to act without learning value, and the cost of asymmetry](SLT_PREDICTION.md) |
| `lake build RatiSLTExamples.PredictionCritical` | [Changing the costs as observations accumulate](SLT_MOVING_COST.md) |
| `lake build RatiSLTExamples.PredictionBounds` | [Regret under every record design for moderate cost ratios](SLT_PREDICTION_RATES.md) |
| `lake build RatiSLT.PooledThreshold` | [Regret for arbitrary sequences of binary decisions](SLT_BINARY_RATES.md) |
| `lake build RatiSLTExamples.MarginSharp RatiSLTExamples.PredictionMargin` | [Sharp comparisons between binary regret and a balanced pair](SLT_BALANCED_MARGIN.md) |
| `lake build RatiSLTExamples.PredictionRelative` | [What fraction of the original decision risk remains](SLT_RELATIVE.md) |
| `lake build RatiSLTExamples.PriceExponent` | [Uniform regret rates for all positive prices](SLT_UNIFORM_PRICES.md) |
| `lake build RatiSLTExamples.CriticalPrice` | [When data save all, some, or almost none of the initial risk](SLT_VALUE_LIMITS.md) |
| `lake build RatiSLTExamples.RegretComparison` | [How fast Bayes regret falls below the price threshold](SLT_REGRET_CORRECTION.md) |
| `lake build RatiSLTExamples.ShrinkingAtom` | [How little mass can change a decision rate](SLT_MOVING_SWITCH.md) |
| `lake build RatiSLTExamples.SwitchFormula` | [A sharp regret formula from two data laws](SLT_SWITCH_INFORMATION.md) |
| `lake build RatiSLTExamples.FisherPrices` | [A schedule formula for information and regret](SLT_RECORD_INFORMATION.md) |
| `lake build RatiSLTExamples.ContaminationScore` | [A coupled quadratic likelihood approximation](SLT_COUPLED_LIKELIHOOD.md) |
| `lake build RatiSLT.FiniteProfile` | [Finite upper and lower bounds with explicit errors](SLT_FINITE_PROFILE.md) |
| `lake build RatiSLTExamples.FisherProfile` | [Exact posterior regret and action frequency](SLT_FISHER_PROFILE.md) |
| `lake build RatiSLTExamples.ExposureSwitch` | [The critical price and the width of its transition](SLT_TRANSITION_WIDTH.md) |
| `lake build RatiSLTExamples.VanishingAtom` | [The limiting constant and an atom with vanishing mass](SLT_TRANSITION_CONSTANT.md) |
| `lake build RatiSLTExamples.MismatchExample` | [The exact cost of false alarms and a misspecified prior](SLT_ALARM_FRONTIER.md) |
| `lake build RatiSLTExamples.OptimalTilt` | [A price-adaptive rule for any continuous risk budget](SLT_ALARM_FRONTIER.md#hitting-the-frontier-without-knowing-the-price-limit) |
| `lake build RatiSLTExamples.PosteriorMismatch` | [Exact log rates with vanishing and zero atoms](SLT_PROTECTION_FLOOR.md) |
| `lake build RatiSLTExamples.EntropySeparation` | [The KL chain rule and the cost of a small prior discrepancy](SLT_PRIOR_KL.md) |
| `lake build RatiSLT.PriorInterval` | [Minimax relative risk from the Bayes risk curve](SLT_INTERVAL_DECISION.md#a-finite-decision-problem) |
| `lake build RatiSLTExamples.EntropyInterval` | [One posterior for every lighter spike weight](SLT_INTERVAL_DECISION.md) |
| `lake build RatiSLTExamples.SymmetricDecisions` | [The exact cost of one-sided and two-sided KL uncertainty](SLT_KL_RADIUS.md) |
| `lake build RatiSLTExamples.UnitRecords` | [The sharp gain from grouping signs by person](SLT_GROUPING_GAIN.md) |
| `lake build RatiSLTExamples.UnitCurve` | [The posterior action and the limiting regret curve](SLT_EFFECTIVE_SWITCH.md) |
| `lake build RatiSLTExamples.ActionErrorRate` | [One posterior for every contamination fraction](SLT_SEGMENT_MAXIMUM.md) |
| `lake build RatiSLTExamples.WorstPopulation` | [The worst loss and its moving witnesses](SLT_WORST_POPULATION.md) |
| `lake build RatiSLTExamples.UnitFrontier` | [The sharp tradeoff for randomized prediction](SLT_REGRET_FRONTIER.md) |
| `lake build RatiSLTExamples.AdaptiveExponent RatiSLTExamples.CutoffBayes` | [A single prior rule for oscillating prices](SLT_ADAPTIVE_PRIOR.md) |
| `lake build RatiSLTExamples.SlowSwitchRates` | [The cost of learning an interior switch](SLT_MOVING_SWITCH.md#other-prices) |
| `lake build RatiSLTExamples.ContaminationFamily` | [When one rule can match several Bayes rates](SLT_SHARED_RATES.md) |
| `lake build RatiSLTExamples.ContaminationPenalty` | [Achieving all polynomial exponents with an arbitrarily slow loss](SLT_SHARED_RATES.md#the-loss-can-diverge-arbitrarily-slowly) |
| `lake build RatiSLTExamples.EqualBudget` | [Identical budgets at every horizon and arbitrary differences in regret](SLT_EQUAL_BUDGET.md) |
| `lake build RatiSLTExamples.MatchedPanels` | [Arbitrary regret gaps at equal headcounts and block budgets](SLT_MATCHED_PANELS.md) |
| `lake build RatiSLTExamples.OscillatingSamples` | [Recovery from oscillating costs](SLT_COST_IDENTIFICATION.md) |
| `lake build RatiSLTExamples.DecisionStream` | [Noisy deployment reports](SLT_DECISION_STREAM.md) |
| `lake build RatiSLTExamples.RewardStream` | [Full signed prior from two decisions](SLT_SIGNED_RECOVERY.md) |
| `lake build RatiSLTExamples.EdgeCounts` | [Ordinary coverage and joint deployment curves](SLT_SIGNAL_COUNTS.md) |
| `lake build RatiSLTExamples.FisherRuns` | [Four sampling rules on one history](SLT_FISHER_RUNS.md) |
| `lake build RatiSLTExamples.PowerCurves` | [Power decay and joint decisions across priors](SLT_POWER_CURVES.md) |
| `lake build RatiSLTExamples.PowerErrors` | [Current posterior versus historical frequencies](SLT_POWER_CURVES.md#what-does-the-current-posterior-tell-us-about-past-decisions) |
| `lake build RatiSLTExamples.PowerLaws` | [Joint empirical distributions of posterior reports](SLT_REPORT_LAWS.md) |
| `lake build RatiSLTExamples.ExpectedCosts` | [Expected deployment costs](SLT_MOMENTS.md) |
| `lake build RatiSLT.ProbeMoments` | Exponential tails and all positive moments |
| `lake build RatiSLTExamples.Gated` | [Feedback, testing, and adaptive posterior recovery](SLT_FEEDBACK.md) |
| `lake build RatiSLTExamples.Anytime` | [Learning along a single feedback history](SLT_ANYTIME.md) |
| `lake build RatiSLTExamples.Switching` | [Sharp excursions and switching decisions](SLT_SWITCHING.md) |
| `lake build RatiSLTExamples.PeakPrice` | [Transferring large costs between learners](SLT_PEAKS.md) |
| `lake build RatiSLTExamples.BoundaryPrice` | [A common series test for the two prices](SLT_BOUNDARY.md) |
| `lake build RatiSLTExamples.IteratedPrice` | [Sharp switching prices at every logarithmic depth](SLT_ITERATED.md) |
| `lake build RatiSLTExamples.PairedSchedules` | [Interventions, minimax risk and the rate at zero](SLT_INTERVENTIONS.md) |
| `lake build RatiSLTExamples.UnequalPairs` | [Mean cost at zero and rare records](SLT_RARE_RECORDS.md) |
| `lake build RatiSLT.CalibrationLimits` | Posterior risk and consistency under arbitrary independent action laws |
| `lake build RatiSLTExamples.TiltOrder` | [Five calibration regimes and decision reversal](SLT_CALIBRATION.md) |
| `lake build RatiSLT.PosteriorSimulation` | A posterior bound for two approximate simulations |
| `lake build RatiSLTExamples.SpeedSquare` | [Unknown speed, sign recovery and the limiting decision problem](SLT_UNKNOWN_SPEED.md) |
| `lake build RatiSLTExamples.SpeedExponents` | [Posterior rate at zero and speed sublevel exponents](SLT_ZERO_SPEED.md) |
| `lake build RatiSLTExamples.CriticalSpeed` | Gaussian mixture limit for a positive density at the critical endpoint |
| `lake build RatiSLTExamples.SpeedDecisions` | [Two speed priors, equivalent finite menus and opposite decisions at zero](SLT_ZERO_SPEED.md) |
| `lake build RatiSLTExamples.HistoryStrong` | [Two counts, minimax risk and almost sure recovery](SLT_HISTORY_SPEED.md) |
| `lake build RatiSLTExamples.BandMinimax` | [Sharp squared error for any interval of speeds](SLT_SPEED_BANDS.md#three-minimax-rates) |
| `lake build RatiSLTExamples.BandDecisions` | [Sharp regret for a signed threshold and a safe alternative](SLT_SPEED_BANDS.md#why-the-decision-threshold-matters) |
| `lake build RatiSLTExamples.SignalConsistency` | [Joint posterior rates for a nonzero signal and its speed](SLT_NONZERO.md#posterior-rates-on-one-history) |
| `lake build RatiSLTExamples.SignalPrices` | [Matching posterior rates, evidence, and a moving price at maximal signals](SLT_SIGNAL_RATES.md) |
| `lake build RatiSLTExamples.IntervalRates` | [Both speed endpoints and opposite decisions from two correct intervals](SLT_SIGNAL_RATES.md#when-both-constraints-bind) |
| `lake build RatiSLTExamples.SignalReversal` | [Model selection and averaging give opposite decisions](SLT_NONZERO.md#what-survives-model-averaging) |
| `lake build RatiSLTExamples.SignalTruth` | [Signed reward recovery at every speed](SLT_HISTORY_DECISIONS.md#posterior-recovery-of-signed-reward) |
| `lake build RatiSLTExamples.JointMinimax` | [Minimax speed rates with and without a signal floor](SLT_SPEED_RESOLUTION.md) |
| `lake build RatiSLTExamples.SpeedConsistency` | [Uniform consistency for moving bands and floors](SLT_SPEED_RESOLUTION.md#uniform-consistency) |
| `lake build RatiSLTExamples.JointRandomized` | [Randomized full records and almost sure recovery from two integers](SLT_HISTORY_DECISIONS.md#the-criterion) |
| `lake build RatiSLTExamples.JointTests` | [Exact criticality and rational speeds](SLT_HISTORY_DECISIONS.md) |
| `lake build RatiSLTExamples.StoppingSpeed` | [Confidence lists, safe stopping and finite information](SLT_STOPPING.md) |
| `lake build RatiSLTExamples.SignMoments` | [Optimal waiting exponents and the infinite mean at criticality](SLT_WAITING.md) |
| `lake build RatiSLTExamples.HistoryBayes` | Exact Bayesian conditioning on compressed histories |
| `lake build RatiSLTExamples.HistoryZero` | [Uniform posterior guarantees at zero with speed and amplitude hidden](SLT_HISTORY_SPEED.md#at-the-fixed-truth-of-zero-reward) |
| `lake build RatiSLTExamples.HistoryBoundary` | [Almost sure evidence limits and the exact speed-prior criterion](SLT_HISTORY_BOUNDARY.md) |
| `lake build RatiSLTExamples.HistoryFreeEnergy` | [Two contributions to free energy and a bounded mean absolute error](SLT_HISTORY_EVIDENCE.md) |
| `lake build RatiSLTExamples.HistoryCritical` | [Sharp reward and speed rates, joint posterior tails and a protocol reversal](SLT_HISTORY_EVIDENCE.md) |
| `lake build RatiSLTExamples.HistoryChoice` | [Exact model odds and almost sure selection](SLT_MODEL_CHOICE.md) |
| `lake build RatiSLTExamples.HistoryThresholds RatiSLTExamples.HistoryReversal` | [Two thresholds for discarding a model and a reversal on the same record](SLT_MODEL_CHOICE.md#two-thresholds) |
| `lake build RatiSLT.Analytic` | General posterior rates via free energy |
| `lake build SLT` | The full SLT library and the Hironaka proofs it uses |
| `bash tools/check_slt.sh` | Full local integration check with logs and an axiom audit |

The [local check](../tools/check_slt.sh) builds SLT, the bridges and examples,
`Rati.Learning` and `Rati.Irrationality.Influence`. It then loads both theories
together and [audits the main results](../tools/CheckSLT.lean), including analytic
monomialization and the free energy formulas. It fails if any of these results
depend on axioms outside `propext`, `Classical.choice` and `Quot.sound`.

Each run prints its log directory under `.lake/slt-checks/`. Check `build.log`
for compiler messages and `axioms.log` for the audit. On Linux with cgroup v2,
`memory.tsv` samples the whole cgroup every four seconds. The total includes
file cache. The peak and event counters can include earlier runs. Compare
the first and last `oom_kill` counts to see if the kernel killed a process
during the check. To reduce parallelism, override the default of three Lean
threads with `LEAN_NUM_THREADS=2 bash tools/check_slt.sh`.

Working on a single bridge requires only the SLT modules that it imports.
The default Rati target has no imports from SLT or Hironaka. CI uses stock
Lean to check the bridges alongside Rati, and builds the full SLT library
when the vendored sources, analytic bridge, audit or workspace configuration
change. The full build can also be started manually. The analytic bridge is
an explicit import so `import RatiSLT` stays independent of resolution.

## Where to extend the theory

- [Measure](../Rati/Learning/Measure.lean) turns a finite Rati distribution
  into a Mathlib `PMF`. Integration against `q.toPMF.toMeasure` recovers
  `q.expect` on a finite discrete space.
- [Finite](../RatiSLT/Finite.lean) proves that SLT's excess loss is
  $D_{\mathrm{KL}}(q\Vert p_w)-D_{\mathrm{KL}}(q\Vert p_{w_0})$ when both
  models cover the support of the data. This also works for misspecified models.
- [Batching](../RatiSLT/Batching.lean) proves that grouping independent draws
  into batches of size $T>0$ scales excess loss by $T$ and preserves both
  sublevel-volume exponents.
- [Blackwell](../RatiSLT/Blackwell.lean) compares realizable experiments on
  the same parameter region with the same prior. If $L$ is a garbling of $K$,
  KL data processing gives $\mathcal L_L(w) \leq \mathcal L_K(w)$.
  When both exponent pairs exist, $\lambda_L \leq \lambda_K$. At equality
  the multiplicity can only increase. A reconstruction channel gives equality
  of the losses and transfers existence of the exponents in either direction.
  Recovery is needed only on the region under study and at the reference point.

Keep general finite probability and decision theory in `Rati/Learning/`.
Use `RatiSLT/` for comparisons that need both libraries. Changes to SLT itself
can be made directly in `vendor/slt/SLT/`. Import the smallest useful module
so that routine bridge work stays independent of the full resolution proof.

## Upstream sources

Both dependencies are editable Git subtrees. Their upstream Apache 2.0
licenses, authorship notices and histories are retained.

| Local package | Upstream snapshot |
| --- | --- |
| [SLT](../vendor/slt/) | [resolutionorg/slt v4.35.0](https://github.com/resolutionorg/slt/tree/139da97691c25ef5b49ee7736734be4619719bd8) |
| [Hironaka](../vendor/hironaka/) | [resolutionorg/hironaka v4.35.0](https://github.com/resolutionorg/hironaka/tree/044d89c9455859446fc5e986667319f910e15f4b) |

Rati carries Lean 4.36 compatibility changes to both packages. Hironaka is
local because the upstream release needs source changes in the analytic
resolution proofs imported by SLT. Hironaka's library reports deprecation
and linter warnings without treating them as errors. The upstream challenge
files are statement templates and are outside the library targets.

For an upgrade, merge the selected upstream revision with
`git subtree pull --prefix=vendor/slt https://github.com/resolutionorg/slt <tag>`
and analogously for Hironaka. Reconcile the local path dependency, toolchain
and Mathlib revision, refresh the package manifests from Hironaka to SLT to
the root, and run the three SLT targets before committing the port.

## Choosing a compiler

Stock Lean 4.36 is the default and the compiler used by CI. To try
[slean 1.24.0](https://github.com/vjeux/slean) with elan, use a separate
worktree for its build artifacts. In that worktree, run

```sh
SLEAN_CDN=0 elan run vjeux/slean:v4.36.0-slean.1.24.0 lake build Rati.Learning RatiSLTExamples
```

Before adding the decision modules, we timed `lake build Rati.Learning RatiSLTExamples` on a four-vCPU Linux
machine with 16 GiB of RAM and `LEAN_NUM_THREADS=4`. Both compilers started
with separate copies of the same cached Mathlib packages, no project outputs,
and no other build running. This workload compiles 100 project modules,
including the learning library and seven SLT modules.

| Wall time | Lean 4.36 | slean 1.24.0 |
| --- | ---: | ---: |
| First project build | 96.13 s | 144.25 s |
| Comment in `ProductCoin` | 5.64 s | 5.77 s |
| Comment in `Finite` | 6.01 s | 4.74 s |
| New theorem in `Finite` | 12.32 s | 11.01 s |
| No changes | 2.03 s | 0.12 s |

The first build was timed once per compiler. The other rows are medians
of three runs per compiler, alternating which ran first. A comment rebuilt
one module. Adding a public theorem rebuilt five modules. These results
cover this workload only. They exclude installation, cache downloads and the
full resolution proof.
