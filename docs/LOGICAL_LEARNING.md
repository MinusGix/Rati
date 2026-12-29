# What does a logical inductor have to learn?

For the next investigation, start with the [research tree](LOGICAL_INDUCTION_TREE.md). For the foundational results, [unrestricted safety](LOGICAL_UNIVERSAL.md) treats a path fixed in advance. [Online prices](LOGICAL_BRANCHING.md) ask for one rule across histories. [Portfolio bounds](LOGICAL_WORLDLESS.md) and [record constraints](LOGICAL_RECORDS.md) show what evidence and memory those questions require. [Observation and reconstruction](LOGICAL_OBSERVATION.md) connect concept learning to safe publication. [Computable traders](LOGICAL_TRADERS.md) and [questions about today's prices](LOGICAL_SIGNALS.md) isolate the information available to an opponent. Import [`Rati.LogicalTheory`](../Rati/LogicalTheory.lean) for these results alone. This page introduces the earlier constructions and applications.

Suppose two expressions always have complementary answers. Quoting ½ for
both passes the relation test perfectly. Learning what happens to one price
when the other answer arrives is a stronger test.

This development separates three questions. Which relations follow from the
evidence available today? How much can training on one relation change an
unseen price? Which distinctions must a learner retain if it will have to
price new compositions after the evidence changes?

Import [`Rati.LogicalLearning`](../Rati/LogicalLearning.lean) for the full
development. The examples run from the repository root.

```sh
lake build examples.LogicalLearningAudit
lake env lean examples/LogicalLearning.lean
lake env lean examples/Proposer.lean
lake env lean examples/GradedProposer.lean
lake env lean examples/Evidence.lean
lake env lean examples/Adaptive.lean
lake env lean examples/AdaptiveGraded.lean
lake env lean examples/AdaptiveDelay.lean
lake env lean examples/SearchDeadline.lean
python3 examples/acquisition.py
python3 examples/concept_training.py
python3 examples/context_learning.py
```

The [audit](../examples/LogicalLearningAudit.lean) checks declarations,
including auxiliary proofs, for axioms other than `propext`,
`Classical.choice` and `Quot.sound`. The Python experiments use Python 3.10+
and the standard library.

## One label can change an entire language

A word acts on a bit. Each symbol either preserves or flips it. A known
encoding adds symbol vectors over the two-element field. The learner has to
infer a linear rule $θ$ and the starting bit $b$. The answer for vector $x$ is
$b + θ(x)$ modulo two. A comparison of two words reveals $θ(x-y)$. It says
nothing about $b$.

Let $S$ be the span of the observed differences, with rank $r$ in dimension
$d$. The [transfer results](../Rati/Condensation/ConceptTransfer.lean) give
three exact answers.

* A direction is recoverable iff it lies in $S$. Outside it, consistent
  rules pair up with opposite answers. Multiple readers can recover a
  direction in common iff it lies in every reader's span.
* For fixed training directions, the smallest lossless record of all
  recoverable answers has $2^r$ states. This counts the
  information in the labels. A program storing the directions themselves
  or a basis also pays for that storage.
* Once $b$ is known, predicting the determined bits and ½ elsewhere has
  mean squared error $(1-2^{r-d})/4$ on uniformly weighted vectors. For
  any competing vector of prices, some consistent rule costs it at least
  this much **plus** its mean squared deviation from that forecast
  (`minimax_gap`).

The [learner](../Rati/Bridge/ConceptTraining.lean) interpolates the two
conditional forecasts using one trainable parameter. Both endpoints factor
through the observed comparisons. Initially every price is ½. One projected
gradient step on the zero vector sets the parameter to the observed bit and
attains the minimax bound. The gain $2^{r-d}/4$ doubles with every additional
independent direction. All the comparisons together still leave every absolute
forecast at ½ if the starting bit remains fair and hidden.

### Held-out experiment

[The program](../examples/concept_training.py) learns by incremental binary
elimination. It checks every prediction independently by counting consistent
rules. Training pairs have length at most six. Test words have length 16–24
and cover each of the 256 vectors once. No test word is a training word.
The code checks both starting bits, reversing the symbol names, and revealing
the label before or after the comparisons.

| Comparisons | Rank | Rules left | Brier with label | Expected Brier after shuffling |
|---|---:|---:|---:|---:|
| None | 0 | 256 | 255/1024 | 257/1024 |
| Eight repeats of one direction | 1 | 128 | 127/512 | 129/512 |
| Four independent | 4 | 16 | 15/64 | 17/64 |
| Seven independent | 7 | 2 | 1/8 | 3/8 |
| Eight independent | 8 | 1 | 0 | 1/2 |

A lookup table initialized to ½ on unseen words scores 1/4 throughout. The
last column integrates over a uniformly shuffled balanced test labeling.
It measures the cost of trusting the wrong composition law. The scores
are exact synthetic results. The learner is given the additive encoding.
It has no advantage on this control.

### When should it pay for a comparison?

[Acquisition](../Rati/Bridge/Acquisition.lean) prices each comparison and the
anchor at 1/64 in dimension eight. Every isolated purchase loses. Under
uniform demand a buyer can abstain optimally through cap eight and gains
7/64 from all nine purchases at cap nine. Concentrating half of demand on
one direction changes the optimal plan at eight to just two reports.
[The exact planner and controls](LOGICAL_INDUCTION_PROTOCOL.md#a1-when-nine-purchases-beat-none)
test repeated directions, altered demand and early target disclosure.

### When is the learner itself a logical inductor?

[ConceptMarket](../Rati/Condensation/ConceptMarket.lean) shows exactly when
a relation between fresh expressions has a finite on-time certificate. Both
its direction and its sign matter. A constant half-price market can satisfy
all these relations.

[ConceptInductor](../Rati/Bridge/ConceptInductor.lean) adds the label on day
one. Comparisons can arrive on any day. New comparisons update the readout,
and the learner keeps the parameter from its single training step.
`fair` proves its prices equal the uniform conditional means over consistent
latent worlds each day. `unexploitable` holds against **all traders**, even
with infinitely many expressions. No price repair is needed here.

The finite object is the space of latent worlds. For any strictly positive
prior weights $μ$, let $B$ bound a trader's downside and $G_N(w)$ be its
profit through day $N$. [FinitePosterior](../Rati/LogicalInduction/FinitePosterior.lean)
proves the capital bound for prices given by conditioning on surviving worlds
$W_N$.

$$
\sum_{w\in W_N} μ(w)\big(B+G_N(w)\big)
\le B\sum_{w\in W_0} μ(w).
$$

Today's trades sum to zero under today's conditional weights. Removing
worlds can only remove nonnegative capital. Each remaining world's own
positive weight therefore bounds its upside.

## Learning the representation from contexts

The next result drops the binary composition law. Fix a set of expressions,
actions that extend an expression, and finitely many hypotheses about
outputs. A probe is a list of actions. Store an expression's output vector
across the hypotheses after each probe. Here the learner can query the
vector of hypothetical outputs, a stronger observation than one realized
label.

[ContextMarket.supports_iff](../Rati/Bridge/ContextMarket.lean) gives a
behavioral criterion for a record. Require that **for every shrinking
stream of hypotheses** some market safe against all traders can quote
prices using the record, date and requested continuation. The market can
differ between streams. This holds iff equal records imply equal payoffs
under every continuation and hypothesis.

For necessity, hold one hypothesis fixed forever. If the same record forces
equal quotes for different payoffs, a trader buys one and sells the other
each day. For sufficiency, condition the uniform prior. A single observed
price history cannot justify the necessity argument by itself.

[ContextLearning](../Rati/Condensation/ContextLearning.lean) connects this
criterion to finite observations. Start with the empty probe. If two
examples have equal rows but some action gives them unequal successor
rows, prepend that action to a distinguishing probe. Each failure
strictly increases the number of distinct rows. With $m$ distinct future
behaviors, at most $m$ probes of length below $m$ suffice, counting the
empty one. Filling each context column can require many queries. `predict` rolls out the table for any future composition.
`capacity_iff` proves that one state per distinct row is exactly enough.

The sample must cover **all future behaviors**. The `insufficient`
counterexample already fails with one action. A counter displays whether
it has reached two. Sampling states zero and two covers both current
outputs. The missed state one agrees with zero today but separates after
one increment. For effective finite checks the action set must also be
finite and output equality decidable. The Lean lookup uses classical
choice. The method is related to observation tables in
[Angluin's learning algorithm](https://doi.org/10.1016/0890-5401(87)90052-6).
Here coverage is an explicit hypothesis.

### Discovering missing distinctions

[The context experiment](../examples/context_learning.py) starts with the
empty word and an empty continuation. The teacher reads binary strings modulo
seven. Two hypotheses pay on different residues. The learner sees only
short-word output vectors. Whenever a successor row is missing, it adds
a representative. When equal rows have incompatible successors, it adds a
probe. A bounded validation search supplies counterexamples to apparently
stable tables.

Three counterexamples (`101`, `10001`, `11000`) suffice here. The learner
uses 71 distinct table queries and checks 127 distinct short words, with
overlap between those sets. It finds five probes and seven states. From
the empty word's record, its table gives both correct outputs on **all
8,192 words of length 13**. Only the evaluator inspects the hidden states
to confirm coverage. A bounded validation search alone does not establish
coverage in general.

## From a logic to a training loss

[Evidence](../Rati/LogicalInduction/Evidence.lean) separates syntax, reports,
surviving models and rational payoffs in $[0,1]$. A claim can ask about a
particular observation of a formula. A certificate names finitely many
reports, proves that they were available by the trading day and proves the
desired inequality in every model accepting them. In a finite model space
one report per violating world suffices. [The executable checker](../examples/Evidence.lean)
also illustrates why an infinite collection of exclusions may have no
finite certificate.

[PropExpr](../Rati/LogicalInduction/Propositional.lean) supplies a shared
syntax for atoms, negation and a family of binary connectives. Choose the
carrier and operations independently. `fold_subst` gives substitution,
`transport` lifts a map respecting each operation to every expression, and
`invariant` reduces a global semantic property to local checks. The market
and evidence layers also accept languages with different syntax.

Two examples exercise different parts of this interface.

* In [Belnap–Dunn semantics](../Rati/LogicalInduction/FourValued.lean),
  positive and negative support can coexist, or both can be absent.
  A contradiction about one atom leaves an unrelated atom open. With all
  four states possible, constant marginal quotes $p,n$ and joint quote
  $z$ are safe against all traders exactly when
  $\max(0,p+n-1)<z<\min(p,n)$ and the neither quote is $1-p-n+z$.
  `opposite_decisions` gives two safe markets with the same marginals
  and opposite recommendations.
* In [Łukasiewicz semantics](../Rati/LogicalInduction/Lukasiewicz.lean),
  today's fresh atom ranges over every rational degree, then equals its
  own negation tomorrow. Exact finite projections are impossible. One
  rational market still learns every fixed atom. The formula
  $\neg a\to a$ can be worth zero today and must be worth one tomorrow.
  This same stream rules out unrestricted protection.

[MovingClaims](../Rati/LogicalInduction/MovingClaims.lean) first exhibits
a market with the ten core properties that assigns zero to the fresh true
claim every day. A trader buying that claim earns a unit per day. The
example motivates admitting traders that follow changing expressions.

For a test $a\cdot v\le c$ in every plausible world, write
$e=\max(0,a\cdot p-c)$ and take weight $λ\ge0$. Selling $λe$ copies
of the portfolio $a$ earns at least $λe^2$. Two directions give an
equality loss. The test can change daily. With delayed proof, a uniform
bound on outstanding exposure suffices (`delayed_bounded_loss`).
Admission of the schedule matters. Searching after seeing the prices
for whichever relation fails most needs its own justification.

### Training and publication are separately measurable

[SharedFeatures](../Rati/LogicalInduction/SharedFeatures.lean) uses affine
predictions $p_x=b_x+f_x\cdot u$ and rational parameters in the unit box.
For each test pull back its direction to $g=\sum_x a_x f_x$. Quote first,
then subtract the batch sum of $λeg$ and project onto the box. For $k$
simultaneous tests the sufficient condition $kλ\lVert g\rVert^2\le1$
is enforced by `normalize` when used with that batch size.

Write $L$ for total weighted squared violation through a finite prefix,
$L(r)$ for the loss of a fixed in-box comparator, and $D_t$ for squared
parameter distance to it. These are bounds on the **raw** learner.

| Hypothesis | Checked conclusion |
|---|---|
| The comparator satisfies every test | $L\le D_0-D_N$ |
| Arbitrary comparator | $L\le 2D_0+4L(r)$ |
| Valid tests and a fitting comparator for each plausible world and prefix | No trader from this test bank exploits the learner |

The features need a separate boundedness condition to give unit prices.
The tests are supplied. Representation discovery, searching for proofs
and choosing adaptive batches have separate costs.

[CertifiedTraining](../Rati/LogicalInduction/CertifiedTraining.lean) publishes
any history-dependent proposal under the budgeted firm of
[Logical Induction, §5](https://arxiv.org/abs/1609.03543). The
[checker](../Rati/LogicalInduction/FirmCheck.lean) recomputes orders at
the proposed prices and checks the worst joint valuation. The
[algorithm](../Rati/LogicalInduction/Proposer.lean) keeps a passing
unit-valued proposal. Otherwise it searches finite rational edits on the
active claims. Other claims retain their clipped proposals even on a
rejected day. The next proposal sees the published past.

For any correction from $p$ to $q$, `corrected_loss` bounds published
loss by $4D_0+8L(r)+2\sum λ(a\cdot(q-p))^2$. This makes changes to the
tested quantities measurable. The theorem gives no smallness guarantee
for that last term.

[GradedClaims](../Rati/LogicalInduction/GradedClaims.lean) removes the
finite-projection assumption from existence. Use a different finite
payoff grid for each date. Translate every reference to a past price to
the corresponding dated claim. The trader sees the exact original price
history. Only settlement values incur error. After a finite delay, each
translated trader's cumulative profit differs by at most one.

For execution, [GradedProposer](../Rati/LogicalInduction/GradedProposer.lean)
needs a way to decide which finite tuples of bins are jointly realizable
or to supply the corresponding projections. The
[graded example](../examples/GradedProposer.lean) solves this for
independent rational atoms by taking the largest requested lower endpoint
per atom and testing that assignment. Exhaustive search and bin
enumeration are expensive. No polynomial runtime bound is claimed.

For countable claims and a surviving model, the existence construction
and each checked constructor can cover the [fifteen implications](../Rati/LogicalInduction/UnconditionalSuite.lean)
and a chosen countable family of moving tests together. Each implication
retains its hypotheses, including any feedback and settlement assumptions.
These results use explicit classes of continuous strategies.

### Letting the critic choose its next question

[Adaptive](../Rati/LogicalInduction/Adaptive.lean) allows discontinuous choices
from strictly earlier prices. The emitted orders still use continuous
features for today's quotes. Each critic retains its own activation date
and budget across branches. The [graded version](../Rati/LogicalInduction/AdaptiveGraded.lean)
can even change precision in response to earlier corrections.
[Adaptive tests](../Rati/LogicalInduction/AdaptiveTests.lean) preserve the
loss bounds for the tests actually selected, with the same exposure
requirement when validity is delayed. A [finite bound](LOGICAL_INDUCTION_FRONTIERS.md#what-can-we-certify-after-a-finite-run)
uses only checks through the present date. It depends explicitly on the
critic's index and the maximum exposure while waiting for evidence.
A [daily rate and counterexample](LOGICAL_INDUCTION_FRONTIERS.md#can-we-bound-the-date-of-the-last-large-mistake)
show when aggregate checks can control an individual day's errors.

[The precision results](LOGICAL_INDUCTION_FRONTIERS.md#when-does-adaptivity-enlarge-the-class)
show how the distinction depends on what a single price lookup can return.
[The proof-search experiment](LOGICAL_INDUCTION_PROTOCOL.md#a2-is-there-room-on-real-proofs)
illustrates a critic that compares shorter and longer deadlines for a single
run. Its structural price guarantee and the measured cost of proving a
theorem answer different questions.

[Joint prices](LOGICAL_PRICE_DISTANCE.md) test whether a whole vector of
answers can come from one distribution over listed payoffs. The least
uniform correction equals the greatest sure gain at unit gross exposure.
One adaptive trader can force a bound on cumulative squared corrections
for moving finite panels. The prover can compare actions after seeing
today's prices. Its bound is relative to a common nearest mixture.

The [iterative critic](LOGICAL_PRICE_DISTANCE.md#can-the-critic-compute-the-correction-as-it-trades)
does this with one order per claim. [The direct evaluator](../Rati/LogicalInduction/QuoteCircuit.lean)
agrees with its legal price features. [Its output](../Rati/LogicalInduction/AdaptiveRepair.lean)
also gives a common distribution's prices with their own regret guarantee.
At zero tolerance the update targets [least squares](../Rati/LogicalInduction/QuoteProjection.lean).
The [two-row formula](../Rati/LogicalInduction/QuotePair.lean) determines how
long a change in the row order can still affect a purchase. Build
`lake build examples.QuoteChoice examples.QuoteCertificate` and run
`python3 -B examples/quote_study.py demo` to reproduce the price tests
and check the numerical submissions.

## Why unrestricted protection can fail

[OpenFrontier](../Rati/LogicalInduction/OpenFrontier.lean) proves the
obstruction when at least one world survives and each day brings a claim
that could be false today but will be proved true later. Timely buyers
force the price toward one. A causal seller waits until shorting $k$
shares risks at most $2^{-k}$, then advances to $k+1$. Total downside
is bounded by one. On every sale day some currently plausible world
makes that day's claim false. Its upside grows without bound.

The upside witnesses can be different worlds on different days. The
seller uses a discontinuous threshold. This explains both the force of
the finite-world result and the role of the strategy language when
evidence keeps presenting new unresolved questions.

## Experiment on choosing continuations

This is [branch C1](LOGICAL_INDUCTION_FRONTIERS.md#c1-what-forces-a-distinction). [Stopping and lemma reuse](LOGICAL_DECISIONS.md) illustrate how the required information changes when the task is to retain every proof or to make a purchase before the targets are known. The [replay protocol](LOGICAL_INDUCTION_PROTOCOL.md#0-the-replay-contract) specifies when each answer becomes available.

[Inspecting the remaining goal](LOGICAL_RESIDUALS.md) tests these distinctions inside a running Lean search. A [finite pricing theorem](../Rati/Bridge/StoppingInformation.lean) allows the prover to choose which coarse observations warrant closer inspection. The [audit bound](../Rati/Bridge/StoppingAudit.lean) measures how much evidence from declined searches is needed to detect a hidden loss. [Two matching records](LOGICAL_REWRITES.md) motivate a change to the search state and a proof built from a bundle of hints. [ReuseHorizon](../Rati/Bridge/ReuseHorizon.lean) gives the exact conditions under which the expected number of later goals suffices for every setup price. [Generating a rule from a prefix](LOGICAL_BOUND_CONCEPTS.md) connects these purchases to compositional [bound profiles](../Rati/Bridge/BoundConcept.lean).

[DemandSignal](../Rati/Bridge/DemandSignal.lean) prices an observation when the prover can buy several rules together. The [mixed requests](LOGICAL_BOUND_CONCEPTS.md#the-measured-break-even-points) show why buying for the first request can be a poor choice. In a separate [study of matching](LOGICAL_TRIGGERS.md), a simplification changes which facts can be used. [SupportConcept](../Rati/Bridge/SupportConcept.lean) derives the exact requirement for detecting zero from coordinate tests and shows how permitting a single translation can force every pair of values apart.

The [acquisition study](LOGICAL_ACQUISITION.md) learns both a block-level decision and a set of requests on which to activate a paid rule. [Activation](../Rati/Bridge/Activation.lean) certifies the training optimum under a shared setup fee. [AcquisitionTransfer](../Rati/Bridge/AcquisitionTransfer.lean) controls regret when conditional values change. [AcquisitionValidation](../Rati/Bridge/AcquisitionValidation.lean) gives a separate approval test under explicit sampling and shift assumptions.

[AcquisitionValue](../Rati/Bridge/AcquisitionValue.lean) certifies the exact rational coefficients of a regularized forecast of Buy's advantage. [AcquisitionThreshold](../Rati/Bridge/AcquisitionThreshold.lean) relates squared error to the cost of bad purchases [across different fees](LOGICAL_ACTIVATION.md#what-does-squared-error-pay-for). Run `python3 -B examples/value_demo.py fit` to train the two models from 120 development files and check all 32 candidates in Lean.

[AcquisitionInfluence](../Rati/Bridge/AcquisitionInfluence.lean) expresses each prediction as a signed sum of training labels. [AcquisitionPooling](../Rati/Bridge/AcquisitionPooling.lean) explains [why the indicator model preserves order](LOGICAL_ACTIVATION.md#can-raising-the-reward-for-a-proof-discourage-a-purchase). Run `python3 -B examples/acquisition_influence.py why` to trace a forecast back to its largest training contributions.

[AcquisitionFeedback](../Rati/Bridge/AcquisitionFeedback.lean) compares [learning from one randomized route](LOGICAL_ACTIVATION.md#can-the-prover-learn-from-just-one-route) with paying to try both. The proof separates numerical forecast error from decision value on the next group of files.

[AcquisitionOption](../Rati/Bridge/AcquisitionOption.lean) gives the value of owning a lemma at every observed history. [The live prover](LOGICAL_ACTIVATION.md#what-is-a-lemma-worth-after-this-request) stores a history index and one bit. The example shows how a purchase can pay for itself even when all affected proofs fail.

[AcquisitionHorizon](../Rati/Bridge/AcquisitionHorizon.lean) gives a [sharp cost of deciding before the stream length is known](LOGICAL_ACTIVATION.md#when-does-the-first-action-really-depend-on-later-demand). [ActivationSupport](../Rati/Bridge/ActivationSupport.lean) characterizes equal value on unobserved signals and separates it from identical actions. The [training optima](LOGICAL_ACQUISITION.md#four-training-optima) diverge in a single probability file.

[AcquisitionOnline](../Rati/Bridge/AcquisitionOnline.lean) extends the first move to a [fully hidden or reactive endpoint](LOGICAL_ACTIVATION.md#what-if-the-horizon-stays-hidden). Run `python3 -B examples/acquisition_online.py demo` to check the buyer and stopping distributions.

[InspectionChannel](../Rati/Bridge/InspectionChannel.lean) and [InspectionValue](../Rati/Bridge/InspectionValue.lean) characterize when a [paid observation can change a two-plan decision](LOGICAL_INSPECTION.md#which-distinctions-could-ever-pay), including the largest attainable advantage over the better fixed action.

[ActivationInspection](../Rati/Bridge/ActivationInspection.lean) prices a [check before buying](LOGICAL_INSPECTION.md) using one extra two-signal fee per cheap observation. [ActivationPrice](../Rati/Bridge/ActivationPrice.lean) certifies least optimal triggers and how to revalue a proof across a whole interval.

[InspectionOracle](../Rati/Bridge/InspectionOracle.lean) bounds [the value of an ideal inspection](LOGICAL_INSPECTION.md#how-much-could-a-better-test-earn). Train from the development file ledger with `python3 -B examples/inspection_demo.py fit` or verify the ideal and actual break-even prices with `python3 -B examples/inspection_oracle.py demo`.

[AcquisitionSubstitution](../Rati/Bridge/AcquisitionSubstitution.lean) gives the additional value of a reusable resource when another one is available. [ActivationAlternatives](../Rati/Bridge/ActivationAlternatives.lean) prices the [joint three-way choice](LOGICAL_ALTERNATIVES.md) between Direct, Expand and Buy. Try `python3 -B examples/alternative_demo.py run` for an end-to-end replay.

[ActivationLottery](../Rati/Bridge/ActivationLottery.lean) and [ActivationRobust](../Rati/Bridge/ActivationRobust.lean) support a [single advance decision for multiple workloads](LOGICAL_ROBUSTNESS.md). [ActivationMinimax](../Rati/Bridge/ActivationMinimax.lean) uses [exact rational minimax](../Rati/Math/RationalMinimax.lean) to give a tight certificate for every finite set of workloads with nonnegative fees. Run `python3 -B examples/robust_experiment.py demo` to compare two objectives and check the matching adverse distributions.

[ActivationPure](../Rati/Bridge/ActivationPure.lean) proves that a [finite branching certificate](LOGICAL_ROBUSTNESS.md#can-a-deterministic-trigger-match-the-lottery) can decide whether a deterministic policy can meet the same guarantee. After `lake build examples.PureCertificate examples.RobustCertificate` run `python3 -B examples/robust_pure.py demo` for a strict advantage from randomization and rejection of a false certificate.

[ActivationDraw](../Rati/Bridge/ActivationDraw.lean) gives the exact number of accepted words selecting each branch of a rational lottery. [LotteryDraw](../examples/LotteryDraw.lean) and [the timing comparison](LOGICAL_ROBUSTNESS.md#does-the-gain-survive-a-real-decision) use it to separate an expectation from the result of drawing a rule on each file. [One nonmembership example](LOGICAL_ALTERNATIVES.md#two-requests-the-learner-cannot-tell-apart) identifies a limit that randomization cannot overcome without a better signal.

[ActivationRecord](../Rati/Bridge/ActivationRecord.lean) gives the least information needed to recover all prices. [ActivationMarginal](../Rati/Bridge/ActivationMarginal.lean) gives sharp bounds for adding a single signal. [ActivationAudit](../Rati/Bridge/ActivationAudit.lean) converts the first characterization into a [family of tradable tests](LOGICAL_ACTIVATION.md#what-if-we-also-know-the-gross-gains).

[ActivationMarket](../Rati/Bridge/ActivationMarket.lean) makes the shared fee an observable claim. The [two-ledger example](LOGICAL_ACTIVATION.md#an-error-every-other-day) replays the five prices through the adaptive firm. [AdaptiveIdentity](../Rati/LogicalInduction/AdaptiveIdentity.lean) proves the cheaper check equivalent for exact identities. [ActivationShift](../Rati/Bridge/ActivationShift.lean) separately tests how much of a reference workload can be redistributed without changing optimality.

[ActivationDecision](../Rati/Bridge/ActivationDecision.lean) uses a registered comparison, a quoted win or tie and a certified optimal rival to [bound regret against every trigger](LOGICAL_ACTIVATION.md#can-one-comparison-cover-all-alternatives). [OfferInvariance](../Rati/Bridge/OfferInvariance.lean) characterizes the information that can survive [a change of parentheses](LOGICAL_ACQUISITION.md#a-follow-up-on-notation) in the learner's count vector.

For contexts the next step is to **learn which distinctions to test under a budget**.
Replace the context experiment's exhaustive validation pass with a policy
that pays to request comparisons or continuations. A failed
prediction should produce a new representative, a new probe, or evidence
against the proposed rule family. Log which occurred. Compare policies at
equal query cost on held-out composition depths, and measure raw error,
published error, edit cost and memory separately. The complete-sample
theorem gives a target. The counter with a missing state provides a
negative control.
