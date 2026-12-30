/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextLearning
import Rati.Bridge.RestrictedContextObservationOrder
import Rati.Bridge.RestrictedContextOrder
import Rati.Bridge.RestrictedContextPrior
import Rati.LogicalInduction.BooleanFrontierApprox
import Rati.LogicalInduction.BooleanFrontierInfinite
import Rati.LogicalInduction.BooleanFrontierLukasiewicz
import Rati.LogicalInduction.BranchCausal
import Rati.LogicalInduction.BranchCompiler
import Rati.LogicalInduction.BranchExperts
import Rati.LogicalInduction.BranchJoint
import Rati.LogicalInduction.BranchMeter
import Rati.LogicalInduction.BranchPoolSharp
import Rati.LogicalInduction.BranchPrecision
import Rati.LogicalInduction.BranchPreview
import Rati.LogicalInduction.BranchResolution
import Rati.LogicalInduction.BranchSelection
import Rati.LogicalInduction.BranchSparse
import Rati.LogicalInduction.BranchSurrogate
import Rati.LogicalInduction.CompactAnnouncementEndpointClosure
import Rati.LogicalInduction.CompactAnnouncementIntervalCriterion
import Rati.LogicalInduction.CompactBandCriterion
import Rati.LogicalInduction.CompactCatalogueBound
import Rati.LogicalInduction.CompactComputable
import Rati.LogicalInduction.CompactExistenceContinuous
import Rati.LogicalInduction.CompactExpiryReports
import Rati.LogicalInduction.CompactGameFan
import Rati.LogicalInduction.CompactGameGreatest
import Rati.LogicalInduction.CompactHandoff
import Rati.LogicalInduction.CompactLoss
import Rati.LogicalInduction.CompactPanelReduction
import Rati.LogicalInduction.CompactPrice
import Rati.LogicalInduction.CompactProfileDetector
import Rati.LogicalInduction.CompactQuoteSignalEscape
import Rati.LogicalInduction.CompactQuoteSlopeGame
import Rati.LogicalInduction.CompactRational
import Rati.LogicalInduction.CompactRecallCriterion
import Rati.LogicalInduction.CompactRiskBlocks
import Rati.LogicalInduction.CompactScoreComputable
import Rati.LogicalInduction.CompactScoreLog
import Rati.LogicalInduction.CompactScoreNoncomputable
import Rati.LogicalInduction.CompactSlowSeparation
import Rati.LogicalInduction.CompactSupportNames
import Rati.LogicalInduction.CompactTicketsFinite
import Rati.LogicalInduction.EffectiveCornerGap
import Rati.LogicalInduction.EffectiveCornerHorizon
import Rati.LogicalInduction.EffectiveDialogueExamples
import Rati.LogicalInduction.EffectiveHandoffFinite
import Rati.LogicalInduction.EffectiveHandoffOmit
import Rati.LogicalInduction.EffectiveLoadCoverGap
import Rati.LogicalInduction.EffectiveLoadResidual
import Rati.LogicalInduction.EffectiveMixedFree
import Rati.LogicalInduction.EffectiveMovingCriterion
import Rati.LogicalInduction.EffectiveSignalComplete
import Rati.LogicalInduction.EffectiveSpreadMenus
import Rati.LogicalInduction.EffectiveSpreadQueryCriterion
import Rati.LogicalInduction.EffectiveTraderBoundary
import Rati.LogicalInduction.EffectiveTraderNeutral
import Rati.LogicalInduction.EffectiveTraderPastDates
import Rati.LogicalInduction.EffectiveTraderRates
import Rati.LogicalInduction.EffectiveTraderSeparations
import Rati.LogicalInduction.EffectiveTraderSpikes
import Rati.LogicalInduction.ForecastDisplay
import Rati.LogicalInduction.ForecastLocalization
import Rati.LogicalInduction.ForecastContrarian
import Rati.LogicalInduction.ForecastBernoulli
import Rati.LogicalInduction.ForecastHierarchy
import Rati.LogicalInduction.ForecastCalendar
import Rati.LogicalInduction.Endogenous
import Rati.LogicalInduction.ExposureBlocks
import Rati.LogicalInduction.ExposureSelections
import Rati.LogicalInduction.UniversalActiveClaims
import Rati.LogicalInduction.UniversalBatchGap
import Rati.LogicalInduction.UniversalBinary
import Rati.LogicalInduction.UniversalCompleteness
import Rati.LogicalInduction.UniversalDelaySigned
import Rati.LogicalInduction.UniversalDensityField
import Rati.LogicalInduction.UniversalFace
import Rati.LogicalInduction.UniversalFiniteDiscount
import Rati.LogicalInduction.UniversalFutureFit
import Rati.LogicalInduction.UniversalGroupAdaptive
import Rati.LogicalInduction.UniversalGroupCardinals
import Rati.LogicalInduction.UniversalGroupReveal
import Rati.LogicalInduction.UniversalGroupScanExact
import Rati.LogicalInduction.UniversalGroupScanExample
import Rati.LogicalInduction.UniversalGroupSharp
import Rati.LogicalInduction.UniversalGroupTable
import Rati.LogicalInduction.UniversalPoolSlack
import Rati.LogicalInduction.UniversalPrefixFit
import Rati.LogicalInduction.UniversalRobust
import Rati.LogicalInduction.UniversalSelection
import Rati.LogicalInduction.WorldlessSegment

/-!
# The foundations of logical learning

Start with `Rati.LogicalInduction.Universal` for the unrestricted
criterion, `WorldlessExistence` for abstract bounds, and `Branching` for
the distinction between pricing one stream and learning across streams.

For existence use `Universal.exists_iff_realizable`. For concept
formation use `Universal.Dictionary.determines_iff`. For learning
objectives and the aggregation of price paths see the supervision
and capital sections in `docs/LOGICAL_INDUCTION_TREE.md`.

For executable witnesses and limitations use `Universal.Effective`.
For current price questions see its `Load`, `Spread` and `Corner`
namespaces, including `Corner.Relay` and `Corner.Mixed` for advance
trading under partial information. For differences between personal
and common calendars, see `Universal.Effective.Corner.Handoff`. For
reconstruction with limited observations, see `Universal.Groups.Program`
on scans and adaptive probes.

Use `Compact` for finite consistency tests and market existence,
`Compact.Profile` for the expressive power of trader classes and
`Compact.Score` for implication, compression and computable mixtures
of weighted losses. `Compact.Existence` separates testing safety from
choosing prices, `Compact.Uniform` constructs a finite-read response
for adaptive policies, and `Compact.Catalogue` tests which grids can
be fixed in advance.

For the menu criterion and the role of dependence, start with
`Compact.Risk.complete`. See `Compact.Language` for compiled changes
of representation, `Compact.Decision` for true and false outcomes, and
`Compact.Support` for the effect of naming a derived observation in
four-valued logic. `Compact.ComputableSearch` treats computable choice.

For two-sided prices, `Compact.Panel.evidence_iff` gives the test on
closed grids under contraction. `Compact.Panel.Scaled` handles unbounded
price effects. `Compact.Game.criterion` drops contraction and
`Compact.Game.viable_iff_finite` reduces the game to finite horizons.
`Compact.Slow.separation` shows why the order of quantifiers matters.

For arbitrary menus see `Compact.Game.causal_exact` and, with finite
observation, `Compact.Game.observers_iff`. For named observations
see `Compact.Game.Reports.joint_iff`, `determines_iff_stationary`,
`thin_joint` and `greatest_iff`. See `Compact.Game.Expiry` for a win
outside all finite horizons and `Reports.sequence_test` for the
role of missing limits. Examples include `examples.LogicalConcepts`
and `examples.LogicalExpiry`.

For adaptive expression policies on arbitrary rational menus use
`Compact.Announcement.criterion`, `binary_iff`, `deadline_iff` and
`viable_iff_certificate`. See `envelopes_iff` and `joint_closure_iff`
for price constraints, and `examples.LogicalAnnouncements` for the
exact cash threshold on an open interval.

Use `Compact.Announcement.Coverage.nested_iff`, `below_iff` and
`today_iff` for the portfolio test on shrinking convex menus.
`Sublanguage.countable_core` and `finite_iff` reduce the vocabulary.
`Mixtures.almost_iff`, `future_iff` and `UnitStake.unit_iff` distinguish
approximate from exact clearing. Compare `Compact.Game.stationary_iff`
and `separates` for traders with access to today's quotes.
See `examples.LogicalCash`, `LogicalCoverage` and `LogicalTickets`.

In `Compact.Announcement`, `Interval.cash_iff` and `two_iff` give the
exact threshold on a closed interval. `Laws.prices_iff` detects the role
of an unbounded auxiliary quote. `Chain.open_iff`, `convexify_iff` and
`moving_iff` characterize fixed schedules and moving convex menus.
`Branch.criterion` and `stored_iff` give the portfolio tree test and its
memory guarantee. `Compact.Recall.threshold` shows one remembered bit
can be essential. See `examples.LogicalInterval`, `LogicalLaws`,
`LogicalChains` and `LogicalPortfolioTrees`.

For the fair binary disclosure market, `Forecast.criterion` equates
polynomial-time safety with rational martingale randomness.
`Forecast.growth_iff` preserves growth envelopes. `Forecast.tape_separation`
separates each fixed polynomial tape clock from the full metered class.
See `examples.LogicalClock` for the role of unresolved gains.

In `Forecast.Routing`, `schedule_iff` characterizes when tests on each
dated submarket suffice. `isolation_gap` separates shared and private
observations. `Forecast.learn_partitions` gives one polynomial-time
learner for any jointly fast library of adaptive partitions.
`Forecast.tape_champion` handles every trader on a fixed tape clock.

`Forecast.Reflection.hidden_iff` relates the distance to a threshold
to what a trader can see at polynomial precision, for any nearest rounding.
-/
