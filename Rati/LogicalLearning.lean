/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalTheory
import Rati.Bridge.Acquisition
import Rati.Bridge.AcquisitionCredit
import Rati.Bridge.AcquisitionFeedback
import Rati.Bridge.AcquisitionHorizon
import Rati.Bridge.AcquisitionInfluence
import Rati.Bridge.AcquisitionOnline
import Rati.Bridge.AcquisitionOption
import Rati.Bridge.AcquisitionPooling
import Rati.Bridge.AcquisitionSubstitution
import Rati.Bridge.AcquisitionThreshold
import Rati.Bridge.AcquisitionTransfer
import Rati.Bridge.AcquisitionValidation
import Rati.Bridge.AcquisitionValue
import Rati.Bridge.ActivationAlternatives
import Rati.Bridge.ActivationAudit
import Rati.Bridge.ActivationDecision
import Rati.Bridge.ActivationDraw
import Rati.Bridge.ActivationInspection
import Rati.Bridge.ActivationLottery
import Rati.Bridge.ActivationMarginal
import Rati.Bridge.ActivationMarket
import Rati.Bridge.ActivationMinimax
import Rati.Bridge.ActivationPrice
import Rati.Bridge.ActivationPure
import Rati.Bridge.ActivationRecord
import Rati.Bridge.ActivationRobust
import Rati.Bridge.ActivationShift
import Rati.Bridge.ActivationSupport
import Rati.Bridge.ActivationTriangle
import Rati.Bridge.BoundConcept
import Rati.Bridge.ConceptInductor
import Rati.Bridge.Continuation
import Rati.Bridge.ContextMarket
import Rati.Bridge.DemandSignal
import Rati.Bridge.InspectionChannel
import Rati.Bridge.InspectionOracle
import Rati.Bridge.InspectionValue
import Rati.Bridge.OfferInvariance
import Rati.Bridge.ReuseHorizon
import Rati.Bridge.StoppingAudit
import Rati.Bridge.StoppingInformation
import Rati.Bridge.SupportConcept
import Rati.LogicalInduction.AdaptiveBatch
import Rati.LogicalInduction.AdaptiveDescent
import Rati.LogicalInduction.AdaptiveGrid
import Rati.LogicalInduction.AdaptiveHull
import Rati.LogicalInduction.AdaptiveIdentity
import Rati.LogicalInduction.AdaptiveQuote
import Rati.LogicalInduction.AdaptiveRepair
import Rati.LogicalInduction.AdaptiveSeparation
import Rati.LogicalInduction.ExactInfra
import Rati.LogicalInduction.FourValued
import Rati.LogicalInduction.Lukasiewicz
import Rati.LogicalInduction.OpenFrontier
import Rati.LogicalInduction.LateReversal
import Rati.LogicalInduction.QuoteAverage
import Rati.LogicalInduction.QuoteCircuit
import Rati.LogicalInduction.QuoteDistance
import Rati.LogicalInduction.QuoteEnergy
import Rati.LogicalInduction.QuoteHull
import Rati.LogicalInduction.QuotePair
import Rati.LogicalInduction.QuotePrecision
import Rati.LogicalInduction.QuoteProjection
import Rati.LogicalInduction.QuoteReceipt
import Rati.LogicalInduction.QuoteStep

/-!
# Logical learning

Entry point for the theory of unrestricted and computable learning,
evidence and graded payoffs, checked proposals, shared
feature training, concept formation, information purchase, stopping rules,
selective inspection, finite audits, continuation order, shared setup fees,
randomized feedback, fitted acquisition values, acquisition under shift,
support tests, reuse horizons, rational minimax and adaptive tests of joint prices.
See `docs/LOGICAL_LEARNING.md` for the statements and examples.
-/
