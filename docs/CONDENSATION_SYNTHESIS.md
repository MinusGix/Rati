# Condensation & Shared Concepts (`Rati/Condensation/`)

What must a shared summary preserve so that multiple observers—or future tasks chosen after storage—can still recover facts, maintain lossless records, or make optimal decisions?

> **Historical note:** Earlier narrow 2-bit noisy-parity chains (`Parity*`), SciPy LP certificate files, and Bernoulli-factory coin-copying detours (plus ~90 narrow `PARITY_*.md` / `CONDENSATION_*.md` micro-docs) were pruned to keep `Rati/Condensation/` focused on general finite information theory and its bridges to Logical Induction and alignment. All pruned files remain preserved at git tag `archive/pre-prune-2026-12-29`.

## Core general results in `Rati/Condensation/`

1. **Common part, S5 common knowledge, and asymptotic learnability:**
   - [CommonPart.lean](../Rati/Condensation/CommonPart.lean): Gács–Körner common part via path components of indistinguishable states (`universal`, refinement/restriction criteria).
   - [CommonKnowledge.lean](../Rati/Condensation/CommonKnowledge.lean): exact equivalence with S5 Aumann common knowledge in [EpistemicAgreement.lean](../Rati/LogicalInduction/EpistemicAgreement.lean) (`knowledge_iff`).
   - [LearnablePart.lean](../Rati/Condensation/LearnablePart.lean): asymptotic noisy-channel generalization via persistent total-variation non-separation (`learns_iff`).
2. **Eisenstat finite condensation & transfer:**
   - [Canonical.lean](../Rati/Condensation/Canonical.lean), [Perfect.lean](../Rati/Condensation/Perfect.lean), [Check.lean](../Rati/Condensation/Check.lean): formalizes Eisenstat's *Condensation* §5 with repairs (`canonical_iff`: a finite observation family has a perfect condensation iff its Gács–Körner common part is perfect).
   - [Approximate.lean](../Rati/Condensation/Approximate.lean), [Correspondence.lean](../Rati/Condensation/Correspondence.lean), [Coupling.lean](../Rati/Condensation/Coupling.lean), [Transfer.lean](../Rati/Condensation/Transfer.lean): abstract submodular lattice rank inequality, fibre-product coupling, and decision-regret transfer bounds.
   - [SupportBound.lean](../Rati/Condensation/SupportBound.lean), [Minimum.lean](../Rati/Condensation/Minimum.lean), [ContinuousMinimum.lean](../Rati/Condensation/ContinuousMinimum.lean): Carathéodory support bound, global minimum attainment, and continuity of `bestExcess`.
3. **Two-reader Gray–Wyner tension & multi-letter block limits:**
   - [TwoReader.lean](../Rati/Condensation/TwoReader.lean), [TwoReaderTension.lean](../Rati/Condensation/TwoReaderTension.lean): reduction to raw private reports and exact Gray–Wyner tension decomposition (`tied_iff`: the three excesses tie iff $I(S;X) = I(X;Y) = I(S;Y)$).
   - [BlockGap.lean](../Rati/Condensation/BlockGap.lean), [DeterministicSaddle.lean](../Rati/Condensation/DeterministicSaddle.lean), [ExactOrder.lean](../Rati/Condensation/ExactOrder.lean): long unmasked blocks beat all finite independent private masks on any imperfect finite source; deterministic minimax decision tables; sharp sublinear tuple-inspection cutoff $k(n)/n \to 0$.
4. **Universal histogram archives, disclosure & fitting dichotomy:**
   - [UniformArchive.lean](../Rati/Condensation/UniformArchive.lean), [LogarithmicArchive.lean](../Rati/Condensation/LogarithmicArchive.lean), [WeightedArchive.lean](../Rati/Condensation/WeightedArchive.lean): a single deterministic histogram-grouped encoder per length works across every joint law on a finite alphabet with statistical reuse, $O(\log n)$ fixed-law overhead, and uniform $o(\sqrt{n})$ overhead.
   - [FittingCriterion.lean](../Rati/Condensation/FittingCriterion.lean), [DesignCriterion.lean](../Rati/Condensation/DesignCriterion.lean), [Disclosure.lean](../Rati/Condensation/Disclosure.lean): exact affine disclosure reduction and exact iff dichotomy (`dichotomy`) between uniform $o(\sqrt{n})$ and $\Omega(\sqrt{n})$ fitting bias via unique lower supporting scores.
5. **Concept-to-Market bridges:**
   - [ConceptTransfer.lean](../Rati/Condensation/ConceptTransfer.lean), [ConceptMarket.lean](../Rati/Condensation/ConceptMarket.lean), [ContextLearning.lean](../Rati/Condensation/ContextLearning.lean) (bridging into `Rati/Bridge/{ConceptInductor,ConceptTraining,BoundConcept}.lean`).

See [examples/Condensation.lean](../examples/Condensation.lean) for checked statements, [CONDENSATION.md](CONDENSATION.md) for the full Eisenstat foundation, and [STATUS.md](STATUS.md) (`p1-concepts-for-li`) for next unifying frontiers.
