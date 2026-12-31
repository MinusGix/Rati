# Statistical Learning Foundations (`learning`)

> [← Back to Level-0 Radar (`docs/STATUS.md`)](../../STATUS.md) · [Edit `research.map`](../research.map) · [Agent Chart](../index.html)
>
> **Priority:** `P2` · **Status:** `active` · **Core:** 8 files (5,767 L, avg 721 L/file) · **Sprawl:** 87 files (cap 87)

**Summary:** Clean Core 8 Pillar I modules (5.8K lines, avg 721 L/file): channels, Blackwell garbling, KL/MI/DPI, finite-sample IID bounds, confounding chain rule, Pinsker/Le Cam/Fano, Armstrong-Mindermann NFL & BMA, adaptive Lindley BOED, and out-of-support non-realizable BMA — plus 87 live transitive helper files (539 dead helpers pruned; 0 import split-brain).

**Main gaps:** Consolidating the remaining 87 small transitive helper files (deficiency, empirical frequency, storage) into cohesive modules; multi-step adaptive probing trees (depth-T Lindley chain rule).

## 1. Subgraph Map (Sub-Areas & Outgoing Bridges)

```mermaid
flowchart LR
    P["Statistical Learning Foundations"]
    A0["● solid: Statistical channels, minimax & non-realizable BMA"]
    P --> A0
    B0["Singular Learning Theory (proved)"]
    P --> B0
```

## 2. Sub-Area Coverage Breakdown

| Sub-Area | Coverage | Pri | What We Have | What Is Missing / Understudied |
|---|---|---|---|---|
| **Statistical channels, minimax & non-realizable BMA** (`channels-and-minimax`) | `● solid` | **P2** | Core 8 cohesive Pillar I modules + 87 live helper deps covering Blackwell deficiency, Le Cam/Fano, NFL, BMA, 2-step BOED. LimitExperiment now compares arbitrary finite-state sequences by limiting decision values, including uniform simulation of refining targets. LabelLimit compares residual experiments inside decoded classes with an exact label cost. | Depth-T adaptive probing trees and consolidating the 87 small helper files. |

## 3. Cross-Pillar Bridges

- **↔ [`slt`](slt.md)** (`P1` · `proved`) — Anchors: [Information.lean](../../../Rati/Learning/Information.lean), [Information.lean](../../../RatiSLT/Phase/Information.lean), [CoolingSelection.lean](../../../RatiSLT/Analytic/CoolingSelection.lean), [Ensemble.lean](../../../RatiSLT/Analytic/Ensemble.lean), [LimitExperiment.lean](../../../Rati/Learning/LimitExperiment.lean), [LabelLimit.lean](../../../Rati/Learning/LabelLimit.lean), [Hierarchy.lean](../../../RatiSLT/Phase/Hierarchy.lean), [AnnealedPanel.lean](../../../RatiSLT/Analytic/AnnealedPanel.lean), [PanelLikelihood.lean](../../../RatiSLT/Analytic/PanelLikelihood.lean), [PanelRisk.lean](../../../RatiSLT/Analytic/PanelRisk.lean), [PanelShift.lean](../../../RatiSLT/Analytic/PanelShift.lean), [PanelExperiment.lean](../../../RatiSLT/Analytic/PanelExperiment.lean), [PanelOrder.lean](../../../RatiSLT/Analytic/PanelOrder.lean), [Quarter.lean](../../../RatiSLT/Analytic/Quarter.lean), [MarkedExperiment.lean](../../../RatiSLT/Analytic/MarkedExperiment.lean), [Novel.lean](../../../RatiSLT/Analytic/Novel.lean), [SharedMarks.lean](../../../RatiSLT/Analytic/SharedMarks.lean), [GaussianWindow.lean](../../../RatiSLT/Analytic/GaussianWindow.lean)
  - *Question:* What finite decision values and directed simulation errors arise at critical width for hidden empirical selection, including the boundary of the simplex?
  - *Next:* Under deterministic cooling the mean posterior and expected conditional entropy characterize joint weak convergence of the basin weights and contrast scores. The joint Gaussian and marked Poisson likelihood determines the limiting decision profile and deficiency. With state-specific marks and no ordinary shift, two-way simulation reduces every panel to a finite disclosure channel in the limit. Increasing the budget strictly improves the comparison with the baseline for both first and second orders. Distinct orders reduce to a label and one binary comparison at arbitrary width. Shared mark records factor out and any finite limit of the mark record composes with a deterministic ordinary shift experiment. On a stream the expected KL movement of empirical basin weights now equals the log-score advantage of pooling, with an exact Gaussian coefficient for conflicting references. The full finite-family motion tracks empirical leader regret in mean. Optimal segments give a half-normal law with a joint tail in terms of final surprisals. In arbitrary dimension a Gaussian recursion gives the full joint law of cumulative KL and optimal terminal log odds, including linear-growth expectations. With conflicting optimal references the limiting KL law has a density and cumulative revision diverges almost surely. Growing KL budgets have inverse-square passage laws shared across powers on the same stream. Both laws have densities positive almost everywhere on the positive half-line. Arbitrary fixed sparse calendars see every nonnegative rescaled cost and duration as an almost-sure cluster value. A logarithmic occupation bound gives an almost-sure quarter-power error up to logarithms for comparing temperatures. Under conflicting optimal references the log growth exponents for cost and passage are one half and two. The ratio of two costs tracks the ratio of inverse temperatures to every power below one quarter. Limiting durations have a finite critical moment at least one half, attained as a threshold on lines. Determine higher-dimensional thresholds and classify panel signals beyond common scalar attenuation.

## 4. Verified Headline Theorems

- [`nfl_posterior_eq_prior`](../../../Rati/Learning/RobustInference.lean#L149) (`reach: broad`, `scope: finite`) — Armstrong-Mindermann NFL: without planning assumptions, behavior reveals zero information about reward.
- [`bma_nonrealizable_oracle_projection`](../../../Rati/Learning/NonRealizable.lean#L273) (`reach: broad`, `scope: finite`) — Out-of-support BMA achieves near-best oracle performance plus a channel-KL misspecification penalty.
- [`LabelLimit.deficiency_withLabel`](../../../Rati/Learning/LabelLimit.lean#L143) (`reach: broad`, `scope: finite`) — Recovering a label while retaining the whole original observation costs exactly the deficiency of the label alone.
- [`LabelLimit.conditional_bounds`](../../../Rati/Learning/LabelLimit.lean#L237) (`reach: broad`, `scope: finite`) — Comparing the residual experiments within each class costs at most the full deficiency and the only additional cost in reverse is recovering the source label.
- [`LabelLimit.limit_iff_label`](../../../Rati/Learning/LabelLimit.lean#L321) (`reach: broad`, `scope: finite`) — Without any refinement assumption convergence to a deterministic label is equivalent to vanishing TV inside classes and full separation between classes.
- [`LimitExperiment.uniform`](../../../Rati/Learning/LimitExperiment.lean#L265) (`reach: broad`, `scope: finite`) — Pointwise convergence of finite decision values gives uniform convergence over all priors, bounded payoffs and action counts.
- [`LimitExperiment.deficiency`](../../../Rati/Learning/LimitExperiment.lean#L298) (`reach: broad`, `scope: finite`) — Directed simulation cost converges to the supremum of limiting decision gains, even for limits with no finite observation table.
- [`ValueLimit.cauchy_iff`](../../../Rati/Learning/LimitExperiment.lean#L375) (`reach: broad`, `scope: finite`) — A sequence of finite experiments is Cauchy in Le Cam distance exactly when every fixed decision value converges.
- [`ValueLimit.future`](../../../Rati/Learning/LimitExperiment.lean#L422) (`reach: broad`, `scope: finite`) — For refining targets the uniform cost of simulating every future observation has the same limit as the cost at the current stage.
- [`adaptive_mutualInfo_eq`](../../../Rati/Learning/ActiveProbing.lean#L237) (`reach: broad`, `scope: finite`) — Exact Lindley BOED chain rule for two-step adaptive sequential probing.

## 6. Pruning History & Queue

- **`learning-split-brain`** (`done`, ~571 files) — Archived at archive/pre-prune-2026-12-29; all remaining Learning and Math files wired cleanly into Rati.lean.
