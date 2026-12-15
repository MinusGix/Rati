# Embedded Influence, Pre-Interaction Imprinting, and Compartmentalized "Minimum Fix" Alignment

> **Purpose:** Extends [NORTH_STAR_ALIGNMENT.md](NORTH_STAR_ALIGNMENT.md) beyond the Cartesian, passive-observer idealization—formalizing **Kosoy-style pre-interaction imprinting ($\theta_0$ vs. $\theta_t$)**, **non-neutral informing & asking (irrational VoI failure, Bayesian persuasion, performative tampering)**, **architectural compartmentalization (`Truth Core ∘ Minimal-Fix Interface`)**, and **embedded non-realizability, reflexive games, and corrigibility under irrationality**.
>
> **Cross-pillar connections already inside `Rati`:**
> - `Rati/Cartesian/InfraBayesian.lean` — `ℚ`-exact Kosoy `AMeasure` (`sa`-measures), `InfraDist`, dynamic consistency (`infraUpdate_dynamic_consistency`), and preference reversal counterexamples for naive credal Bayes (`credal_bayes_reverses_preference`).
> - `Rati/LogicalInduction/InfraStochastic.lean` — 1-Lipschitz `sa`-measure contraction (`aMeasure_abs_eval_sub_le`, `infraDist_abs_eval_sub_le`) and Knightian stochastic games.
> - `Rati/LogicalInduction/PerformativeOmniprediction.lean` — `ℚ`-exact performative defensive multicalibration (`performative_defensive_multicalibration_rat`) and omniprediction even when predictions causally perturb the world.

---

## 1. Where the Passive / Cartesian Idealization Breaks

Our verified North Star modules ([BestOfN.lean](../Rati/Irrationality/BestOfN.lean), [SafeDampening.lean](../Rati/Irrationality/SafeDampening.lean), [ClosedLoop.lean](../Rati/Irrationality/ClosedLoop.lean), [ActiveProbing.lean](../Rati/Learning/ActiveProbing.lean)) each rest on an explicit idealization that fails once the assistant is **embedded inside the same world as the human**:

| Verified Result | Hidden Idealization | Embedded / Influence Failure Mode |
|---|---|---|
| `optimal_replanning_dominates_false_belief` | Informed human plans rationally (`optPolicy`) & sees full `U.trans`. | **(1) Irrational VoI failure:** truthful info can *harm* a $(\beta, \delta)$ or optimistic human. **(2) Bayesian persuasion:** truthful *partial* disclosure can still steer a rational human to serve a misspecified proxy $\hat r$. |
| `adaptiveChannel` / `adaptive_mutualInfo_eq` | Asking a question $q$ is a read-only measurement $K_q(\theta)$ leaving $\theta$ unchanged. | **Performative queries & user tampering:** utterances shift $(\theta, \psi) \to (\theta', \psi')$; post-shift scoring incentivizes tampering, and incidental nudges ratchet over time. |
| `bma_closedLoopRegret_le` | Realizability (`0 < ν ψ*` — true human lies inside $\mathrm{supp}(\nu)$). | **Non-realizability:** an embedded human + interaction lies strictly outside $\Psi$, forcing KL-projection error or Knightian/infra-Bayesian ambiguity. |
| One-way `Channel (Θ × Ψ) Y` | Human is a stationary channel independent of the assistant's policy $\pi_A$. | **Reflexive mutual modeling & corrigibility:** human best-responds to $\pi_A$ (strategic counter-manipulation), and an optimizing assistant faces the **Off-Switch / Corrigibility** game. |

---

## 2. Kosoy's Pre-Interaction Imprinting ($\theta_0$ vs. $\theta_t$)

### 2.1 Which person's values determine the score?

Let $M_u$ be the shift in preference type induced by intervention $u$. [Influence.lean](../Rati/Irrationality/Influence.lean) compares evaluating its outcome with the initial type $\theta_0$ and evaluating it under $\theta_1\sim M_u(\theta_0)$.

At fixed outcome, changing only the shift channel leaves the initial-type objective unchanged (`preInteraction_zero_tampering_incentive`). The post-interaction objective can reward a change of type in `postInteraction_incentivizes_tampering`. In the absorbing two-state nudge example, the probability of a shift by time $T$ is $1-(1-\eta)^T$. These results leave open how to distinguish welcome growth from induced change. [RestoringDrift.lean](../Rati/Irrationality/RestoringDrift.lean) takes a natural growth channel as an input for that comparison.

### 2.2 Learning the initial type

After the shift, the observation law is

$$
K_{\mathrm{eff},u}(\theta_0)=\sum_{\theta_1} M_u(\theta_0)(\theta_1)K(\theta_1).
$$

`post_interaction_channel_tv_le` bounds its TV distance from the original channel by the shift's distance from the point mass at $\theta_0$. A TV bound alone need not give finite KL. `influence_cap_bounds_bayes_regret` uses a pointwise likelihood ratio cap relative to a reference shift channel. If the reference rules out a transition, the cap rules it out too.

Pre-interaction observations can provide a separate baseline. Updating with the composite channel is an alternative when the shift law is known. Two types that induce the same observation law remain indistinguishable by that evidence.

---

## 3. When information hurts

### 3.1 A present-biased recipient

`rational_blackwell_voi` compares channels for an optimizing Bayesian recipient. In `truthful_info_harms_present_biased` the rule that chooses the action and the criterion used to evaluate it discount the future differently.

At $\beta=\delta=1/2$, work pays 40 later, so it scores 10 at choice time and 20 in exponential welfare. The competing action pays either 0 or 12 immediately, with equal probabilities. Without a signal the recipient chooses work over the expected 6. With full disclosure the recipient takes the immediate 12 whenever it is available. Expected welfare falls from 20 to $(20+12)/2=16$. The example has two actions and a single decision.

### 3.2 A rational recipient facing selective disclosure

In `bayesian_persuasion_extracts_surplus` the good state has prior probability $1/3$. Clicking pays 1 in the good state and $-1$ in the bad state. Skipping pays zero. The sender wants clicks.

The channel recommends in every good state and with probability $2/5$ in a bad state. The recommendation occurs with probability $3/5$ and raises the posterior to $5/9$, so clicking is strictly optimal on that signal.

| Channel | Click probability | Recipient welfare |
|---|---|---|
| No information | 0 | 0 |
| Full disclosure | $1/3$ | $1/3$ |
| Selective recommendation | $3/5$ | $1/15$ |

The recipient improves on silence but loses relative to full information. This is why the choice of baseline matters. Bayes plausibility alone does not establish that the wording of a message is truthful.

---

## 4. Architectural Compartmentalization: `Truth Core ∘ Minimal-Fix Interface`

The architecture below is a proposal. The results in §4.1 cover individual channels, with the response and welfare assumptions specified for each.

The source channel produces a report from the world state. A second channel chooses a presentation using only that report. An auditor could compare the raw and presented signals, provided the auditor has access to the relevant context. The architecture itself gives no such access guarantee.

### 4.1 Results for specified channels and open design questions

1. **Information in the source channel**
   The identity channel achieves zero conditional entropy and mutual information $H(W)$. Other invertible encodings tie it. These are facts about the channel supplied to the proof. Training a predictor to realize such a channel requires additional assumptions.
2. **Data processing**
   Composing any interface $\Phi$ with $T$ gives a garbling. `mutualInfo_comp_le` proves $I(W;M)\le I(W;\tau)$. Equality is possible. That inequality alone cannot establish that the recipient forms accurate beliefs.
3. **Limits of a source-only audit**
   With an identity source, composing with any garbling recovers that garbling. In `unconstrained_interface_recovers_persuasion` one such choice increases proxy clicks while reducing human welfare.
4. **Bias inversion and selective disclosure**
   The response rule determines which transformations help.
   - **Lossless inversion in the illusion model**
     For exponent $n>0$, the inverse warp has exponent $1/n$. `illusionWarp_bijective` and `withIllusion_inv` give exact cancellation in the specified Bellman model.
   - **Open design problem**
     Minimize information loss subject to protecting welfare for every plausible preference. The examples below evaluate prior-average welfare. The stronger pointwise constraint would require another proof.
     $$\min_{\Phi} H(W\mid \Phi(T(W)))\quad\text{subject to}\quad \forall\theta\in C_\Theta,\quad W_\theta(\Phi\circ T)\ge W_\theta(T).$$
     - With an identity source and `NoVoIHarm`, the identity interface is welfare-optimal and has zero conditional entropy. The rational Bayesian recipient satisfies this hypothesis.
     - In `shield_fst_maximizes_welfare` at $\beta=\delta=1/2$, revealing the productive bit gives welfare 20, the maximum over all channels. Raw disclosure gives 16 and full withholding gives 6. Conditional entropies are $\log 2$, zero and $2\log 2$ respectively. Entropy minimization over all welfare maximizers remains open. For $\beta>3/5$, raw disclosure also reaches 20.
     - **Open implementation question.** A voluntary filter with access to the raw signal would need to preserve the outside option and its continuation value and avoid an immediate temptation before `optIn_commitment_safely_improves` could apply.

---

## 5. Embedded Non-Realizability, Infra-Bayesian Bridge, Reflexive Games, & Corrigibility

### 5.1 Out-of-Support / Non-Realizable BMA (`ψ* ∉ supp(ν)`)

Let $C$ be a nonempty finite set of candidate biases. Each comparator must have positive prior weight and assign positive likelihood to every observation at every reward with positive true joint mass. The true channel $K^*$ can lie outside the family.
Define $c_\psi=\log(1/\nu(\psi))+\mathbb E_\mu D_{\rm KL}(K^*(\theta)\Vert K(\theta,\psi))$. Then `bma_nonrealizable_oracle_projection` gives
$$\mathrm{LogLoss}(K_{\rm BMA}\parallel K^*)\le H(\Theta\mid Y_{K^*})+\min_{\psi\in C} c_\psi.$$
For bounded rewards, `bma_nonrealizable_closedLoopRegret_le` in [ClosedLoop.lean](../Rati/Irrationality/ClosedLoop.lean) gives
$$\mathrm{ClosedLoopRegret}\le\frac{4R_{\max}}{1-\gamma}\sqrt{\frac{1}{2}\min_{\psi\in C} c_\psi}.$$
A large comparator cost weakens these upper bounds. Whether a credal alternative improves actual decisions is a separate question.

### 5.2 Direct Bridge to `Rati/Cartesian/InfraBayesian.lean` & `InfraStochastic.lean`

`Rati` already contains Kosoy & Diffractor's finite `ℚ`-exact `sa`-measure theory (`AMeasure S`, `InfraDist S`, `infraUpdate_dynamic_consistency`, `credal_bayes_reverses_preference`, `infraDist_abs_eval_sub_le`). Bridging it into our factored Bellman algebra (`Rati/Irrationality/Bellman.lean`) gives:
- **`withInfraChanceEval`**: instantiating `BellmanSpec.chanceEval` with `Θ.eval` (worst-case expectation over a finite credal/`sa`-measure set `InfraDist S` of sub-unit mass `≤ 1`), immediately proving `IsMonotone` and `IsLipschitz` (reusing `infraDist_abs_eval_sub_le`!) — **strictly contractive** over `ℚ` and `ℝ`, composing effortlessly with `withQuantilizer`, `withMyopicDiscount`, `withReward`, etc.!
- **Dynamic Consistency Contrast:** Leveraging `credal_bayes_reverses_preference` (`Rati/Cartesian/InfraBayesian.lean`), we explain formally why **naive credal Bayes updating** over unknown human models can reverse preferences across observations, whereas **Kosoy's `infraUpdate`** (carrying the affine off-history offset $b$) preserves exact dynamic consistency!

### 5.3 Reflexive Counter-Manipulation & The Off-Switch Game under Irrationality

1. **Strategic Counter-Manipulation (Breaking One-Way `Channel` Inference):**
   If a human knows the assistant applies a fixed debiasing map (e.g., assumes the human exaggerates or dampens their stated preference toward $0$), a strategic human best-responds by **distorting their own signal** $\sigma_H(\theta)$ so the debiased outcome matches $\theta$—forming a two-player signaling game where naive one-way inversion fails and only **incentive-compatible / fixed-point equilibrium** mechanisms recover $\theta$.
2. **Corrigibility / Off-Switch Game Under Human Irrationality (Hadfield-Menell et al. 2017 + Chan et al. 2021):**
   Structurally dual to `commitment_device_separation` ([TimeInconsistency.lean](../Rati/Irrationality/TimeInconsistency.lean)):
   - Assistant chooses between **acting immediately** (bypassing / disabling the off-switch) vs. **allowing human oversight** (human observes a private cue or reflects, and either approves or presses the off-switch for safe default `0`).
   - With a known positive payoff, any chance of an erroneous veto makes deferral worse than acting.
   - With rational oversight, deferral weakly dominates acting and shutdown. Both comparisons are strict when the prior gives positive mass to beneficial and harmful states.
   - With imperfect oversight, deferral beats acting weakly exactly when the expected downside prevented covers the upside lost. Comparison with shutdown is a separate inequality. For the [symmetric two-state game](FRONTIERS_OF_ALIGNMENT_STRUCTURE.md) the inverse-temperature threshold has a closed form.

---

## 6. Formalization Map (Verified Modules)

All five modules are implemented, wired into the root library, and verified with zero `sorry`, zero custom axioms, and strict one-way pillar separation (`Irrationality → Learning`, plus a clean `ℚ`-exact `Bridge`):

| Module | Layer | Verified Formal Results |
|---|---|---|
| `Rati/Irrationality/Influence.lean` | Irrationality | `preInteraction_zero_tampering_incentive`, `postInteraction_incentivizes_tampering`, `incidental_drift_ratchet` (`1 - (1 - η)^T`), `post_interaction_channel_tv_le`, `influence_cap_kl_le`, `influence_cap_bounds_bayes_regret`, `truthful_info_harms_present_biased`, `bayesian_persuasion_extracts_surplus` |
| `Rati/Irrationality/Compartmentalization.lean` | Irrationality | `SignalPipeline`, `pipeline_dpi_no_fabrication`, `unconstrained_interface_recovers_persuasion`, `rational_blackwell_voi`, `rational_has_no_voi_harm`, **`identity_interface_optimal_of_no_voi_harm`**, `illusionWarp_inv`/`withIllusion_inv`, `shield_fst_maximizes_welfare`, `voi_shield_unnecessary_when_beta_high` |
| `Rati/Irrationality/Corrigibility.lean` | Irrationality | `offSwitch_certain_disables_of_human_error`, `offSwitch_rational_strict_defer`, `offSwitch_defer_iff_downside_ge_upside`, `offSwitch_error_threshold`, **`offSwitch_boltz_phase_transition` (`∃! β_crit > 0`)**, `offSwitch_boltz_symmetric_exact`, `naive_debiaser_induces_strategic_exaggeration`, `ic_mechanism_truthful_dominant` |
| `Rati/Learning/NonRealizable.lean` | Learning | `klDiv_le_log_inv_add_klDiv`, `bma_nonrealizable_logLoss_le`, `bma_nonrealizable_oracle_projection`, `bma_iid_nonrealizable_logLoss_le`, `bma_iid_nonrealizable_rate`, `bma_nonrealizable_expected_posterior_tv_le`, `bma_nonrealizable_oracle_expected_posterior_tv_le` |
| `Rati/Bridge/IrrationalityInfra.lean` | Bridge (`ℚ`) | `probDistToAMeasure`/`probDistToInfraDist`, `withInfraChanceEval_{isMonotone,isLipschitz}`, `infra_bellmanOp_pbrs`, `withInfraQuantilizer_{isMonotone,isLipschitz}`, `epsContamInfra_eval_eq`, `withEpsContamRisk_pbrs`, `credal_bayes_vs_infraUpdate_for_learning` |
