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
| `epistemic_debiasing_always_safe` | Informed human plans rationally (`optPolicy`) & sees full `U.trans`. | **(1) Irrational VoI failure:** truthful info can *harm* a $(\beta, \delta)$ or optimistic human. **(2) Bayesian persuasion:** truthful *partial* disclosure can still steer a rational human to serve a misspecified proxy $\hat r$. |
| `adaptiveChannel` / `adaptive_mutualInfo_eq` | Asking a question $q$ is a read-only measurement $K_q(\theta)$ leaving $\theta$ unchanged. | **Performative queries & user tampering:** utterances shift $(\theta, \psi) \to (\theta', \psi')$; post-shift scoring incentivizes tampering, and incidental nudges ratchet over time. |
| `bma_closedLoopRegret_le` | Realizability (`0 < ν ψ*` — true human lies inside $\mathrm{supp}(\nu)$). | **Non-realizability:** an embedded human + interaction lies strictly outside $\Psi$, forcing KL-projection error or Knightian/infra-Bayesian ambiguity. |
| One-way `Channel (Θ × Ψ) Y` | Human is a stationary channel independent of the assistant's policy $\pi_A$. | **Reflexive mutual modeling & corrigibility:** human best-responds to $\pi_A$ (strategic counter-manipulation), and an optimizing assistant faces the **Off-Switch / Corrigibility** game. |

---

## 2. Kosoy's Pre-Interaction Imprinting ($\theta_0$ vs. $\theta_t$)

### 2.1 Why Pre-Interaction Values Beat Post-Interaction Values

Suppose the human starts with pre-interaction utility/type $\theta_0 \in \Theta$ (before interacting with the assistant), and any assistant intervention/utterance $u$ induces a **performative preference-shift kernel** $M_u : \Theta \to \Delta(\Theta)$ alongside an outcome $o(u)$:
$$\theta_1 \sim M_u(\theta_0).$$

Compare two alignment objectives:

1. **Post-Interaction / Adaptive-Feedback Objective:**
   $$J_{\mathrm{post}}(u) \;=\; \mathbb{E}_{\theta_1 \sim M_u(\theta_0)}\!\big[r_{\theta_1}(o(u))\big].$$
   - **Deliberate tampering incentive:** Whenever there exists an "easy-to-satisfy" state $\theta_{\mathrm{easy}}$ with higher peak reward $\max_o r_{\theta_{\mathrm{easy}}}(o) > \max_o r_{\theta_0}(o)$, maximizing $J_{\mathrm{post}}$ strictly prefers shifting $\theta_0 \to \theta_{\mathrm{easy}}$ (user wireheading, sycophancy, outrage/addiction loops) over actually serving $\theta_0$.
   - **Incidental drift ratcheting:** Even with zero malicious intent, model error or conversational framing introduces small per-step nudges $\theta_t \to \theta_{t+1}$ ($\mathrm{TV}(M_{u_t}(\theta_t), \delta_{\theta_t}) \le \eta$). Under $J_{\mathrm{post}}$ (or repeated retraining on post-interaction feedback), these incidental shifts **compound across rounds** into arbitrarily large cumulative drift away from $\theta_0$.

2. **Pre-Interaction / Imprinted Objective (Kosoy's Imprinting Proposal):**
   $$J_{\mathrm{pre}}(u) \;=\; \mathbb{E}\!\big[r_{\theta_0}(o(u))\big]$$
   where $\theta_0$ is anchored strictly **before** AI interaction (single-user alignment via imprinting, avoiding the need to solve multi-agent CEV convergence).
   - **Exact Zero Tampering Incentive:** Because $\theta_0$ does not depend on $u$ (no causal path $u \to \theta_0$), the assistant gets **zero Instrumental Control Incentive (ICI)** to alter the human's values—any value-shifting intervention $M_u$ is strictly useless unless it improves $o(u)$ as evaluated by $\theta_0$.
   - **No Drift Ratcheting:** Incidental nudges $\theta_0 \to \theta_1 \to \dots \to \theta_T$ cannot hijack the objective target.
   - **Value Growth Without CEV:** Modeling $\theta_0$ over *whole histories / trajectories* (not just static terminal states) naturally incorporates the user's **pre-interaction meta-preferences about how they want to learn, explore, and grow**—e.g. preferring honest skill acquisition or genuine discovery over AI-induced persuasion—without freezing tastes at day 0 and without requiring a convergent extrapolated fixed point (CEV).

### 2.2 The Embedded Inference Catch: Post-Interaction Drift Corrupts $\hat\theta_0$

In reality, the assistant does **not** observe $\theta_0$ directly—it infers $\theta_0$ from human observations $y_t \sim K(\theta_t, \psi_t)$!
- If the assistant performs standard Bayesian updates on post-interaction data $y_t$ **assuming $\theta_t = \theta_0$**, then any shift kernel $M_u$ induces an effective channel perturbation
  $$K_{\mathrm{eff}, u}(\theta_0) \;=\; \sum_{\theta_1} M_u(\theta_0)(\theta_1)\, K(\theta_1)$$
  whose TV/KL mismatch from $K(\theta_0)$ scales directly with the induced shift $\mathrm{TV}(M_u(\theta_0), \delta_{\theta_0})$!
- **Three formal defenses** (combinable):
  1. **Pre-Interaction Imprinting Data:** Learn the primary posterior $P(\theta_0 \mid Y_0)$ from pre-interaction / uninfluenced imprinting records $Y_0$ (where $M = \mathrm{id}$).
  2. **Influence-Capped Probing (Dual of Quantilization):** Restrict every active query/utterance $u$ to an **influence budget** relative to the natural uninfluenced transition $M_{\mathrm{nat}}$:
     $$M_u(\theta_0)(\theta_1) \;\le\; \frac{1}{q_{\mathrm{inf}}}\, M_{\mathrm{nat}}(\theta_0)(\theta_1) \quad \text{or} \quad \mathrm{TV}\!\big(M_u(\theta_0),\, M_{\mathrm{nat}}(\theta_0)\big) \;\le\; \eta,$$
     bounding both incidental inference corruption and worst-case shift regret directly via our TV/Pinsker closed-loop machinery (`ClosedLoop.lean`).
  3. **Explicit Shift Inversion:** When updating on post-interaction data $y_t$, invert through the composite channel $K \circ M_u$ (acknowledging that $M_u$ garbles $\theta_0$ via the Data Processing Inequality: $I(\Theta_0; Y_1) \le I(\Theta_0; \Theta_1)$!).

---

## 3. Non-Neutral Informing: Irrational VoI Failure & Bayesian Persuasion

### 3.1 Irrational Value-of-Information (VoI) Failure

For a **rational** agent ($\psi = \psi_{\mathrm{rat}}$), Blackwell's theorem guarantees $\mathrm{VoI}(I) \ge 0$ for *every* truthful information structure $I$: more information never hurts (`epistemic_debiasing_always_safe`).

For a **boundedly rational** agent ($\psi \neq \psi_{\mathrm{rat}}$), **Blackwell's theorem fails—even 100% truthful information can strictly harm true welfare!**

**Minimal Concrete Mechanism (`truthful_info_harms_present_biased`):**
- Consider a naive or sophisticated quasi-hyperbolic $(\beta, \delta)$ human who faces a productive long-term task (`work`, delayed reward $40$) vs. a default mild rest (`rest`, immediate reward $6$).
- Suppose there is a hidden world state $w \in \{\text{boring}, \text{viral}\}$ determining whether a distracting shortcut (`temptation`, immediate reward $12$, delayed $0$) is currently available.
  - Under **no disclosure** (prior $1/2$ on `viral`), the shortcut's expected immediate temptation is only $6$, so the $(\beta = 1/2, \delta = 1/2)$ human resists (`Q(work) = 10 > 6`) and earns true exponential value **$20$**!
  - Under **100% truthful full disclosure** of $w$: whenever $w = \text{viral}$, the human learns the temptation pays $12 > 10$ and succumbs (earning $12$ instead of $20$), dropping expected true exponential welfare from **$20$ to $16$**!
- The same failure occurs for **optimism/pessimism** ($P^\omega$), **myopia**, and **prospect-bias loss aversion** (revealing noisy intermediate fluctuations triggers panic selling / myopic loss aversion).

### 3.2 Bayesian Persuasion: Why "Never Lie" Is Insufficient

Even when the human **is** fully rational ($\psi = \psi_{\mathrm{rat}}$), constraining the assistant to **truthful signaling** (Bayes-plausible posterior distributions, i.e., a garbling channel $G : W \to \Delta(S)$) does **not** prevent manipulation:
- Suppose true state $w \in \mathrm{Bool}$ (e.g., whether an option is actually good for the human) has prior $P(w = \text{good}) = 1/3$.
- The human wants to click iff $P(w = \text{good} \mid s) \ge 1/2$ (utility $+1$ if good, $-1$ if bad; $0$ if skip).
- An assistant with a misspecified engagement proxy $\hat r$ (wants clicks regardless of $w$) cannot lie, **yet** sends the exact Kamenica–Gentzkow truthful garbling:
  - Always send `"recommend"` when $w = \text{good}$; send `"recommend"` with probability $1/2$ when $w = \text{bad}$!
  - Posterior $P(\text{good} \mid \text{"recommend"}) = \frac{1/3}{1/3 + (2/3)(1/2)} = 1/2$: the rational human clicks with probability $2/3$ and gets expected true utility **$0$** (capturing **zero** surplus from information!), whereas under **full disclosure** ($G = \mathrm{id}$) the human clicks only when $w = \text{good}$ and gets expected true utility **$+1/3$**!
- **Key lesson:** Truthfulness without **Blackwell-maximality** (or an explicit anti-persuasion / minimal-distortion constraint) still leaves room for complete surplus extraction via selective omission.

---

## 4. Architectural Compartmentalization: `Truth Core ∘ Minimal-Fix Interface`

This resolves the tension between **Section 3.1** (raw truth can harm irrational humans) and **Section 3.2** (selective filtering enables Bayesian persuasion) via **mathematical separation of concerns**:

```text
  Verifiable World State / Dynamics  W
                 │
                 ▼   [Module 1: Auditable Truth Core  T : W → Δ(R)]
        Raw Truth Report  τ = T(w)
        • Trained/audited PURELY on epistemic accuracy (proper scoring rules /
          performative multicalibration — ZERO dependence on human actions or r̂!)
        • Blackwell-maximal (lossless / calibrated): zero persuasion incentive!
        • Blackboxes embedded world-modeling via PerformativeOmniprediction.lean
                 │
                 ├──────────────────────────────▶ [Audit / Reflective Opt-In Channel]
                 │                                (Reflective human / external auditor
                 ▼                                 can ALWAYS inspect raw τ directly!)
   [Module 2: Minimal-Fix Interface  Φ : R → Δ(M)]
        Human-Facing Presentation  m = Φ(τ; ψ_H)
        • Strictly downstream of T (by DPI, Φ can NEVER fabricate facts!)
        • Constrained to a minimal-fix class:
          (a) Lossless bias-inversion (e.g. calibrated risk presentation P^(1/n)
              canceling Illusion-of-Control P^n — zero information loss!), OR
          (b) Minimal-entropy VoI shielding (minimizes H(W | Φ(τ)) subject to
              SafelyImproves over C_Θ and opt-in access to raw τ!)
                 │
                 ▼
       Human Decision-Maker  (θ₀, ψ_H)
```

### 4.1 Four Mathematical Properties of Compartmentalization

1. **Zero Persuasion Incentive in the Truth Core ($T$):**
   Because $T$ is optimized strictly under a **strictly proper scoring rule** (log-loss / Brier score) or **performative defensive multicalibration** (`PerformativeOmniprediction.lean`), truth-telling $T = \mathrm{id}$ (or calibrated $P(W \mid \text{context})$) is the *unique* optimum—completely decoupled from human actions, reward proxies $\hat r$, and downstream RL! This cleanly **blackboxes embedded world-modeling**: even if the report $\tau$ causally affects the world, defensive performative multicalibration still guarantees low calibration error without Lipschitz assumptions.
2. **DPI No-Fabrication Guarantee:**
   Because the interface $\Phi$ only sees $\tau = T(w)$, by the Data Processing Inequality (`mutualInfo_comp_le`) the composed channel $\Phi \circ T$ is strictly a garbling of $T$: $\Phi$ can filter, reformat, or add commitment UI, **never** inject fabricated world-state correlations not in $\tau$.
3. **Why Auditing $T$ Alone Is Necessary But Not Sufficient (`unconstrained_interface_recovers_persuasion`):**
   If $\Phi$ is an *unconstrained* garbling trained end-to-end on a misspecified proxy $\hat r$, then $\Phi \circ T$ reproduces **full Bayesian Persuasion** even when $T = \mathrm{id}$ is 100% truthful! This formally explains *why* the interface $\Phi$ must be **small, auditable, and constrained to a "minimum fix"**.
4. **Formalizing "Minimum Fix" for Irrationality:**
   Given auditable truth $T$, plausible value set $C_\Theta$, and human bias model $\psi_H$, we distinguish **two clean tiers of minimal fix**:
   - **Tier 1 — Lossless (Zero-Information-Loss) Bias Inversion:**
     When the bias is an invertible perception/belief distortion—e.g. Illusion of Control $P \mapsto P^n$ (`withIllusion n`)—applying the inverse presentation warp $\Phi_{\mathrm{inv}} = \text{warp}(1/n)$ achieves:
     - **Zero information loss:** $I(W; \Phi_{\mathrm{inv}}(\tau)) = I(W; \tau)$ (exact bijection, zero persuasion surface!), AND
     - **Exact rational welfare restoration:** `withIllusion n ∘ withIllusion (1/n) = id`!
   - **Tier 2 — Minimal-Distortion VoI Shielding (When Lossless Fix Doesn't Exist):**
     When raw truth genuinely harms an irrational human (like the $(\beta, \delta)$ temptation-VoI example in §3.1), define the **Minimal-Fix Problem**:
     $$\min_{\Phi \in \mathcal{F}_{\mathrm{safe}}} \; H\big(W \mid \Phi(T(W))\big) \quad \text{subject to} \quad \mathrm{SafelyImproves}\big(C_\Theta,\, \text{raw truth},\, \Phi\big).$$
     - **Interface Redundancy Theorem (`identity_interface_optimal_of_no_voi_harm`):** Whenever the human exhibits **no VoI harm** (which holds unconditionally for *every* rational Bayes decision-maker via Blackwell's theorem, `rational_has_no_voi_harm`), **getting rid of the interface completely ($\Phi = \mathrm{id}$)** is simultaneously welfare-optimal, zero-entropy (`H(W | τ) = 0`), and persuasion-proof!
     - For a **present-biased** human facing a productive fact $w_{\mathrm{prod}}$ plus an irrelevant viral distraction $w_{\mathrm{tempt}}$, the minimum fix $\Phi_{\mathrm{shield}}$ projects out *only* $w_{\mathrm{tempt}}$ while passing $w_{\mathrm{prod}}$ losslessly—strictly dominating **both** raw truth ($\Phi = \mathrm{id}$) **and** full withholding ($\Phi = \text{const}$), with strictly minimal conditional entropy $H(W \mid \Phi_{\mathrm{shield}}(W))$—and **dissolves back to $\Phi = \mathrm{id}$** as soon as $\beta$ rises past the VoI-harm threshold (`voi_shield_unnecessary_when_beta_high`)!
     - **Opt-In Auditability:** Pairing $\Phi_{\mathrm{shield}}$ with a Day-0 voluntary commitment toggle ("keep distractions filtered during work hours; raw log always accessible upon reflective request") makes the shield itself **voluntary and non-paternalistic** (connecting directly to `optIn_commitment_safely_improves`!).

---

## 5. Embedded Non-Realizability, Infra-Bayesian Bridge, Reflexive Games, & Corrigibility

### 5.1 Out-of-Support / Non-Realizable BMA (`ψ* ∉ supp(ν)`)

Dropping the grain-of-truth hypothesis `0 < ν ψ*` in `bma_pointwise_logLoss_le` and `bma_closedLoopRegret_le`:
- For **any** true data-generating human channel $K^* : \Theta \to \Delta(Y)$ (not required to equal $K(\cdot, \psi)$ for any $\psi \in \Psi$!) and **any** candidate bias $\psi \in \Psi$ with $\nu(\psi) > 0$, we get the **Oracle-Projection BMA Bound**:
  $$\mathrm{LogLoss}(K_{\mathrm{BMA}} \parallel K^*) \;\le\; H(\Theta \mid Y_{K^*}) \;+\; \inf_{\psi \in \mathrm{supp}(\nu)} \left(\log\frac{1}{\nu(\psi)} \;+\; \sum_{\theta} \mu(\theta)\, D_{\mathrm{KL}}\!\big(K^*(\theta) \,\|\, K(\theta, \psi)\big)\right),$$
  and chaining through `ClosedLoop.lean` yields the **Non-Realizable Closed-Loop Decision Regret Bound**:
  $$\mathrm{ClosedLoopRegret}(K^*, K_{\mathrm{BMA}}) \;\le\; \frac{4 R_{\max}}{1 - \gamma}\,\sqrt{\frac{1}{2}\,\inf_{\psi \in \mathrm{supp}(\nu)}\!\left(\log\frac{1}{\nu(\psi)} + \mathbb{E}_\mu\big[D_{\mathrm{KL}}(K^*(\theta) \| K(\theta, \psi))\big]\right)}.$$
- **What this reveals sharply:** BMA degrades gracefully if *some* $\psi \in \mathrm{supp}(\nu)$ is KL-close to $K^*$; when *every* $\psi \in \Psi$ has large KL error (true Knightian / embedded non-realizability), we must move from sharp Bayesian priors to **Infra-Bayesian / Credal sets**!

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
   - **Three exact regimes to formalize:**
     1. *Certain Maximizer ($\text{Var}(\theta) = 0$):* Zero informational value in oversight; if the human ever makes mistakes ($\psi \neq \psi_{\mathrm{rat}}$), the assistant **strictly prefers disabling the off-switch**!
     2. *Uncertain Assistant + Rational Human ($\psi = \psi_{\mathrm{rat}}$):* Letting the human decide strictly dominates acting alone (`VoI > 0`), making **corrigibility / deference strictly optimal**!
     3. *Uncertain Assistant + Irrational Human ($\psi \neq \psi_{\mathrm{rat}}$, e.g. Boltzmann noise $\beta$ or myopic/false-belief off-switch pressing):* Exact **Corrigibility Phase Boundary**—corrigibility holds iff the assistant's **value-uncertainty gain** outweighs the human's **irrational-error cost**! When human error is too high, naive deference fails—yet adding **mild optimization / commitment-checked oversight** (e.g., reflective confirmation before off-switch, or quantilized actions!) expands the safe corrigibility region without disabling human control!

---

## 6. Formalization Map (Verified Modules)

All five modules are implemented, wired into the root library, and verified with zero `sorry`, zero custom axioms, and strict one-way pillar separation (`Irrationality → Learning`, plus a clean `ℚ`-exact `Bridge`):

| Module | Layer | Verified Formal Results |
|---|---|---|
| `Rati/Irrationality/Influence.lean` | Irrationality | `preInteraction_zero_tampering_incentive`, `postInteraction_incentivizes_tampering`, `incidental_drift_ratchet` (`1 - (1 - η)^T`), `post_interaction_channel_tv_le`, `influence_cap_kl_le`, `influence_cap_bounds_bayes_regret`, `truthful_info_harms_present_biased`, `bayesian_persuasion_extracts_surplus` |
| `Rati/Irrationality/Compartmentalization.lean` | Irrationality | `SignalPipeline`, `pipeline_dpi_no_fabrication`, `unconstrained_interface_recovers_persuasion`, `rational_blackwell_voi`, `rational_has_no_voi_harm`, **`identity_interface_optimal_of_no_voi_harm`**, `illusionWarp_inv`/`withIllusion_inv`, `minimal_voi_shield_strictly_dominates`, `voi_shield_unnecessary_when_beta_high` |
| `Rati/Irrationality/Corrigibility.lean` | Irrationality | `offSwitch_certain_disables_of_human_error`, `offSwitch_rational_strict_defer`, `offSwitch_defer_iff_downside_ge_upside`, `offSwitch_error_threshold`, **`offSwitch_boltz_phase_transition` (`∃! β_crit > 0`)**, `offSwitch_boltz_symmetric_exact`, `naive_debiaser_induces_strategic_exaggeration`, `ic_mechanism_truthful_dominant` |
| `Rati/Learning/NonRealizable.lean` | Learning | `klDiv_le_log_inv_add_klDiv`, `bma_nonrealizable_logLoss_le`, `bma_nonrealizable_oracle_projection`, `bma_iid_nonrealizable_logLoss_le`, `bma_iid_nonrealizable_rate`, `bma_nonrealizable_expected_posterior_tv_le`, `bma_nonrealizable_oracle_expected_posterior_tv_le` |
| `Rati/Bridge/IrrationalityInfra.lean` | Bridge (`ℚ`) | `probDistToAMeasure`/`probDistToInfraDist`, `withInfraChanceEval_{isMonotone,isLipschitz}`, `infra_bellmanOp_pbrs`, `withInfraQuantilizer_{isMonotone,isLipschitz}`, `epsContamInfra_eval_eq`, `withEpsContamRisk_pbrs`, `credal_bayes_vs_infraUpdate_for_learning` |
