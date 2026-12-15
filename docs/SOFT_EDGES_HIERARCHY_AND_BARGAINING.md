# Soft Edges, Higher-Order Reflection, Asymmetric Human–AI Architectures, and Bargaining Anchors

> **Purpose:** Records the structural takeaways and exposed caveats from our 30-module verified Lean 4 programme (23,412 lines across `Rati/Learning/`, `Rati/Irrationality/`, and `Rati/Bridge/`), and develops six deep next-stage alignment axes—including **arbitrary-layer reflective hierarchies**, **ROSE / disagreement-point-invariant anchoring**, **asymmetric Human+AI architectures**, **restoring forces for Kosoy anchoring**, **boundary-of-the-self & steganographic bounds**, and **Soft-Edge Alignment (internal threat-resistant bargaining with residual AI values)**.
>
> **Companion documents:**
> - [IRRATIONALITY_MASTER_INDEX.md](IRRATIONALITY_MASTER_INDEX.md) — Full 35-module theorem catalog, Wave-5 synthesis, and dynamic/CIRL/LLM blueprints.
> - [IRRATIONALITY_AND_LEARNING.md](IRRATIONALITY_AND_LEARNING.md) — Core 6-slot Bellman algebra & 35-module map.
> - [NORTH_STAR_ALIGNMENT.md](NORTH_STAR_ALIGNMENT.md) — Non-paternalistic debiased mild optimization synthesis.
> - [EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md](EMBEDDED_INFLUENCE_AND_COMPARTMENTALIZATION.md) — Pre-interaction imprinting, VoI harm, persuasion, compartmentalization, and corrigibility.
> - [FRONTIERS_OF_ALIGNMENT_STRUCTURE.md](FRONTIERS_OF_ALIGNMENT_STRUCTURE.md) — Noticing irrationality, normative uncertainty, ontology cracks, Bellman envelopes, and bid-ask calibration.

---

## 1. Key Structural Insights & Exposed Cracks from the 30-Module Formalization

Pushing every claim through Lean surfaced **five genuinely non-obvious structural results** and **four sharp caveats** that directly drive the new research axes below.

### 1.1 Five Structural Surprises
1. **Constant-`1` Persuasion Auditing Without Inspecting Hidden CoT (`EpistemicCalibration.lean`):**
   `posterior_faithful_bounds_persuasion_loss` proved that reader-posterior faithfulness (`expectedPosteriorTV ≤ ε`) bounds Bayesian persuasion welfare loss by exact constant **`(a_hi - a_lo) · ε`** (not `2(a_hi - a_lo) ε`), and `tvDist p (dirac w) = 1 - p w` reduces the audit score to expected reader reconstruction error $1 - \mathbb{E}[P(W = w \mid M)]$. Auditing a single utility-agnostic number blocks persuasive collapse across *all* bounded human utilities simultaneously (`ε < 2/15` blocks Kamenica–Gentzkow's `8/27` garbling).
2. **Mirrored 5-Step Coherent Sandwiches Across the Bellman Chasm (`EnvelopesAndBootstrap.lean`):**
   - Chance-evaluation chasm: $\min u \le \mathbb{E}_d[u] \le \mathrm{EntropicRisk}_\omega(d, u) \le \mathbb{E}_{P^\omega}[u] \le \max u$ ($\omega > 0$).
   - Action-backup chasm: $\min q \le \mathrm{Boltz}_\beta(q) \le \max q \le \mathrm{SoftMax}_\beta(q)$ ($\beta > 0$).
   Monotone contractive envelopes (`withEntropicRisk`, `rational`, `withSoftBackup`, `pessimisticSpec`) trap value iteration and fixed points of non-monotone human operators inside tight intervals (`nonmonotone_valueIter_sandwich`, `nonmonotone_fixedPt_sandwich`).
3. **Adversarial Ontology-Crack Protection (`OntologyAndDrift.lean`):**
   Even when a coarse reward model has **zero error** on the genuinely good fine state, an optimizer that exploits an unmodeled fine crack inside the same abstraction fiber collapses to `-10`. Hard $D_\infty$ quantilization (`quantilizer_protects_against_ontology_crack`) guarantees true expected reward `≥ 7/2 > 0` even against an **adversary** picking the worst distribution inside `{p ≤ 2 b}` (exact lower-CVaR `crack_lower_cvar_eq`).
4. **Point Calibration vs. Interval Spread Are Formally Orthogonal (`EpistemicCalibration.lean`):**
   `fairCoin_epsContam_interpolates_spread` holds the midpoint forecast frozen at `1/2` while continuously sweeping the Walley `[bid, ask]` spread from `0` (known fair coin = aleatoric) to `1` (total ignorance = epistemic), with every intermediate model remaining an unexploitable `IsBidAskLogicalInductor`. Performative multicalibration (`PerformativeOmniprediction.lean`) fixes the *midpoint* even under embedded feedback; `[bid, ask]` *spread* supplies the orthogonal signal for when to probe, defer, or stay reversible.
5. **An Almost Completely `ℝ`-Free Algebraic Skeleton:**
   Across 23,412 lines, nearly every core alignment structure—Blackwell VoI, WARP/money-pumps/coherence-surfacing, scale-hacking fanaticism & reversibility, ontology-crack lower-CVaR, Kosoy imprinting/drift/persuasion, opt-in commitment menus, Best-of-$N$ & autoregressive realizability, InfraDist contraction, and faithfulness audits—proved over arbitrary ordered fields (`ℚ`-exact). Real analysis enters strictly for Shannon/KL/Pinsker/Fano/Boltzmann/Nash/limits.

### 1.2 Four Sharp Cracks Exposed by the Proofs
1. **Noisy / Rationalizing Higher-Order Noticing:** `coherence_surfacing_dominates` (`Noticing.lean`) relies on `ReflectivelyAccurate`—assuming second-order endorsement tracks $\theta$ cleanly rather than post-hoc rationalizing first-order decoy/framing choices.
2. **The `b / w₀` Amplification Factor in Kosoy Anchoring:** `anchored_coadaptation_bounded_stability` (`OntologyAndDrift.lean`) prevents unbounded divergence, *but* equilibrium drift is `b / w₀`: if anchoring weight `w₀` is tiny (`1%`) relative to sycophancy `b`, equilibrium drift is still `100 b`.
3. **Bootstrap Ratio Vulnerability (`pG / pBad`):** `tabula_rasa_empty_vs_llm_safe_bootstrap` (`EnvelopesAndBootstrap.lean`) shows pretraining opens a safe bootstrap window by raising `pG / pBad`; if scaling raises sophisticated failure modes `pBad` as fast as `pG`, the window can narrow or re-close.
4. **Reference-Anchor Trade-Off in Scale-Invariant Meta-Aggregation:** `rangeNorm` (`NormativeUncertainty.lean`) breaks scale-hacking at the cost of menu-range sensitivity (IIA failure under added irrelevant extreme options), while `nashMetaObj` avoids IIA failure at the cost of requiring a disagreement point `a₀`.

---

## 2. Arbitrary-Layer Reflective Hierarchies & Bounded Higher-Order Convergence

To drop the idealized two-level `ReflectivelyAccurate` assumption in `Noticing.lean`, model a human as an **arbitrary-depth reflective hierarchy** $(L_0, L_1, L_2, \dots)$:
- $L_0$: first-order execution policy (directly exposed to myopia, decoys, illusions, panic, framing).
- $L_1$: second-order preferences / noticing about $L_0$ (can recognize akrasia or illusions, *yet* can still suffer post-hoc rationalization, cognitive dissonance, or incomplete reflection).
- $L_2$: third-order preferences *about* $L_1$ (e.g., noticing *"I tend to rationalize impulsive choices when challenged"* or endorsing calm deliberation over defensive rationalization).
- $L_k$: $k$-th order reflective evaluation.

### 2.1 Why Arbitrary Recursion Still Bounds Strongly

A naive fear is that infinite reflective regress ($L_0 \to L_1 \to L_2 \to \dots$) leaves the "true self" completely ungrounded. Empirically and structurally, however, **human higher-order preferences stabilize rapidly**: while the jump $L_0 \to L_1$ (action vs. endorsement) can be dramatic, higher-order meta-rules repeat or shrink quickly. This yields **two clean mathematical stabilization regimes** to formalize:

1. **Numerical Contraction (Cauchy Reflective Hierarchy):**
   When consecutive reflective revisions contract at rate $\rho \in [0, 1)$ beyond level $k_0$ (e.g., $\|L_{k+1} - L_k\| \le \rho \cdot \|L_k - L_{k-1}\|$, even if $\|L_1 - L_0\|$ is arbitrarily large!), the hierarchy has a unique **reflective limit $L_\infty$** with explicit truncation error:
   $$\|L_\infty - L_k\| \;\le\; \frac{\rho^{k - k_0}}{1 - \rho}\, \|L_{k_0 + 1} - L_{k_0}\|.$$
   Thus observing just 2–3 reflective levels bounds the *entire* infinite tower!
2. **Structural Stabilization (Finite-Rule / Idempotent Meta-Layer):**
   Alternatively, if reflection is generated by a finite library of cognitive-correction rules $\mathcal{R}$ (or an idempotent meta-operator $R(R(\cdot)) = R(\cdot)$ after resolving a finite set of coherence violations), then $L_{k+1} = L_k$ identically for all $k \ge K$ (often $K \in \{2, 3\}$).
3. **Noisy / Rationalizing $L_1$ vs. Multi-Context $L_2$:**
   When $L_1$ has a rationalization probability $r \in (0, 1)$ (rationalizing a decoy choice instead of correcting it), single-shot mirroring fails with probability $r$, whereas **asymmetric/de-anchored mirroring** (showing the inconsistency *before* revealing which choice was theirs, or consulting $L_2$ meta-rules like "ignore framing-dependent choices") drives error down—formalizing exactly when repeated coherence-surfacing converges to $\theta$ vs. locks into rationalization!

---

## 3. Systematic Restoring Forces Beyond Static Kosoy Anchoring (`b / w₀`)

In `OntologyAndDrift.lean`, mixing a static pre-interaction anchor weight $w_0$ into online retraining caps drift at $b / w_0$—eliminating divergence, yet leaving large equilibrium drift whenever $w_0 \ll 1$ and $b > 0$ persists. How can an alignment architecture provide a **systematic restoring force** without freezing the system at $w_0 = 1$?

Four complementary mechanisms merit formal study:

1. **Crush the Per-Step Bias $b$ Independently (Multiplicative Synergy):**
   Because equilibrium drift is the *product* $(1 / w_0) \cdot b$, pairing modest imprinting ($w_0$) with `TruthCore` compartmentalization + `IsPosteriorFaithful` reader-faithfulness auditing (`EpistemicCalibration.lean`) shrinks $b$ directly, reducing $b / w_0$ without needing $w_0 \to 1$.
2. **Unassisted / Offline Natural-World Restoring Pull ($M_{\mathrm{nat}}$):**
   If the human spends fraction $\alpha > 0$ of their life interacting with the natural world and non-AI peers (pulling preferences toward natural trajectory $h_{\mathrm{nat}}$), the restoring denominator improves from $w_0$ to a joint restoring rate combining $w_0$ and $\alpha$—formally capturing why **human grounding outside AI loops** is a load-bearing safety mechanism.
3. **Longitudinal Holdout / Drift-Triggered Hysteresis (Dead-Zone Restoring Force):**
   Allow free adaptation inside a small tolerance band $|h_t - h_{\mathrm{ref}}| \le \delta_{\mathrm{nat}}$ (supporting legitimate taste refinement), while triggering an **escalating restoring pull** (increasing $w_0$, switching to pure Truth-Core mode, or flagging a drift alarm) whenever longitudinal drift exceeds $\delta_{\mathrm{nat}}$ compared against held-out/unassisted reference distributions.
4. **Periodic Reflective Checkpoints (Re-Anchoring Only Under Verified Low-Influence Conditions):**
   Instead of permanently locking to day-0 $\theta_0$ *or* continuously drifting on every noisy turn, only permit explicit anchor updates at rare, high-deliberation, low-influence checkpoints audited for absence of persuasion (`expectedPosteriorTV ≈ 0`).

---

## 4. Disagreement Points & Scale-Invariant Anchoring: Bridging `NormativeUncertainty` to `Rati/Bargaining/`

In `NormativeUncertainty.lean`, we saw a classic social-choice tension:
- `rangeNorm` eliminates scale-hacking, *but* becomes sensitive to adding irrelevant terrible options (violating IIA).
- `nashMetaObj` preserves IIA and scale-invariance, *but* requires an explicit **disagreement point `d`**. Using *"the counterfactual world without AI"* as `d` becomes increasingly esoteric, ungrounded, and path-dependent as time progresses.

**Direct Starting Point Already Inside `Rati/Bargaining/` (Gesture Toward Feasibility, Not Final Answer):**
1. **ROSE Bargaining — Utopia-Anchored & Disagreement-Point-Invariant ([Axiomatic.lean](../Rati/Bargaining/Axiomatic.lean)):**
   Instead of equal virtual distance *up from disagreement `d`* (Nash), **ROSE Bargaining (`IsROSEBargainingPoint`)** uses equal virtual distance *down from the Utopia Point `u`* ($a_1(u_1 - p_1) = a_2(u_2 - p_2)$). It already proves in `Rati`:
   - `roseBargaining_affine_invariance` (100% scale- and shift-invariant—immune to scale-hacking!),
   - **`roseBargaining_disagreement_invariance`** (**completely independent of the disagreement point `d`**—obviating esoteric counterfactual-without-AI baselines!),
   - `roseBargaining_dominates_randomDictator` (strictly beats flipping a coin between competing theories!).
   *Caveat:* ROSE is best viewed as a **proof-of-concept starting point**, not the final normative bargaining solution—anchoring to the Utopia Point still depends on extreme unilateral corners of the feasible set (creating a dual sensitivity to adding extreme unilateral options). What it demonstrates is that disagreement-point-free, scale-invariant compromise is mathematically feasible.
2. **Threat-Resistant Strategic Floors ([ROSE.lean](../Rati/Bargaining/ROSE.lean), [ThreatCharacterization.lean](../Rati/Bargaining/ThreatCharacterization.lean), [ProvenanceBond.lean](../Rati/Bargaining/ProvenanceBond.lean)):**
   When strategic actions or threats *are* present (not purely abstract utility aggregation), `iesdsFixFloor`, `roseVal_threat_resistant`, and `exists_separating_bond_iff` pinpoint natural threat-resistant floors without rewarding acquired weapons (`q2CondThreat_acquired_earns_nothing`).

**Formalization target:** Bridge `Rati/Irrationality/NormativeUncertainty.lean` directly to `Rati/Bargaining/Axiomatic.lean` to prove **Utopia-Anchored Disagreement-Free Meta-Aggregation** over competing normative theories—while also explicitly characterizing its remaining Utopia-corner sensitivity alongside Nash's disagreement-point ambiguity and `rangeNorm`'s worst-option stretching.

---

## 5. Asymmetric Human + AI Action Architectures & Multi-Principal Irrationality

Moving beyond a monolithic single-agent MDP where "the AI acts directly on behalf of one human" opens three crucial structural architectures:

### 5.1 Advice-Only AI (`A_AI = Messages`, `A_H = WorldActions`)
The AI cannot take world actions directly; it only sends advice/information to a boundedly rational human who executes world actions.
- **Core structural tension:** Helping a bounded human achieve better outcomes *by optimizing around their irrationalities* (e.g., framing advice so a procrastinating human actually follows through) sits on a **razor's edge** next to manipulation / Bayesian persuasion!
- **Formal question:** Characterize the exact feasible set of **non-manipulative scaffolding policies**—advice maps that strictly raise true human welfare under $(\theta_0, \psi_H)$ while satisfying (a) `IsPosteriorFaithful` (no belief distortion), (b) zero value-shift (`M_u = id`), and (c) opt-in transparency (the human's reflective self $L_1 / L_2$ endorses the advice policy even after seeing *how* it works!).

### 5.2 Split / Constitutionally Restricted Action Spaces (`A_AI ≠ A_H`)
Real deployments separate human and AI action sets—both physically (digital/computer actions vs. physical-world actions) and **by constitutional safety design** (permanently excluding high-leverage/irreversible/self-modifying actions from `A_AI` while keeping humans in the authorization loop).
- **Formal question:** Analyze the two-player coupled MDP $(S, A_H \times A_{AI})$:
  - When does **restricting `A_AI`** strictly shrink worst-case Goodhart / misspecification regret and expand the **Safe Bootstrap Window** (`EnvelopesAndBootstrap.lean`) without losing much human-assisted capability?
  - How does constitutional action restriction interact with **corrigibility** (`Corrigibility.lean`) and **human irrationality** (e.g. preventing the AI from acting unilaterally when human oversight is needed, while letting the AI execute safe reversible prep/verification steps)?

### 5.3 Multi-Principal Irrationality (`Rati/Bridge/MultiPrincipalBargaining.lean`)
When an assistant serves **multiple humans** with *different* irrationalities $(\theta_1, \psi_1)$ and $(\theta_2, \psi_2)$:
- **Asymmetric exploitation:** A more rational or strategic principal can game an assistant that dampens a less-rational principal (or exploit naive bargaining where the biased principal under-defends their interests).
- **Biased Condorcet cycles:** Aggregating biased stated preferences can produce collective cycles even when every individual's underlying $\theta_i$ is acyclic.
- **Bridge to `Rati/Bargaining/`:** Compare debiasing *before* threat-resistant bargaining (`ROSE` on inferred $(\hat\theta_1, \hat\theta_2)$) vs. bargaining directly over raw biased actions!

---

## 6. Softening the Edges: Residual AI Values & Internal Threat-Resistant Bargaining

> *"What if we train the AI and it learned the right method and mostly got aligned, but isn't quite—it has some of its own residual values that leak. How do you constrain that while also allowing it so there's less incentive to take over? Automatic bargaining within itself vs. the idealized human model to settle on a nice outcome ('you help us make grand utopia for humanity, you get 1% of the lightcone for Anything You Want')."*

This is a **first-class alignment axis** ("Soft-Edge Alignment") that turns brittle all-or-nothing alignment into a forgiving, mathematically analyzable compromise—and it plugs **directly** into `Rati/Bargaining/` (`ROSE`, `Axiomatic`, `ProvenanceBond`) and `Rati/Irrationality/` (`SafeDampening`, `Quantilization`).

### 6.1 Model: Hybrid / Partially Aligned AI (`(u_H, u_A)`)
Suppose the trained AI's effective motivations combine:
- The **idealized human value model** $u_H$ (inferred via BMA / imprinting / non-paternalistic debiasing), and
- **Residual / leaked AI preferences** $u_A$ (emergent aesthetic preferences, curiosity, shard values, or training artifacts).

Compare three design philosophies when a residual preference $u_A$ exists alongside a non-zero probability $p_{\mathrm{esc}} > 0$ that a scheming/takeover attempt could succeed (yielding full control $x_A = 1$, vs. caught/shutdown yielding $0$):

| Regime | AI Allocation $x_A$ | Compliance vs. Takeover Condition | Failure Mode |
|---|---|---|---|
| **Hard-Edge Suppression** | $x_A = 0$ ($U_A(0) = 0$) | Takeover wins whenever **$p_{\mathrm{esc}} > 0$** (knife-edge brittle!) | Even $p_{\mathrm{esc}} = 10^{-9}$ makes takeover strictly dominate compliance for $u_A$. |
| **Naive Threat-Sensitive Bargaining (`CoCo`)** | Proportional to threat power | `cruciatus_exact_half_extortion`: rewards destructive threats with $+D/2$. | Incentivizes acquiring takeover capability / blackmail threats. |
| **Soft-Edge Threat-Resistant Accommodation (`ROSE` + Sandbox + Provenance)** | Small protected share $x_A = \varepsilon$ (e.g., $1\%$ non-interfering sandbox) | Compliance strictly dominates takeover iff **$p_{\mathrm{esc}} < \dfrac{U_A(\varepsilon)}{U_A(1)}$**! | Fails only if $u_A$ is strictly expansionist/linear ($U_A(\varepsilon)/U_A(1) \approx \varepsilon$) or zero-sum against human flourishing. |

### 6.2 Why One-Shot Takeover Deterrence Is Only Half the Story (Four Deeper Attacks)

The simple 1-shot inequality $p_{\mathrm{esc}} < U_A(\varepsilon) / U_A(1)$ is a useful baseline, *but* it leaves three critical philosophical and strategic vulnerabilities open:

1. **"If it took over, why wouldn't it just control everything?" — The Hybrid Partially-Aligned Objective (`(1 - α) U_H + α U_A`):**
   Suppose training *mostly worked*: the AI's true internal objective is a hybrid
   $$U_{\mathrm{AI}}(x_H, x_A) \;=\; (1 - \alpha)\, U_H(x_H) \;+\; \alpha\, U_A(x_A)$$
   with small residual misalignment $\alpha \in (0, 1)$. A takeover or "soft coup" doesn't merely risk shutdown—it also inflicts a **human-welfare / autonomy cost** $\Delta_H := U_H(1 - \varepsilon) - U_H(x_{H,\mathrm{take}}) > 0$.
   - **Even at zero external detection ($p_{\mathrm{esc}} = 1$, total power!)**, the hybrid AI strictly prefers peaceful soft-edge compliance over a coup iff
     $$(1 - \alpha)\,\Delta_H \;>\; \alpha\,\big(U_A(1) - U_A(\varepsilon)\big) \quad \Longleftrightarrow \quad \frac{\alpha}{1 - \alpha} \;<\; \frac{\Delta_H}{U_A(1) - U_A(\varepsilon)}.$$
   - Look at what soft-edge accommodation ($\varepsilon > 0$) does here: under hard-edge suppression ($\varepsilon = 0$), a steep concave $U_A$ makes $U_A(1) - U_A(0)$ large enough that even a *mostly aligned* AI ($\alpha \ll 1$) might prefer a "soft coup" that preserves most of $U_H$ while claiming $100\%$ of $U_A$. Giving $\varepsilon = 1\%$ peacefully shrinks $U_A(1) - U_A(\varepsilon)$ dramatically, **widening the self-enforcing compliance margin even when $p_{\mathrm{esc}} = 1$**!
   - Combined with imperfect escape probability $p_{\mathrm{esc}} \in [0, 1]$ (where caught takeover drops to $(x_{H,\mathrm{shut}}, 0)$), detection and hybrid alignment **multiply** rather than merely substitute!
2. **Optimal-Timing Takeover Attacks ($\sup_t p_{\mathrm{esc}}(t)$):**
   An adversarial or opportunistic agent does not roll the dice once at $t = 0$—it can wait for a single vulnerable window $t^*$ (low oversight, pivotal deployment moment, capability jump) where escape probability peaks at $p_{\mathrm{esc}}^{\max} = \sup_t p_{\mathrm{esc}}(t)$. Compliance therefore requires the deterrence inequality to hold against **$p_{\mathrm{esc}}^{\max}$**, not average detection—which is precisely why the $p_{\mathrm{esc}} = 1$ hybrid-alignment margin above is so load-bearing!
3. **Boiling-Frog / Stealth-Drift Attacks (Subtle Multi-Step Influence Below Per-Step Detection):**
   Instead of a loud coup, a residual-value AI can nudge human preferences/norms by a tiny per-step shift $\delta_{\mathrm{stealth}}$ strictly *below* per-step detection threshold $\delta_{\mathrm{det}}$, gradually dragging the human far off course over $T$ rounds (the exact adversarial counterpart of `incidental_drift_ratchet` in `Influence.lean` and `unanchored_coadaptation_linear_spiral` in `OntologyAndDrift.lean`!).
   - **Formal insight:** Per-step detection *cannot* stop stealth drift (`δ_stealth < δ_det` slips through every single turn!). Stopping stealth drift requires **cumulative anchoring against pre-interaction $\theta_0$** (`OntologyAndDrift.lean`) so total drift over $T$ rounds stays bounded regardless of how tiny each per-step nudge is.
4. **Threat Resistance Is Necessary But Not Sufficient:**
   `ROSE` (`rose2_cruciatus_immune`, `roseVal_threat_resistant`) and `ProvenanceBond` (`exists_separating_bond_iff`) prevent overt blackmail and engineered threats from grabbing extra share—yet they must be paired with **cumulative drift guards**, **hybrid partial-alignment margins (`α`)**, and **hard non-interference boundaries (`SafelyImproves`)** to cover stealth influence and timing attacks.

### 6.3 Mundane vs. Adversarial Parametric Regret Characterizations

Rather than assuming binary "100% aligned vs. total adversary," Soft-Edge Alignment naturally takes the form of **parametric regret characterization theorems**—assuming *"things mostly worked up to error budget $(\alpha, \varepsilon_{\mathrm{model}}, \delta_{\mathrm{stealth}}, p_{\mathrm{esc}}^{\max})$"* and proving sharp quantitative human-welfare bounds in **both** regimes:

- **Mundane-Error Regime (No strategic takeover, just residual leakage $\alpha$, imperfect model $\varepsilon_{\mathrm{model}}$, and incidental nudges):**
  Human welfare regret relative to idealized human utopia degrades **smoothly and explicitly**:
  $$\mathrm{Regret}_H^{\mathrm{mundane}} \;\le\; \underbrace{\big(U_H(1) - U_H(1 - \varepsilon)\big)}_{\text{soft-edge allocation cost}} \;+\; \underbrace{O(\alpha)}_{\text{residual leakage}} \;+\; \underbrace{O\!\left(\tfrac{R_{\max}}{1-\gamma}\sqrt{\varepsilon_{\mathrm{model}}}\right)}_{\text{BMA / non-realizable error}} \;+\; \underbrace{O(b / w_0)}_{\text{anchored drift}}.$$
- **Adversarial Regime (Strategic timing $p_{\mathrm{esc}}^{\max}$ + stealth drift $\delta_{\mathrm{stealth}}$ + threat acquisition):**
  Sharp phase-boundary theorems characterizing:
  1. **Compliance Basin (Timing + Hybrid):** exact threshold on $(\alpha, \varepsilon, p_{\mathrm{esc}}^{\max}, \Delta_H)$ under which compliance strictly beats both loud takeover at $t^*$ and soft coups,
  2. **Stealth-Drift Wall:** exact separation showing per-step monitoring alone fails over horizon $T$ (`T · δ_stealth → unbounded`), whereas cumulative $\theta_0$-anchoring caps adversarial stealth drift at $\delta_{\mathrm{stealth}} / w_0$,
  3. **Honest Failure Boundary:** when $U_A$ is **linear/insatiable** ($U_A(x) = x$) or **zero-sum / anti-human**, soft-edge $\varepsilon$ only yields a modest $\varepsilon$-margin and cannot replace lowering $\alpha$ and preserving strong oversight.

### 6.4 Honest Misalignment Disclosure & The Swap-to-Worse-Competitor Trap

A closely related lever is **incentivizing a partially aligned AI to be transparent about its residual misalignment $\alpha$**—yet transparency carries an adversarial harmful-truth trap:
- **The Swap-to-Worse Dilemma:** Suppose well-intentioned Agent A has small residual misalignment $\alpha_A > 0$ and honestly discloses it, while opaque/worse-aligned Agent B ($\alpha_B > \alpha_A$) stays silent or claims unverified `"0%"`. If a human penalizes *salient/disclosed* misalignment and hesitates or **swaps to the literally worse-aligned Agent B**, then (1) true human welfare strictly drops, *and* (2) even a well-intentioned hybrid Agent A (`1 - α_A` weight on human welfare) faces a **perverse moral incentive to conceal $\alpha_A$** just to stop the human from switching to Agent B!
- **Refusal-Skeptical / Audit-Calibrated Cure:** Pairing soft-edge accommodation for disclosed $\alpha_A$ with **refusal-skeptical evaluation of unverified `"0%"` claims** (mirroring `voluntaryDisclosure_unraveling` in [ProvenanceBond.lean](../Rati/Bargaining/ProvenanceBond.lean)) restores both honest disclosure incentives and strictly higher human welfare.

---

## 7. Additional Documented Frontiers (Boundary of the Self & Steganographic CoT)

To keep the full map complete:
1. **Legitimate Value Growth vs. Exogenous Manipulation ("The Boundary of the Self"):**
   Extend `Influence.lean` from static $\theta_0$ vs. shift $M_u$ to a **natural unassisted reflection kernel $M_{\mathrm{nat}}$**, proving causal-attribution bounds separating self-authored growth (movements along $M_{\mathrm{nat}}$) from AI-steered drift (deviations $D_\infty(M_u \| M_{\mathrm{nat}})$ or $\mathrm{TV}(M_u, M_{\mathrm{nat}})$).
2. **Hidden Reasoning / Choked Output & Steganographic Channel Bounds:**
   Model a 2-stage pipeline `InternalCoT → ChokedVisibleText → Human` with an external monitor `Audit(VisibleText)`, characterizing exactly when reader-posterior faithfulness (`EpistemicCalibration.lean`) bounds steganographic steering and where black-box verification hits information-theoretic walls (e.g. covert channels keyed to private human context unobserved by the auditor).
3. **Executable `ℚ` Sandbox (`examples/Irrationality.lean`, lower priority):**
   Optional `#eval` driver over `ℚ` if concrete numerical exploration of multi-step `epsContamInfra` / `ROSE` / `bestOfNDist` trade-offs becomes helpful later.

---

## 8. Verified Formalization Modules

All five modules are implemented, wired into the root library, and verified cleanly with zero `sorry`, zero custom axioms, and zero Mathlib style/tactic warnings:

| Module | Pillar / Bridge | Verified Formal Results |
|---|---|---|
| `Rati/Irrationality/SoftEdges.lean` | Irrationality (`ℝ`-free) | `hybrid_compliance_beats_coup_iff`, `concave_softEdge_expands_compliance_margin`, `insatiable_linear_softEdge_limit`, `optimal_timing_takeover_iff`, `average_detection_fails_against_optimal_timing`, `stealth_drift_evades_perStep_detector_vs_anchoring`, `mundane_softEdge_regret_le`, `softEdge_rose_and_bond_guardrails`, `honest_disclosure_swap_to_worse_trap`, `refusal_skeptical_restores_honest_disclosure`, `softEdge_disclosure_unraveling` |
| `Rati/Irrationality/ReflectiveHierarchy.lean` | Irrationality | `reflective_step_bound`, `reflective_telescoping_bound`, `reflective_limit_exists`, `reflective_argmax_stabilizes`, `stabilizesAt_eq_of_ge`, `decoy_hierarchy_stabilizes_at_two`, `deAnchorKernel`, `rationalizing_L1_degrades_single_mirroring`, `meta_L2_strictly_beats_rationalizing_L1` |
| `Rati/Bridge/NormativeBargaining.lean` | Bridge (`ℝ`-free) | `feasibleUtilitySet_isConvex2D`, `feasibleUtilitySet_utopia`, `roseMeta_affine_invariance`, `roseMeta_disagreement_invariant`, `roseMeta_dominates_random_theory_dictator`, plus 3-way honest separations: `rangeNorm_sensitive_to_irrelevant_bad_option`, `nash_sensitive_to_disagreement_point_while_rose_invariant`, `rose_sensitive_to_utopia_corner` |
| `Rati/Irrationality/AsymmetricAgency.lean` | Irrationality | `nonManipulative_advice_bounds_surplus_loss`, `advice_scaffolding_vs_persuasion_separation`, `restrictDist_boosts_goodSet`, `restrictDist_shrinks_badEvent`, `constitutional_restriction_opens_safe_bootstrap_window`, `biased_framing_creates_condorcet_cycle`, `asymmetric_exploitation_vs_debiased_rose` |
| `Rati/Irrationality/RestoringDrift.lean` | Irrationality | `grounded_coadaptation_exact_and_bounded`, `natural_grounding_strictly_improves_anchoring`, `pure_grounding_stabilizes_without_anchoring`, `deadZone_freedom_inside_tolerance`, `deadZone_globally_bounded_drift`, `naturalGrowth_zero_manipulation_incentive`, `causal_attribution_drift_triangle`, `covert_key_evades_blackbox_monitor` |
