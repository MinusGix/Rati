# Policy-Level FDT / UDT & Cartesian Frames: Architecture & Research Branches

> **Purpose**: This document synthesizes primary sources on **Cartesian Frames** (`Chu(W)`), **Functional Decision Theory (FDT)**, **Updateless Decision Theory (UDT 1.0 / 1.01 / 1.1 / 2.0)**, **Infra-Bayesian UDT**, and **Open-Minded / Bargaining UDT**, and tracks concrete formalization **branches** we can pursue in Lean 4 inside `Rati`.
>
> **Relation to existing `Rati` pillars**:
> - `Rati/Modal/` — Proof-based modal agents (`GL` / `iGL` / bounded Löb / Payor / Modal–LIA bridge). Shows *both* the power of modal fixed points and their limits (spurious proofs in 5-and-10, single-action rather than policy-level commitment, probabilistic Payor's self-trust gap).
> - `Rati/LogicalInduction/` — Resource-bounded logical uncertainty & calibration.
> - `Rati/Counterfactual/` — Belnap–Dunn shared-cloth bargaining for logical counterfactuals.
> - `Rati/Bargaining/` — Algebraic bargaining theory (ROSE, Nash, Kalai–Smorodinsky).
> - **New Pillar (this doc)** — **Cartesian Frames + Policy-Level Decision Theory (UDT / FDT / Infra-Bayesianism)**: a clean, `ℝ`-free-compatible (over ordered fields / `ℚ` or `ℝ`), compositional foundation for embedded agents, policy selection, updateless vs. updateful time, and multi-agent coupling.

---

## 1. Primary Sources Collected

All primary sources below were fetched and reviewed during design:

### Cartesian Frames (`Chu(W)`)
1. **Garrabrant, Herrmann, Lopez-Wild (2021)**, *Cartesian Frames*, [arXiv:2109.10996](https://arxiv.org/abs/2109.10996) — Complete formal definitions & proofs for `Chu(W)`, biextensional collapse `Ĉ`, homotopy equivalence `≃`, duality `-*`, coarse worlds `p°`, currying `C°`, `1_S` / `⊥_S`, subagents `◁`, additive `◁₊` (`Commit`, `Assume`), multiplicative `◁ₓ` (`External`, `Internal`), and the **Decomposition Theorem** (`C₀ ◁ C₁ ↔ ∃ C₂, C₀ ◁ₓ C₂ ◁₊ C₁`).
2. **Garrabrant (2020–2021)**, *Cartesian Frames Sequence*, [LessWrong Sequence](https://www.lesswrong.com/s/2A7rrZ4ySx6R8mfoT):
   - *Additive Operations on Cartesian Frames* (`⊕`, `&`, `0`, `⊤`, De Morgan duality, coproduct/product universality)
   - *Controllables and Observables, Revisited* (`Ensure(C)`, `Prevent(C)`, `Ctrl(C)`, `Obs(C)`, Incompatibility Theorem `C ≄ ⊤ → Ctrl(C) ∩ Obs(C) = ∅`)
   - *Multiplicative Operations on Cartesian Frames* (`⊗`, `⅋`, `⊸`, star-autonomous structure, `Ensure(C) ∩ Prevent(D) ≠ ∅ → C ⊗ D ≃ ⊤`, non-commutation of `⊗` with coarse worlds `p°`)
   - *Time in Cartesian Frames* (nested partitions `T₀ ≤ … ≤ Tₙ` as multiplicative/updateless time, `External_U(C) ◁ₓ External_V(C)`, controllables decrease & observables increase over time, plus Garrabrant's explicit open problems: *Preferences & Goals*, *Logical Uncertainty*, *Logical Time*, *Partitions into Rectangles*)

### UDT & FDT Primary Literature
3. **Wei Dai (2009)**, *Towards a New Decision Theory*, [LessWrong](https://www.lesswrong.com/posts/de3xjFaACCAk6imzv/towards-a-new-decision-theory) — Original **UDT 1.0**: program-execution preferences, Counterfactual Mugging, Return of Bayes (urn scoring), Level IV multiverse.
4. **Wei Dai (2009)**, *Explicit Optimization of Global Strategy (Fixing a Bug in UDT1)*, [LessWrong](https://www.lesswrong.com/posts/g8xh9R7RaNitKtkaa/explicit-optimization-of-global-strategy-fixing-a-bug-in) — **UDT 1.1**: the 1-vs-2 copy anti-coordination counterexample to UDT 1.0, fixed by optimizing globally over input-output policies `f : X → Y` before reading `X`.
5. **Wei Dai (2009)**, *The Absent-Minded Driver*, [LessWrong](https://www.lesswrong.com/posts/GfHdNfqxe3cSCfpHL/the-absent-minded-driver) — Imperfect recall: UDT 1.1 matches planning-optimality (`p = 2/3` mixed; `p = 1` pure), whereas Aumann–Hart–Perry action-optimality has an *empty* pure-strategy solution.
6. **Wei Dai (2011 / 2019)**, *"UDT2" and "against UD+ASSA"*, [LessWrong](https://www.lesswrong.com/posts/zd2DrbHApWypJD2Rz/udt2-and-against-ud-assa) — **UDT 2**: *Unintentional Simulation* (asymmetric-compute PD: `10^100` vs `3^^^3` ticks) + two challenging compute-bounded Newcomb variants; optimizing over `(self-modification target T, deliberation time t)`.
7. **Tyrrell McAllister (2011)**, *Wei Dai's Updateless Decision Theory*, [PDF](https://casparoesterheld.com/wp-content/uploads/2017/08/updateless_decision_theory-1.pdf) — Concise mathematical specification of UDT 1.0 (`M(X, Y, E)`) vs UDT 1.1 (`M(f, E)`).
8. **Yudkowsky & Soares (2017)**, *Functional Decision Theory: A New Theory of Instrumental Rationality*, [arXiv:1710.05060](https://arxiv.org/abs/1710.05060) — Exact equations for EDT, CDT, and FDT; Newcomb, Smoking Lesion, Transparent Newcomb, Cosmic Ray, XOR Blackmail, Death in Damascus (+ `$1` true-random coin), Mechanical Blackmail; TDT's "double update" bug; action-level vs policy-level FDT footnote; "fair dilemmas".

### Modern Critiques, Extensions & Tractability (2018–2024)
9. **Abram Demski (2018)**, *Conceptual Problems with UDT and Policy Selection*, [LessWrong](https://www.lesswrong.com/posts/9sYzoRnmqmxZm4Whf/conceptual-problems-with-udt-and-policy-selection) — Why logical uncertainty + multi-agent games strain UDT (the "race to be most meta / most uninformed", Grim Trigger analogy for `FairBot`, equilibrium selection).
10. **Diffractor & Vanessa Kosoy (2020)**, *Introduction to the Infra-Bayesianism Sequence*, [LessWrong](https://www.lesswrong.com/posts/zB4f7QqKhBHa5b37a/introduction-to-the-infra-bayesianism-sequence) — Imprecise probabilities (credal sets of **sa-measures** `(m, b)` tracking off-history utility `b`), maximin against Murphy, dynamic consistency, and the **Nirvana trick** embedding policy-dependent UDT problems into causal sets of environments.
11. **Diffractor (2023)**, *UDT1.01: The Story So Far (1/10)*, [Alignment Forum](https://www.alignmentforum.org/posts/wfi5EGKhvYzzSDWag/udt1-01-the-story-so-far-1-10) — Formal history-tree setting (`π : O^{<n} → A`, `e : Π × O^{<n} → ΔO`, `π ⋈ e`), **acausal / retrocausal / causal** taxonomy, double-exponential intractability of UDT 1.1 (`|A|^{|O|^n}`), and local affineness / influence-measure approaches.
12. **Wei Dai (2023)**, *UDT shows that decision theory is more puzzling than ever*, [LessWrong](https://www.lesswrong.com/posts/wXbSAKu2AcohaK2Gt/udt-shows-that-decision-theory-is-more-puzzling-than-ever) — Seven major open problems (indexical values, logical commitment races, anthropic preferences, `2TDT-1CDT`, multi-agent UDT, source-code-free correlations, logical counterfactuals).
13. **Martín Soto (2023)**, *Updatelessness doesn't solve most problems*, [LessWrong](https://www.lesswrong.com/posts/g8HHKaWENEbqh2mgK/updatelessness-doesn-t-solve-most-problems-1) — Fundamental trade-off between **Value of Information (updating/learning)** and **Strategicness (updatelessness)**; **Lattice of Partial Updatelessness**; commitment races in Chicken.
14. **Abram Demski (2024)**, *In Defense of Open-Minded UDT*, [LessWrong](https://www.lesswrong.com/posts/p8zxx9pZvMRcoqZDm/in-defense-of-open-minded-udt) — *Iterated Counterfactual Mugging on a Single Coinflip*, *Lizard World* (broad priors block learning under pure UDT), `Learning-UDT` / `Eventual Learning`, and **Bargaining-Based UDT** (Nash bargaining across branches!).

---

## 2. Taxonomy of Decision Theories & UDT Variants

Let $O$ be observations, $A$ actions, $\Pi \subseteq (O \to A)$ policies, $E$ environments (which may inspect $\pi$ or run predictors), and $W$ complete world histories with utility $U : W \to \mathbb{Q}$ (or $\mathbb{R}$).

| Theory | Optimization Formula (given observation $o$) | Core Intuition | Key Strengths | Known Failure Modes / Open Issues |
|---|---|---|---|---|
| **EDT** (Evidential) | $\arg\max_a \mathbb{E}[U \mid A=a, O=o]$ | Condition on both observation and action ("best news") | One-boxes in Opaque Newcomb; cooperates in Twin PD | Fails Smoking Lesion, Cosmic Ray, **XOR Blackmail**, Transparent Newcomb, Parfit's Hitchhiker, Counterfactual Mugging |
| **CDT** (Causal) | $\arg\max_a \mathbb{E}[U \mid \mathrm{do}(A=a), O=o]$ | Pearl causal intervention on current action token after conditioning on $O=o$ | Passes Smoking Lesion, Cosmic Ray, XOR Blackmail | Two-boxes in Newcomb; defects in Twin PD; fails Parfit, Counterfactual Mugging, Mechanical Blackmail; **unstable & refuses \$1 random coin** in Death in Damascus |
| **TDT** (Timeless, 2010) | $\arg\max_a \mathbb{E}[U \mid \mathrm{do}(\mathrm{Alg}(o)=a), O=o]$ | Intervene on logical algorithm output, *while still conditioning on $O=o$* | One-boxes in Opaque Newcomb; cooperates in Twin PD; passes Smoking Lesion & Death in Damascus | **"Double update" bug**: conditioning on $O=o$ still causes failure in Transparent Newcomb, Parfit's Hitchhiker, Mechanical Blackmail, Counterfactual Mugging |
| **UDT 1.0** / **Action-FDT** | $\arg\max_a \mathbb{E}_{\text{prior}}[U \mid \mathrm{do}(\mathrm{Alg}(o)=a)]$ | Drop conditioning on $O=o$; optimize single slot $\mathrm{Alg}(o)$ under prior | Passes Newcomb, Transparent Newcomb, Smoking Lesion, XOR & Mechanical Blackmail, Parfit, Counterfactual Mugging, Death in Damascus | **Self-coordination bug**: fails Wei Dai's 1-vs-2 anti-coordination game & Twin Stag Hunt (stuck in suboptimal Nash equilibrium across observation branches!) |
| **UDT 1.1** / **Policy-FDT** | $\pi^* \in \arg\max_{\pi \in \Pi} \mathbb{E}_{\text{prior}}[U(\pi \bowtie e)]$, then output $\pi^*(o)$ | Optimize *global policy* $\pi : O \to A$ once from prior; observations only index into $\pi^*$ | Passes **all 11 single-agent dilemmas above** + 1-vs-2 anti-coordination + Stag Hunt + **Absent-Minded Driver**; **dynamically consistent** | Double-exponential in $|O|^n$; assumes realizable prior; **Lizard World** / blocks learning; **Unintentional Simulation**; commitment races in multi-agent Chicken |
| **UDT 1.01** (Diffractor) | Local policy ascent using **influence measures** over locally-affine environments | Restrict $E$ to learnable/tractable policy-prediction classes | Polynomial / tractable approximation to UDT 1.1; separates acausal, retrocausal, and causal effects | Gives up full cross-branch coordination (Stag Hunt); requires no-"information trap" structural assumptions |
| **UDT 2** (Wei Dai) | $\arg\max_{(T, t)} \mathbb{E}[U(\text{self-modify to } T \text{ at time } t)]$ | Optimize over *programs + deliberation time* rather than extensional I/O maps | Handles **Unintentional Simulation** (asymmetric-compute PD) & compute-bounded Newcomb | Depends on early logical uncertainty quality; "thinking longer" reintroduces updating tension |
| **Infra-Bayesian UDT** (Kosoy / Diffractor) | $\arg\max_{\pi} \inf_{(m, b) \in \Theta} \left(\int U \, dm + b\right)$ | Knightian uncertainty via convex sets of **sa-measures** + maximin + **Nirvana trick** | **Non-realizable learning** + **dynamic consistency** (via off-history offset $b$) + embeds policy-dependent UDT problems | Conservative (maximin / worst-case Murphy); infinite-Nirvana trick loses probabilistic policies; complex measure theory (finite-state algebraic version is much cleaner!) |
| **Open-Minded / Bargaining UDT** (Demski / Soto) | Update on selected partition / event lattice, or **bargain across branches** (Nash / ROSE) | Balance Value of Information against strategicness; reject "greedy" branches (Lizard World) | Avoids infinite mugging on a single coinflip & Lizard World; connects single-agent branches to multi-agent bargaining | Free parameter (lattice of what to update on); not strictly dynamically consistent wrt raw prior; interpersonal/inter-branch utility scaling |

### Classic Dilemma Matrix (Quick Reference for Formal Benchmarks)

| Dilemma | Type of Effect | EDT | CDT | TDT | UDT 1.0 / Act-FDT | UDT 1.1 / Pol-FDT | IB-UDT |
|---|---|---|---|---|---|---|---|
| 1. Opaque Newcomb | Acausal / Predictor | 1-box | 2-box | 1-box | 1-box | 1-box | 1-box |
| 2. Transparent Newcomb | Retrocausal | 2-box | 2-box | 2-box | 1-box | 1-box | 1-box |
| 3. Smoking Lesion | Spurious correlation | Refuse | Smoke | Smoke | Smoke | Smoke | Smoke |
| 4. XOR Blackmail | Retrocausal (bad news) | Pay | Refuse | Refuse | Refuse | Refuse | Refuse |
| 5. Mechanical Blackmail | Retrocausal | Pay | Pay | Pay | Refuse | Refuse | Refuse |
| 6. Parfit's Hitchhiker | Retrocausal | Defect | Defect | Defect | Pay | Pay | Pay |
| 7. Counterfactual Mugging | Cross-branch (acausal) | Refuse | Refuse | Refuse | Pay | Pay | Pay |
| 8. Death in Damascus (+ \$1 coin) | Predictor / instability | Stay (buys coin) | Unstable (refuses coin!) | Stay (buys coin) | Stay (buys coin) | Stay (buys coin) | Stay |
| 9. Wei Dai 1-vs-2 Copy Game | Multi-branch anti-coord | Symmetry fail | Fail | Fail | **Fail** | **Win** | **Win** |
| 10. Coin-Flip Twin Stag Hunt | Multi-branch coord | Local Nash trap | Local Nash trap | Local Nash trap | **Fail (Hare)** | **Win (Stag)** | **Win** |
| 11. Absent-Minded Driver | Imperfect recall | Time-inconsistent | Action-opt (empty pure!) | — | — | **Planning-opt ($2/3$ / $1$)** | **Planning-opt** |
| 12. 5-and-10 (Modal Spurious Proof) | Proof-based self-ref | — | — | — | — | **\$10** (extensional policy!) | **\$10** |
| 13. Asymmetric-Compute PD | Compute-bounded sim | — | Defect | — | — | Fails (needs UDT 2) | — |
| 14. Iterated CM / Lizard World | Broad-prior learning | — | — | — | Pays forever | Pays forever (Open-Minded stops) | Learns (non-realizable) |

---

## 3. Why Cartesian Frames Are the Right Foundation

A **Cartesian frame** over a set of complete world-histories $W$ is simply a triple:
$$C = (A,\; E,\; \cdot : A \times E \to W)$$
with **no baked-in causal DAG, no baked-in Bayesian conditioning, and no fixed separation between "inputs" and "outputs."**

Look at how naturally *everything* in Section 2 sits on top of `Chu(W)`:

1. **Policies *are* agents; predictors *are* environments**:
   - In a sequential or observation-indexed game, $A = \Pi = (O \to \mathrm{Act})$ is the set of policies, $E$ is the set of environments (including Omega predictors that inspect $\pi$!), and $\pi \cdot e \in W$ is the resulting world history.
   - Adding a prior $\mu$ on $E$ and a utility $U : W \to \mathbb{Q}$ immediately makes **UDT 1.1** the *canonical* decision rule on a weighted Cartesian frame:
     $$\mathrm{UDT}_{1.1}(C, \mu, U) = \arg\max_{a \in A} \sum_{e \in E} \mu(e) \, U(a \cdot e).$$
   - There is **zero** spurious-proof explosion (solving 5-and-10 cleanly!), because $A$ ranges over extensional policies rather than syntactic proofs — and when we *want* intensional/modal structure, we simply instantiate $W$ or $A$ with proof-indexed programs!

2. **Observability = Additive Product `&` (Decomposition into Sub-Agents)**:
   - Garrabrant's theorem: $S \in \mathrm{Obs}(C) \iff \exists C_0, C_1,\; \mathrm{Im}(C_0) \subseteq S,\; \mathrm{Im}(C_1) \subseteq W \setminus S,\; C \simeq C_0 \mathbin{\&} C_1$.
   - When $C = C_0 \mathbin{\&} C_1 = (A_0 \times A_1,\; E_0 \sqcup E_1,\; \diamond)$, the agent's policy literally splits as $(a_0, a_1)$ — one action for $S$ and one for $W \setminus S$!
   - **Updateful vs. Updateless becomes a 1-line algebraic contrast**:
     - **Updateful (`Assume_S`)**: Restrict the environment to $E_0$ (`Assume_S(C)` $\simeq C_0$, an **additive** operation eliminating worlds outside $S$!) and optimize $a_0$ against $E_0$ alone.
     - **Updateless (`External_T` / global `&`)**: Keep the full product $C_0 \mathbin{\&} C_1$ (or externalize past choices via the **multiplicative** subagent `External_T(C) ◁ₓ C`) so cross-branch environments (predictors that couple $a_0$ and $a_1$!) remain intact!
   - **UDT 1.0 vs. UDT 1.1 becomes coordinate-wise Nash equilibrium vs. global optimum** on $A_0 \times A_1$ (or general $\prod_{o \in O} \mathrm{Act}$):
     - **UDT 1.0**: chooses $a_0$ to maximize $\mathbb{E}[U((a_0, \hat{a}_1) \cdot e)]$ given fixed prior belief about $\hat{a}_1$ (can get trapped at suboptimal Nash equilibria like `(Hare, Hare)` or symmetry deadlock in Wei Dai's 1-vs-2 game!).
     - **UDT 1.1**: jointly optimizes $(a_0, a_1) \in A_0 \times A_1$!

3. **Time & Dynamic Consistency = Nested Multiplicative Subagents**:
   - A nested sequence of time-partitions $T_0 \le T_1 \le \dots \le T_n$ of $W$ yields a chain of multiplicative subagents:
     $$\mathrm{External}_{T_n}(C) \triangleleft_\times \dots \triangleleft_\times \mathrm{External}_{T_1}(C) \triangleleft_\times \mathrm{External}_{T_0}(C) \simeq C$$
   - Garrabrant's theorem: **Controllables decrease and Observables increase over time** ($\mathrm{Ctrl}(C_{T_i}) \supseteq \mathrm{Ctrl}(C_{T_j})$ and $\mathrm{Obs}(C_{T_i}) \subseteq \mathrm{Obs}(C_{T_j})$ for $i \le j$).
   - **Dynamic Consistency Theorem** (new formal theorem we can prove!): If $a^* \in A$ is UDT-1.1 optimal in $C$, then its image in every later multiplicative frame $\mathrm{External}_{T_i}(C)$ remains optimal — **whereas** under additive updating (`Assume_{S_i}`), optimal actions can strictly reverse (Counterfactual Mugging, Parfit, Transparent Newcomb)!

4. **Multi-Agent Games & Subsystems = Tensor `⊗`, Lollipop `⊸`, and Duality `-*`**:
   - Two disjoint agents $C, D$ combine into a joint team $C \otimes D = (A \times B,\; \mathrm{hom}(C, D^*),\; \diamond)$, while a single agent's perspective of a multi-agent game is embedded via `⊗` and `-*` (e.g., in a 3-player game, $C_J \otimes C_K \cong C_L^*$).
   - **Duality `-*`** literally swaps **Agent Choice** (`A`) with **Environmental Uncertainty** (`E`), turning mixed strategies into environmental probability distributions and **maximin (Infra-Bayesianism / Murphy)** into a symmetric zero-sum game between $C$ and $C^*$!

5. **Imprecise Probabilities (Infra-Bayesianism) & Cross-Branch Bargaining Fit Natively**:
   - Replace a single prior $\mu \in \Delta(E)$ with a finite convex set (polytope / list) of **affine measures** `(m, b)` on $E$ (`sa-measures` over `ℚ` — completely `ℝ`-free and computable!).
   - **Maximin over `sa-measures`** gives a clean, fully formal **Finite Infra-Bayesian UDT** with exact **Dynamic Consistency** (tracking off-history utility $b$) and the **Nirvana trick**!
   - And replacing a single prior with **Branch Bargaining** (evaluating each observation cell / hypothesis $i$ as a player with utility $u_i(\pi)$ and applying Nash / ROSE from `Rati/Bargaining/`!) directly formalizes Demski's **Bargaining-Based Open-Minded UDT**!

---

## 4. Philosophical Insights & Formal Discoveries from Branches A & B

Formalizing Branches A & B (`Rati/Cartesian/{Frames,Operations,Subagents,Examples,Decision,Dilemmas,Structure}.lean`, 5,162 lines, zero sorries) turned several folk intuitions about embedded agency into crisp, machine-checked theorems — and surfaced two genuine mathematical surprises where naive conjectures turned out to be **false**!

### A. Five Philosophical Takeaways from the Core Formalization

1. **Empirical Perception $\neq$ Cartesian Observability ($\mathrm{Obs}(C)$)**
   - In everyday life, seeing a coin land Tails feels like an "observation." Formally, however, Garrabrant's $\mathrm{Obs}(C)$ requires an additive product factorization $C \simeq C_0 \mathbin{\&} C_1$ — i.e., the agent's policy in branch $S$ and branch $S^c$ can be chosen **independently** without altering which branch the environment puts you in.
   - In **causal problems** (`causal_obs_mem_Obs` in `Decision.lean`), every observation partition belongs to $\mathrm{Obs}(C)$ and Bayesian updating is lossless (`return_of_bayes`).
   - In **Counterfactual Mugging** (`counterfactualMugging_tails_not_obs` in `Dilemmas.lean`), seeing Tails is *empirically perceived* by the agent, yet $\{ \text{Tails} \} \notin \mathrm{Obs}(C)$! Because Omega inspects your policy slot on Tails before flipping/deciding whether to pay on Heads, changing your Tails action couples across the Tails/Heads boundary.
   - **Takeaway**: Updateful conditioning (`Assume_S`) is only justified when the event is an *algebraic* observable in $\mathrm{Obs}(C)$, not merely a sensory input.

2. **TDT's "Double Update" Is Literally Berkson Collider Bias on Your Own Source Code**
   - Deriving `world` and `causalWorld` automatically from a `StructuralModel` (`Decision.lean`) exposes the exact algebraic mechanism of every blackmail dilemma.
   - In **XOR Blackmail**, the letter is a **collider** caused jointly by *termites* and *your policy*: $\text{Termites} \to \text{Letter} \leftarrow \pi(\text{Letter})$. Conditioning on the letter induces a spurious negative correlation between termites and your own refusal!
   - Both **EDT** and **TDT** fall for this collider bias (`xorBlackmail_param_exploits_edt_and_tdt` in `Structure.lean` proves this holds for *every* $0 < q < 1$, *every* $0 < \text{fee} < D$, and *every* interior EDT prior $0 < p < 1$). CDT avoids XOR Blackmail because it cuts the $\pi \to \text{Letter}$ arrow, yet both CDT and TDT are universally exploited by **Retrocausal / Mechanical Blackmail** whenever $\text{err}\cdot D < (1-\text{err})\cdot\text{fee}$ (`retrocausal_param_exploits_cdt_and_tdt`).
   - **Takeaway**: Any theory that conditions on observations caused by a predictor of $\pi$ either suffers Berkson collider bias (EDT/TDT) or retrocausal extortion (CDT/TDT).

3. **Embedded Agency Breaks the Extreme-Point Theorem (Entropy Is a Real Resource)**
   - In every causal/policy-independent problem, expected utility is linear in the mixed strategy $\sigma \in \Delta(\Pi)$, so an extreme point (pure policy) is always optimal (`pure_achieves_mixed_opt_of_causal` in `Decision.lean`): randomization never strictly helps a Bayesian agent.
   - Once the environment depends on your policy (predictors or imperfect recall), expected utility becomes **nonlinear** in $\sigma$. In **Death in Damascus** (`damascusCoin_joyce_isRatifiedMixedCDT`), CDT has no pure fixed point, ratifies a 50/50 mix, and still rejects a strictly valuable \$1 coin; in the **Absent-Minded Driver** (`absentMinded_udt11_vs_actionOpt`), Aumann–Hart–Perry pure action-optimality is *empty*, while UDT 1.1 matches the planning optimum (with mixed $p = 2/3$ strictly beating every pure strategy!).
   - **Takeaway**: Randomness is not merely a tie-breaker or opponent-bluffing trick — for embedded agents, internal entropy is a genuine decision-theoretic resource.

4. **UDT 1.0 Has Two Distinct Failure Modes: Symmetry Deadlock vs. Strict Self-Nash Traps**
   - Comparing Wei Dai's 1-vs-2 copy game (`weiDaiCopy_udt11_vs_symmetric_local`) against Coin-Flip Twin Stag Hunt reveals that UDT 1.0's slot-by-slot optimization fails in two qualitatively different ways:
     - **Symmetry deadlock** (1-vs-2 copy): all symmetric policies are locally non-optimal, yet no local slot deviation breaks the symmetry cleanly without global coordination.
     - **Strict self-Nash trap** (Twin Stag Hunt): `(Hare, Hare)` is a *strict* coordinate-wise Nash equilibrium of your own future selves against each other, so local slot optimization is permanently locked out of `(Stag, Stag)` even though both branches prefer it!
   - **Takeaway**: Global policy optimization (UDT 1.1) is the difference between a committee of Nash-playing time-slices and a single unified agent.

5. **Coarse-Graining Breaks Multi-Agent Composition, and Time Is Multiplicative**
   - In `Examples.lean`, the 3-voter team (`threeVoterTensorIsoDual`) satisfies $C_{\text{Jack}} \otimes C_{\text{Jill}} \cong C_{\text{Jay}}^*$, yet coarsening to the majority outcome does **not** commute with tensor composition (`coarse_tensor_not_equiv`). Abstraction/coarse-graining loses the inter-agent coordination channels that `⊗ᶜ` needs!
   - Meanwhile, time in Cartesian frames is modeled by **multiplicative** subagents (`External_T`, `seqFrame_time_monotonicity`: $\mathrm{Ctrl}$ shrinks while $\mathrm{Obs}$ grows), **not** additive updating (`Assume_S`). Multiplicative time guarantees zero willingness to pay for precommitment (`udt11_zero_willingness_to_pay`), whereas additive updating creates strict dynamic inconsistency (`cdt_dynamic_inconsistency_precommit`).

### B. Three New Structural Discoveries (Formalized in `Rati/Cartesian/Structure.lean`)

1. **Exact `Obs(C)` $\leftrightarrow$ Lossless Bayesian Updating Characterization — and the Coarse-World Separation Surprise!**
   - **Naive conjecture (FALSE!)**: *"$S \in \mathrm{Obs}(C)$ iff updating on $S$ never loses expected utility for any prior $\mu$ and world utility $U : W \to \mathbb{Q}$."*
   - **Why it fails on coarse worlds** (`lossless_updating_strictly_weaker_than_obs_coarse`): Consider the 5-row, 3-column frame over `{w0, w1, w2, w2'}`:
     `[ (w0, w1 | w2),  (w0, w0 | w2),  (w1, w1 | w2),  (w0, w0 | w2'),  (w1, w1 | w2') ]`.
     Row 0 lies in the *convex hull* of rows 1–2 on $S = \{w_0, w_1\}$, so every linear-EU maximizer on $S$ can be achieved by one of the pure extreme rows `(w0, w0)` or `(w1, w1)` paired with whichever of `{w2, w2'}` is best on $S^c$. Hence Bayesian updating is **universally lossless** for every $(\mu, U : W \to \mathbb{Q})$, **YET $S \notin \mathrm{Obs}(C)$** because `if(S, row 0, row 3) = (w0, w1 | w2')` is missing!
   - **True Exact Iff Theorem**:
     - For **state-dependent utilities** $U : C.\mathrm{Env} \to W \to \mathbb{Q}$, $S \in \mathrm{Obs}(C)$ holds **if and only if** $S$ is column-pure and Bayesian updating on $S$ is universally lossless (`obs_iff_lossless_updating_stateUtil`).
     - Equivalently, for **pure world utilities** $U : W \to \mathbb{Q}$, the exact equivalence holds whenever complete world histories record the environment state (`obs_iff_lossless_updating_of_worldEnv`, i.e., `eval a₁ e₁ = eval a₂ e₂ → e₁ = e₂`).
   - **Philosophical meaning**: Pure linear expected utility over coarse worlds cannot "see" interior/mixed-looking rows inside the convex hull of extreme rows — Cartesian observability $\mathrm{Obs}(C)$ is strictly finer than coarse linear-EU updating invariance, and matches it *precisely* once worlds carry full history/environment identity (as in Garrabrant's "complete world histories" $W$).

2. **Rectangular Frames Form a Full `*-Autonomous` Subcategory of `Chu(W)`**
   - **Naive conjecture (FALSE!)**: *"Biextensional + Rectangular implies `eval` is injective."* Counterexample: `[[w0, w0], [w1, w2]]` is both biextensional and rectangular, yet `w0` appears twice.
   - **True Structure Theorem** (`Structure.lean`, Part 1):
     - **Fiber-Product Characterization** (`isRectangular_iff_fiber_product`): $C$ is rectangular iff every fiber $C.\mathrm{eval}^{-1}(\{w\})$ is a combinatorial rectangle $A_w \times E_w$.
     - **Homotopy Invariance** (`isRectangular_iff_of_equiv`): $C \simeq^c D \implies (C.\mathrm{IsRectangular} \leftrightarrow D.\mathrm{IsRectangular})$ — rectangularity is a genuine invariant of the homotopy category of `Chu(W)`!
     - **Complete `*-Autonomous` Closure**: Rectangular frames are closed under **duality** (`dual`), **tensor** (`isRectangular_tensor`), **par** (`isRectangular_par`), **lollipop** (`isRectangular_lollipop`), and **disjoint additive operations** (`⊕ᶜ`, `&ᶜ`), as well as injective coarse-grainings (`isRectangular_coarse_of_injOn`).
     - **Obstruction**: Non-injective coarse-graining destroys rectangularity — e.g., Jack's 3-voter frame is rectangular, yet its majority-coarsened frame is **not** (`jackFrame_rectangular_but_majority_not`).

3. **2-Player Normal-Form Duality & Wei Dai's `2TDT-1CDT` Population Paradox**
   - In any 2-player normal-form game on $A \times B$, Player 2's Cartesian frame is *literally* the Chu dual of Player 1's frame (`player1Frame_dual`), both are rectangular (`player1Frame_isRectangular`), and whenever $A, B$ are nonempty, their tensor product recovers complete joint control: $C_1 \otimes C_2 \cong \bot_{A \times B}$ (`twoPlayerTensorIsoBot`).
   - **Wei Dai's `2TDT-1CDT` Paradox** (`twoTDT_oneCDT_paradox`): In an opaque mixed population of fraction $\alpha \in (0, 1)$ UDT/TDT agents and $(1-\alpha)$ CDT agents playing a Prisoner's Dilemma ($T > R > P > S$):
     1. Whenever $\alpha > (P-S)/(R-S)$, UDT cooperates and strictly outperforms universal defection ($P < \mathrm{EU}_{\mathrm{UDT}}$);
     2. **Yet for EVERY $\alpha \in (0, 1)$, CDT strictly outperforms UDT** ($\mathrm{EU}_{\mathrm{UDT}} < \mathrm{EU}_{\mathrm{CDT}}$);
     3. **And yet replacing all UDT agents with CDT leaves every agent strictly worse off!**
   - **Philosophical meaning**: This formally proves that *"perform strictly better than every rival theory inside any mixed population"* and *"produce higher welfare when adopted as a decision standard"* are mathematically incompatible criteria — explaining why Wei Dai (2023) called UDT *"more puzzling than ever."*

---

## 5. Tracked Research Branches

Below are the **6 modular branches** (plus internal structural expansions) we track. **Branches A & B** (including internal structural expansions **#1, #3, #4** in `Structure.lean`) are complete; remaining internal expansion **#2** (*Sequential Bellman Backward Induction on `seqFrame`*) and **Branches C–F** are tracked below.

### Branch A: Core Cartesian Frames Library (`Chu(W)`)
**Goal**: Complete, zero-sorry formalization of Garrabrant–Herrmann–Lopez-Wild (`arXiv:2109.10996` + LW Sequence) in Lean 4.
- **Core objects**: `CartesianFrame W` (`A`, `E`, `eval : A → E → W`), `ChuHom C D` (`g : A → B`, `h : F → E`, `comm`), identity, composition, `ChuIso`.
- **Biextensionality & Homotopy**: `Homotopic φ ψ`, `HomotopyEquiv C D` (`C ≃ D`), `IsBiextensional C`, `biextCollapse C` (`Ĉ`), proof that **`C ≃ D ↔ Ĉ ≅ D̂`** (the flagship equivalence theorem of `arXiv:2109.10996`!).
- **Linear Logic Operations**:
  - Duality `C*` (`dual_dual`, `dual_comp`),
  - Additive `⊕` (coproduct + universal property, unit `0`), `&` (product + universal property, unit `⊤`), De Morgan dualities,
  - Multiplicative `⊗` (commutativity, associativity, unit `1`, distributivity over `⊕`, `≃`-invariance, disjointness `Ensure C ∩ Prevent D ≠ ∅ → C ⊗ D ≃ ⊤`), `⅋` (De Morgan dual, unit `⊥`), `⊸` (`C ⊸ D ≅ C* ⅋ D`, `1 ⊸ C ≅ C`, `C ⊸ ⊥ ≅ C*`).
- **Controllables & Observables**: `1_S`, `2_S`, `Ensure`, `Prevent`, `Ctrl`, `Obs` (both set-theoretic `if(S, a₀, a₁)` and categorical `C ≃ C₀ & C₁` definitions + equivalence proof!), and **Incompatibility Theorem** (`C ≄ ⊤ → Ctrl C ∩ Obs C = ∅`).
- **Coarse Worlds, Subagents & Time**:
  - `coarse p C` (`p°`), `curry C` (`C°`),
  - Subagent `◁`, Additive `◁₊` (`Commit`, `Assume`), Multiplicative `◁ₓ` (`External`, `Internal`),
  - **Decomposition Theorem**: `C₀ ◁ C₁ ↔ ∃ C₂, C₀ ◁ₓ C₂ ◁₊ C₁`,
  - **Time Monotonicity**: for partition refinement `U ≤ V`, `External_U C ◁ₓ External_V C`, `Ctrl (External_V C) ⊇ Ctrl (External_U C)`, `Obs (External_V C) ⊆ Obs (External_U C)`.
- **Bonus open question from Garrabrant**: Formalize **Rectangular Frames** (`a₀·e₀ = a₁·e₁ → a₀·e₀ = a₀·e₁`) and check what extra structure collapses!

### Branch B: Weighted Cartesian Frames & Policy-Level Decision Theory (EDT / CDT / TDT / UDT 1.0 / UDT 1.1 / FDT)
**Goal**: Put probabilities (`ℚ`-valued weights on `E` / finite distributions) and utilities (`U : W → ℚ`) on Cartesian Frames to formalize and *mechanically separate* every decision theory in Section 2!
- **Core abstractions**:
  - `DecisionFrame W` (a Cartesian frame + prior `μ` on `E` + utility `U : W → ℚ`),
  - **Policy Frames** (`PolicyFrame O Act E W`, where `A = O → Act` and `eval : (O → Act) → E → W`),
  - Exact definitions of **EDT**, **CDT** (on causal-factorized frames where `E` separates upstream state from action), **TDT** (intervening on `π o` *after* conditioning on `O = o`), **UDT 1.0 / Action-FDT** (optimizing `π o` under prior holding other slots fixed), and **UDT 1.1 / Policy-FDT** (global `argmax_π E_μ[U(π · e)]`).
- **Flagship Theorems**:
  1. **Updateless Dominance / Value of Global Policy**: `EU(UDT 1.1) ≥ EU(UDT 1.0)` always, and `EU(UDT 1.1) ≥ EU(Updateful)` on every `Obs`-decomposable frame (with strict inequality whenever cross-branch predictors exist!).
  2. **Dynamic Consistency of Multiplicative Time vs. Inconsistency of Additive Updating**: `UDT 1.1` is reflectively stable across `External_T` refinements and never wants to pay to precommit; `Assume_S` (additive updating) strictly breaks dynamic consistency.
  3. **Return of Bayes Theorem** (Wei Dai's Example 2): When environments are *policy-independent* (causal/standard Bayesian environments with no predictors), **UDT 1.1 coincides exactly with Bayesian updating (CDT = EDT = UDT 1.1)**!
  4. **Complete Dilemma Benchmark Suite** (all 12 finite dilemmas in the Section 2 table, verified computationally/algebraically with exact `ℚ` payoffs):
     - Newcomb & Transparent Newcomb (separates CDT & TDT from UDT 1.0/1.1),
     - Smoking Lesion & XOR Blackmail (separates EDT from CDT & UDT),
     - Mechanical Blackmail, Parfit's Hitchhiker, Counterfactual Mugging,
     - Death in Damascus + `$1` true-random coin (proves CDT has no pure fixed point and rejects the coin even at mixed equilibrium, while UDT 1.1 stays & buys the coin!),
     - **Wei Dai's 1-vs-2 Copy Game & Coin-Flip Stag Hunt** (proves **UDT 1.1 strictly beats UDT 1.0**!),
     - **Absent-Minded Driver** (proves UDT 1.1 achieves planning-optimum `p = 2/3` mixed & `p = 1` pure, while Aumann–Hart–Perry pure action-optimal set is empty!).
  5. **Policy-Level Resolution of 5-and-10**: Connects directly to `Rati/Modal/Decision.lean` (`spurious_proof_takes_five`) — showing that extensional policy frames eliminate spurious-proof exploitation cleanly.

### Branch C: Finite Infra-Bayesianism on Cartesian Frames (Imprecise Probabilities, `sa`-Measures & Dynamic Consistency)
**Goal**: Formalize the finite, `ℝ`-free algebraic core of Kosoy & Diffractor's **Infra-Bayesian Decision Theory** directly on Cartesian Frames!
- **Core objects**:
  - `AffineMeasure E` (`m : E → ℚ` signed measure + `b : ℚ` off-history constant, with non-negativity guard `b + ∑_{m e < 0} m e ≥ 0` on `[0, 1]`-bounded utilities),
  - `InfraDist E` (finite set / polytope of `sa`-measures, upper-closed / convex-hull equivalence),
  - **Maximin Policy Evaluation**: `infraEU C Θ U π := inf_{(m, b) ∈ Θ} (∑ e, m e * U (π · e) + b)`.
- **Flagship Theorems**:
  1. **Dynamic Consistency of `sa`-Measure Updating**: formalizing Diffractor's *COPY vs REVERSE HEADS* counterexample showing plain sets of distributions fail dynamic consistency, while updating `sa`-measures (preserving off-history utility `b`!) **provably restores exact dynamic consistency**!
  2. **The Nirvana Trick Theorem**: encoding any policy-dependent environment `e : Π × E₀ → W` into a set of *policy-independent* environments with a Nirvana sentinel so maximin over Murphy reproduces exact UDT 1.1 behavior (Newcomb, Parfit, Counterfactual Mugging)!
  3. **Duality with Cartesian Frames**: how Knightian uncertainty (`Θ`) corresponds to moving uncertainty across the Cartesian boundary (`C*`).

### Branch D: Open-Minded UDT, Partial Updatelessness Lattice & Cross-Branch Bargaining
**Goal**: Formalize the **modern (2023–2024) frontier** from Soto, Demski, and Wei Dai — where pure UDT 1.1 runs into *Lizard World*, *Iterated Counterfactual Mugging*, and *Commitment Races*!
- **Core objects**:
  - **Lattice of Partial Updatelessness**: given a Cartesian frame `C`, a family of events/partitions `ℒ` specifying which distinctions are updated on (`Assume_S`, additive) vs. kept updateless (`External_T`, multiplicative).
  - **Information vs. Strategicness Trade-off**: formalizing Soto's Chicken commitment-race theorem & Value-of-Information loss.
  - **Lizard World & Iterated Counterfactual Mugging**: proving that a broad prior containing a "Lizard World" hypothesis causes pure UDT 1.1 to sacrifice unbounded utility on Earth, whereas `Eventual Learning` / `Open-Minded UDT` escapes.
  - **Bargaining-Based UDT** (direct bridge to `Rati/Bargaining/` and `Rati/Counterfactual/`!): treating observation branches as bargaining players; proving Demski's footnote-9 result (on 5-round Iterated Counterfactual Mugging, Nash bargaining says yes *twice* instead of 5 times — rejecting greedy muggers while capturing bounded cross-branch gains!), and comparing **Nash vs. ROSE** cross-branch bargaining!

### Branch E: Modal-Enriched & LIA-Enriched Cartesian Frames (Bridging `Rati/Modal/` + `Rati/LogicalInduction/`)
**Goal**: Tackle Scott Garrabrant's #1 open problem (*"Extending Cartesian frames to connect up with logical uncertainty"*) using our already-built `Rati/Modal/` and `Rati/LogicalInduction/` libraries!
- **Ideas to explore**:
  1. **Modal Cartesian Frames (`W := ProvabilityAlgebra α` or Kripke worlds)**: encoding `FairBot`, `DefectBot`, `PrudentBot`, and `PayorBot` as Cartesian frames over modal propositions, studying `C_A ⊗ C_B` (joint modal teams) and `C_A ⊸ C_B` (logical interfaces / handshakes!).
  2. **Logical Induction over Policy Frames**: replacing the omniscient prior `μ` on `E` with a `LogicalInduction` market pricing `(π, e)` outcomes — formalizing **Logical Updatelessness** (Demski–Soto) and testing whether timely bounded consistency / LIA calibration avoids spurious proofs while enabling FairBot / policy handshakes.
  3. **Payor & Multi-Agent Equilibrium Selection**: linking `Rati/Modal/Payor.lean` (Grim-Trigger / monotone proof handshakes) to Demski's critique of UDT multi-agent coordination.

### Branch F: Resource-Bounded UDT 2 ("Unintentional Simulation" & Compute-Aware Frames)
**Goal**: Connect Wei Dai's **UDT 2** (`10^100` vs `3^^^3` ticks PD, and his two compute-bounded Newcomb variants) directly to our `Rati/Modal/DecidableBoundedBridge.lean` and `Rati/Modal/BoundedDecision.lean`!
- **Ideas to explore**:
  - **Intensional / Timed Cartesian Frames**: `A` consists of `(program p, deliberation time t)` pairs rather than extensional I/O functions; environments `E` can simulate `p` up to a compute budget `B`!
  - Prove the **Unintentional Simulation Breakdown** for UDT 1.1 when Player B's compute budget exceeds Player A's simulation threshold (mirroring our `capability_inversion` theorems in `BoundedDecision.lean` and `Payor.lean`!).
  - Formalize Wei Dai's **Self-Modification Fix (`K`)** in UDT 2 and verify when mutual self-modification restores cooperation under asymmetric compute!

### Internal Expansion (Within Branches A & B): Sequential Bellman Backward Induction on `seqFrame`
**Goal**: Upgrade the 2-stage precommitment proof into a general $n$-step theorem on `seqFrame O Act n`.
- **Ideas to explore**:
  - Prove that on any policy-independent (causal) $n$-step sequential frame, **Bellman backward induction** (local per-step conditional maximization) coincides exactly with global **UDT 1.1** policy optimization.
  - Contrast with predictor-coupled $n$-step frames (where early predictors inspect later-step policy slots), proving an $n$-step precommitment gap where backward induction fails while multiplicative time (`External_{T_k}`) keeps UDT 1.1 dynamically consistent at every step $k = 0, \dots, n$.

---

## 6. Lean Module Layout

To keep the repository cleanly separated from `Rati/Bargaining/` (actively developed elsewhere) and `Rati/Modal/`, the pillar is organized as:

```text
Rati/Cartesian/
  Frames.lean            -- Branch A (Done, 646 lines): CartesianFrame, ChuHom, Iso, Dual, Homotopy, Biextensionality (Ĉ), IsRectangular
  Operations.lean        -- Branch A (Done, 724 lines): ⊕, &, 0, ⊤, ⊗, ⅋, ⊸, Ensure, Prevent, Ctrl, Obs, Incompatibility
  Subagents.lean         -- Branch A (Done, 845 lines): coarse p°, curry C°, ◁, ◁₊ (Commit/Assume), ◁ₓ (External/Internal),
                         --                             Decomposition Theorem, Time Monotonicity (Ctrl ↓, Obs ↑)
  Examples.lean          -- Branch A (Done, 348 lines): Matrix frames, Handshake hom-not-equiv, 3-voter coarse/tensor counterexample,
                         --                             Yosef–Zoe–Yosef partial observability, n-step seqFrame time monotonicity
  Decision.lean          -- Branch B (Done, 713 lines): Weighted frames, StructuralModel, PolicyProblem, EDT/CDT/TDT/UDT 1.0/1.1,
                         --                             Return of Bayes, Obs(C) bridge, MixedPolicy & Joyce ratification, precommitment
  Dilemmas.lean          -- Branch B (Done, 1,135 lines): All 12 classic benchmarks + 5-way separation theorem
  Structure.lean         -- Branch A/B (Done, 751 lines): Rectangular *-autonomous structure theorem, Exact Obs(C) ↔ lossless updating
                         --                               iff + 5-row coarse-world counterexample, parametric collider-bias &
                         --                               retrocausal exploitation, 2-player tensor duality, Wei Dai 2TDT-1CDT paradox
  InfraBayesian.lean     -- Branch C (Done, ~1,500 lines): Finite sa-measures, InfraDist, Walley Bid-Ask bridge,
                         --                                  3-way dynamic consistency hierarchy (Credal ⊊ Sub-Prob ⊊ sa-Measures),
                         --                                  InfraFrame & Chu duality, Knightian randomization, Causal Nirvana Trick,
                         --                                  4 Dilemma instantiations, & Zero-Error Transparent Newcomb phase collapse
  OpenMinded.lean        -- Branch D (Tracked): Partial-updatelessness lattice, Lizard World, Iterated CM, Branch Bargaining
  ModalBridge.lean       -- Branch E (Tracked): Connecting Chu(W) to Rati.Modal & Rati.LogicalInduction
  BoundedUDT2.lean       -- Branch F (Tracked): Intensional/timed frames, Unintentional Simulation, UDT 2 self-modification
```

*(Note: `Rati.lean` root imports can be updated only when the repository is quiet, or modules can be built directly via `lake build Rati.Cartesian.<Module>` without touching `Rati.lean`.)*

---

### C. Two New Structural Discoveries from Branch C (`Rati/Cartesian/InfraBayesian.lean`)

1. **Strict 3-Way Dynamic Consistency Hierarchy (`Plain Credal ⊊ Sub-Probability ⊊ Affine sa-Measures`)**:
   - On the 3-world credal set `coinCredal` ($\mu_1 = (1/2, 0, 1/2)$, $\mu_2 = (0, 1/4, 3/4)$) conditioning on Heads $\{H_1, H_2\}$:
     - **Plain credal Bayes updating** (per-measure renormalization) reverses strict preferences even at zero off-event payoff (`betB 0 ≻ betA 0` ex-ante $1/4 > 1/6$, reversed to $2/3 > 1/2$, `credal_bayes_reverses_preference`).
     - **Global-normalized sub-probability updating** ($b = 0$) fixes $u(T) = 0$, **yet still reverses strict preferences** as soon as off-event utility is nonzero (`betA 1 ≻ betB 1` ex-ante $5/6 > 3/4$, reversed to $1/2 > 1/3$, `subprob_reverses_preference_nonzero_off`).
     - **Affine `sa`-measure updating** (`infraUpdate`, preserving $b' = (b + \sum_{e \notin S} m(e) u_{\text{off}}(e))/Z$) satisfies exact global scaling $\Theta(f) = Z \cdot \Theta|_S(f)$ (`infraUpdate_exact_scaling`, `infraUpdate_dynamic_consistency`, `infraUpdate_inter`), eliminating the precommitment tax (`credal_and_subprob_precommitment_tax`).
2. **Zero-Support Phase Collapse of the Causal Nirvana Trick (`zeroErrorTransparentNewcomb_nirvana_collapse`)**:
   - Under any nonzero observation coverage (`HasFaithfulSupport`), our finite-`ℚ` **Causal Nirvana Trick** (`nirvanaSCM` — mechanically certified causal via `isCausalProblem_of_pred_indep`) reproduces UDT 1.1 **identically** on Opaque Newcomb, Transparent Newcomb (`ε = 1/100`), Parfit's Hitchhiker, and Counterfactual Mugging (`nirvana_trick_exact_of_faithful`).
   - **Surprise at exact zero error (`ε = 0`)**: In 100%-accurate Transparent Newcomb, where `Empty` is unreached under one-boxing, **for every finite `M : ℚ` (no matter how huge)**, every policy `π` is mimicked on `Empty` by the counterfeit two-boxing policy `π₀ := (Full ↦ 2box, Empty ↦ π Empty)`, avoiding Nirvana! Consequently `alwaysOneBox` collapses from `$1,000,000` to `≤ $0`, `id` collapses to `≤ $1,000`, and `alwaysTwoBox` becomes Nirvana-optimal! This proves `HasFaithfulSupport` is a **necessary** structural threshold, not merely a proof convenience.

---

## 7. Next Directions & Open Choices

With **Branches A, B, & C + Structural Expansions (#1, #3, #4)** complete (~6,675 lines, zero sorries), the highest-leverage next steps are:
1. **Branch D (Open-Minded & Bargaining UDT)** — formalizing the **Lattice of Partial Updatelessness**, *Lizard World*, *Iterated Counterfactual Mugging*, and **Cross-Branch Bargaining** (bridging directly to `Rati/Bargaining/`!).
2. **Internal Expansion (#2: Sequential Bellman Backward Induction on `seqFrame`)** — general $n$-step Return of Bayes vs. $n$-step precommitment gaps.
3. **Branches E & F (Modal–LIA Bridge & Resource-Bounded UDT 2)** — connecting `Chu(W)` directly back to `Rati/Modal/` (`Payor`, `BoundedDecision`) and `Rati/LogicalInduction/`.

---

## 8. Tracking Log (Ideas & Branch Status)

| Branch | Status | Target Files | Notes |
|---|---|---|---|
| **A: Core Cartesian Frames (`Chu(W)`)** | **Done** | `Rati/Cartesian/{Frames,Operations,Subagents,Examples}.lean` | Full `arXiv:2109.10996` + LW Sequence + 3 matrix counterexamples + `seqFrame` |
| **B: Policy-Level UDT/FDT & Dilemmas** | **Done** | `Rati/Cartesian/{Decision,Dilemmas}.lean` | SCM-derived `causalWorld`, `Obs(C)` bridge, `MixedPolicy`/Joyce ratification, precommitment, 12 dilemmas |
| **A/B Structural Expansions (#1, #3, #4)** | **Done** | `Rati/Cartesian/Structure.lean` | Rectangular `*-autonomous` closure, `Obs(C)` ↔ lossless updating iff + coarse counterexample, parametric blackmail, 2-player `⊗ᶜ`, `2TDT-1CDT` |
| **A/B Expansion (#2): $n$-Step Bellman** | Tracked | `Rati/Cartesian/Sequential.lean` (or `Decision.lean`) | $n$-step backward induction on `seqFrame` vs. predictor-coupled precommitment |
| **C: Finite Infra-Bayesian UDT** | **Done** | `Rati/Cartesian/InfraBayesian.lean` | `sa`-measures, Bid-Ask bridge, 3-way dynamic consistency, Knightian randomization, Causal Nirvana Trick + 4 Dilemmas + zero-error collapse |
| **D: Open-Minded & Bargaining UDT** | Tracked | `Rati/Cartesian/OpenMinded.lean` | Partial-updatelessness lattice, Lizard World, branch bargaining |
| **E: Modal & LIA Cartesian Frames** | Tracked | `Rati/Cartesian/ModalBridge.lean` | Garrabrant's logical-uncertainty open problem |
| **F: Resource-Bounded UDT 2** | Tracked | `Rati/Cartesian/BoundedUDT2.lean` | Unintentional simulation & compute-aware Newcomb |
