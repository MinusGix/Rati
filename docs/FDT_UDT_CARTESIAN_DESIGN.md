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

## 4. Tracked Research Branches

Below are the **6 modular branches** we can develop and track. **Branch A** is the clean algebraic core; **Branches B–F** build on A (and can be tackled in any order depending on interest).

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

---

## 5. Proposed Lean Module Layout

To keep the repository cleanly separated from `Rati/Bargaining/` (actively developed elsewhere) and `Rati/Modal/`, we can structure the new pillar cleanly as:

```text
Rati/Cartesian/
  Frames.lean            -- Branch A: CartesianFrame, ChuHom, Iso, Dual, Homotopy, Biextensionality (Ĉ)
  Operations.lean        -- Branch A: ⊕, &, 0, ⊤, ⊗, ⅋, ⊸, Ensure, Prevent, Ctrl, Obs, Incompatibility
  Subagents.lean         -- Branch A: coarse p°, curry C°, ◁, ◁₊ (Commit/Assume), ◁ₓ (External/Internal),
                         --           Decomposition Theorem, Time Monotonicity (Ctrl ↓, Obs ↑)
  Decision.lean          -- Branch B: Weighted frames, PolicyFrame, EDT / CDT / TDT / UDT 1.0 / UDT 1.1 / FDT,
                         --           Updateless Dominance, Dynamic Consistency, Return of Bayes
  Dilemmas.lean          -- Branch B: All 12 classic benchmarks (Newcomb, Transparent Newcomb, Smoking Lesion,
                         --           XOR/Mechanical Blackmail, Parfit, CM, Death in Damascus, 1-vs-2 Copy,
                         --           Stag Hunt, Absent-Minded Driver, Policy 5-and-10)
  InfraBayesian.lean     -- Branch C: Finite sa-measures, InfraDist, Maximin, Dynamic Consistency, Nirvana Trick
  OpenMinded.lean        -- Branch D: Partial-updatelessness lattice, Lizard World, Iterated CM, Branch Bargaining
  ModalBridge.lean       -- Branch E: Connecting Chu(W) to Rati.Modal & Rati.LogicalInduction
  BoundedUDT2.lean       -- Branch F: Intensional/timed frames, Unintentional Simulation, UDT 2 self-modification
```

*(Note: `Rati.lean` root imports can be updated only when the repository is quiet, or modules can be built directly via `lake build Rati.Cartesian.<Module>` without touching `Rati.lean`.)*

---

## 6. Recommended Execution Order & Open Choices

1. **Recommended Phase 1**: **Branch A (`Frames.lean` + `Operations.lean` + `Subagents.lean`)** — gives us the complete, rock-solid `Chu(W)` calculus (including Biextensionality ↔ Homotopy, Linear Logic connectives, `Obs` ↔ `&`, the Decomposition Theorem, and Multiplicative Time Monotonicity).
2. **Recommended Phase 2**: **Branch B (`Decision.lean` + `Dilemmas.lean`)** — immediately puts `ℚ`-weighted probability & utility onto Cartesian Frames, proving **Return of Bayes**, **Updateless Dominance**, **Dynamic Consistency**, and mechanically separating **EDT vs. CDT vs. TDT vs. UDT 1.0 vs. UDT 1.1** across all 12 classic dilemmas (including Wei Dai's 1-vs-2 bug and Absent-Minded Driver).
3. **Then branch out** based on where insight is highest:
   - **Branch C (Infra-Bayesianism)** if we want non-realizable learning, `sa`-measures, and the Nirvana trick;
   - **Branch D (Open-Minded / Bargaining UDT)** if we want the 2023–2024 frontier (Lizard World, Iterated CM, Partial Updatelessness Lattice, and cross-branch Nash/ROSE bargaining);
   - **Branch E / F (Modal–LIA Bridge & UDT 2)** if we want to connect directly back to our `Rati/Modal/` bounded-compute & LIA results!

---

## 7. Tracking Log (Ideas & Branch Status)

| Branch | Status | Target Files | Notes |
|---|---|---|---|
| **A: Core Cartesian Frames (`Chu(W)`)** | **Done** | `Rati/Cartesian/{Frames,Operations,Subagents,Examples}.lean` | Full `arXiv:2109.10996` + LW Sequence + 3 matrix counterexamples + `SeqFrame` |
| **B: Policy-Level UDT/FDT & Dilemmas** | **Done** | `Rati/Cartesian/{Decision,Dilemmas}.lean` | SCM-derived `causalWorld`, `Obs(C)` bridge, `MixedPolicy`/Joyce ratification, precommitment, 12 dilemmas |
| **C: Finite Infra-Bayesian UDT** | Tracked | `Rati/Cartesian/InfraBayesian.lean` | `sa`-measures, dynamic consistency, Nirvana trick |
| **D: Open-Minded & Bargaining UDT** | Tracked | `Rati/Cartesian/OpenMinded.lean` | Partial-updatelessness lattice, Lizard World, branch bargaining |
| **E: Modal & LIA Cartesian Frames** | Tracked | `Rati/Cartesian/ModalBridge.lean` | Garrabrant's logical-uncertainty open problem |
| **F: Resource-Bounded UDT 2** | Tracked | `Rati/Cartesian/BoundedUDT2.lean` | Unintentional simulation & compute-aware Newcomb |
