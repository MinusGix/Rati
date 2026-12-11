# Bargaining Philosophy, Open Tensions, & Generalizations Beyond ROSE

This note synthesizes philosophical and structural findings from formalizing CoCo, Shapley, and the ROSE value in `Rati/Bargaining/` alongside Diffractor's four-post sequence in `docs/papers/diffractor_bargaining/`. It records both **settled structural diagnostics** (including concrete counterexamples and proof sketches ready for Lean) and **open design directions** for generalizations of ROSE.

---

## 1. The Three-Layer Anatomy of ROSE

Many of ROSE's surprising behaviors—both its strengths and its coalitional pathologies—become much clearer when ROSE is decomposed into three independent commitments:

1. **Initiative semantics (chains instead of coalitions).** Each permutation $\sigma \in S_n$ models *logical priority* (who commits before whom). Inside a single ordering $\sigma$, the only alliances that form are strict prefixes $\{1, \dots, k\}$, and a prefix's value depends both on its internal ordering and on the ordering of the suffix after it. Whereas Shapley and CoCo treat the $2^n$ subsets as primitive, ROSE treats the $n!$ total orders as primitive.
2. **Selfish-counterfactual extraction.** Early movers extract surplus by offering later movers the minimal bribe that beats their *selfish* best response (never counting spiteful/punitive counterfactuals "what you'd do just to hurt me"). This layer does all the threat-resistance work.
3. **Uniform averaging over $S_n$.** Averaging with weight $1/n!$ acts as a veil of ignorance over logical priority. It assigns every subset $S$ the exact Shapley weight $s!(n-s)!/n!$ of appearing as a prefix, but always as an *ordered chain* rather than a simultaneous team.

Separating these layers lets us diagnose each issue accurately: side-action invariance lives in Layer 2; coalitional friction lives in Layer 1; endogenous timing and imprecision live in Layer 3.

---

## 2. Non-Productive Side-Actions & Exact Harm-Independent Proportionality

`Rati/Bargaining/NonProductive.lean` (and `MixedNonProductive.lean`) proves the exact characterization: adding an optional side-action `{noop ↦ 0, act ↦ δ}` for player $i_0$ leaves `roseVal` (and `mixedRoseVal`) invariant across all games **if and only if**:

$$\operatorname{IsNonProductive}(i_0, \delta) \iff \forall S \ni i_0,\ \sum_{j \in S} \delta_j \le 0 \iff \delta_{i_0} + \sum_{j \ne i_0} \max(\delta_j, 0) \le 0.$$

This clarifies the 3-player **coalitional looting** witness $\delta = (0, +10, -100)$: it is not a failure of ROSE's principle, but the same principle applied to coalition $\{0, 1\}$, which has a genuine joint selfish gain of $+10$ under transferable utility.

### Immediate Quantitative Theorem (Threat-Proportionality)

The exact `↔` invariance theorem is the zero-level set of a **two-sided, harm-independent quantitative bound** that follows in ~3 lines from `roseVal_singlePerturb_invariant_iff` and `roseVal_lipschitz` (`ROSE.lean`, Lipschitz constant $L_n = 2^n \cdot n$):

> **Proposition (Harm-Independent Side-Action Proportionality).**
> For any game $G$, actor $i_0$, and perturbation $\delta : \operatorname{Fin} n \to R$, let
> $$p(\delta) := \max\!\left(\delta_{i_0} + \sum_{j \ne i_0} \max(\delta_j, 0),\; 0\right) \ge 0.$$
> Then for every player $k \in \operatorname{Fin} n$ (and likewise per ordering $\sigma$ and for `mixedRoseVal`):
> $$\big|\operatorname{roseVal}(G + \delta)(k) - \operatorname{roseVal}(G)(k)\big| \le 2^n \cdot n \cdot p(\delta).$$

**Proof sketch:** Define $\tilde\delta := \operatorname{Function.update}\ \delta\ i_0\ (\delta_{i_0} - p(\delta))$—leaving all $j \ne i_0$ (including arbitrarily large negative collateral harms like $-100$ or $-10^9$) untouched. Then $\tilde\delta_{i_0} + \sum_{j \ne i_0} \max(\tilde\delta_j, 0) \le 0$, so `IsNonProductive i₀ δ̃` holds, giving $\operatorname{roseVal}(G + \tilde\delta) = \operatorname{roseVal}(G)$. Meanwhile, $G + \delta$ and $G + \tilde\delta$ differ in payoffs by at most $p(\delta)$ everywhere, so `roseVal_lipschitz` yields the bound immediately.

*Concrete check:* On the zero game with $\delta = (0, +10, -M)$ for any $M \ge 10$, player 2 loses exactly $10/3$ regardless of $M$—scaling strictly with the beneficiaries' gain ($10$), never the collateral damage ($M$). Contrast with CoCo (`cruciatus_exact_half_extortion`), where harm scales linearly with $M$.

---

## 3. Payoff Dominance: A 2-Player Artifact

`Rati/Bargaining/PayoffDominance.lean` establishes the exact boundary:
- For $n = 2$, Payoff Dominance holds (even per ordering and quantitatively: $R_0 - R_1 \ge \min_x (U_0 - U_1)(x)$) because efficiency makes the problem one-dimensional.
- For $n = 3$, it fails both with asymmetric agency (`roseVal_bystander_violates_payoff_dominance`) and with **100% symmetric causal agency** (`roseVal_fullSym3_violates_payoff_dominance`).

By shift invariance, Payoff Dominance is equivalent to requiring the value gap $R_0 - R_1$ to lie within the range of outcome-level utility gaps $(U_0 - U_1)(x)$. In a transferable-utility world where money moves freely, a non-constant gap $U_0 - U_1$ is strategic content (a third player can exploit differential stakes), not a ranking of bargaining power. The surviving normative principle is the constant-gap symmetry theorem (`roseVal_symmetric_const_payoff_dominance`), not general $n$-player Payoff Dominance.

---

## 4. Conditional Threats, PDAI, and the $G'_\varepsilon$ Duality

Diffractor's Open Question 2 notes that ROSE is invariant to *unconditional* burn buttons (`Prop 7`), but **not** to *conditional* threats: Alice can add an action $a'$ that pays her identically to $a$ pointwise, while ruining Bob unless he submits. With initiative, Alice can leverage $a'$ up to her Sub-Max cap.

### Pointwise-Dominated Action Invariance (PDAI)

A natural candidate axiom to rule out conditional threats is **PDAI**:
> If player $i$ gains an action $a'$ such that $\forall x,\ \forall k,\ U_k(a', x) \le U_k(a, x)$ for some existing (or mixed) action $a$, then all values are unchanged.

Note why the *"for every player $k$"* clause is required: checking only $U_i(a', x) \le U_i(a, x)$ would also delete *promises* (which are costly for $i$ ex post, holding others fixed, but benefit others).

### The $G'_\varepsilon$ Duality: Conditional Threats vs. Charitable-Option Hostage-Taking

PDAI looks tempting as a formalization of "you shouldn't get paid for things you'd never do holding others fixed." However, combining **PDAI + Continuity + Pareto + Maximin** exposes a sharp normal-form duality:

1. Start with $G = \{a\} \times \{b_1, b_2\}$:
   - $(a, b_1) \mapsto (0, 10)$, $(a, b_2) \mapsto (10, 0)$.
   - By Pareto + Maximin, $V(G) = (0, 10)$.
2. Add Alice's conditional threat $a'$ to form $G' = \{a, a'\} \times \{b_1, b_2\}$:
   - $(a', b_1) \mapsto (0, -100)$, $(a', b_2) \mapsto (10, 0)$.
   - Since $U(a', \cdot) \le U(a, \cdot)$ for both players, **PDAI** forces $V(G') = (0, 10)$.
3. Perturb $a$ down by $\varepsilon > 0$ to $a_\varepsilon$, forming $G'_\varepsilon$:
   - $(a_\varepsilon, b_1) \mapsto (-\varepsilon, 10)$, $(a_\varepsilon, b_2) \mapsto (10 - \varepsilon, 0)$.
   - $(a', b_1) \mapsto (0, -100)$, $(a', b_2) \mapsto (10, 0)$.
   - By **Continuity**, $\lim_{\varepsilon \to 0^+} V(G'_\varepsilon) = (0, 10)$. (Under PDAI + $L$-Lipschitz, $V_A(G'_\varepsilon) \le (L-1)\varepsilon$, and by positive scaling, scaling $G'_\varepsilon$ by $1/\varepsilon$ gives a game with stakes $10/\varepsilon$ where Alice still gets at most $L-1$.)
4. **Now read $G'_\varepsilon$ starting from $H = \{a'\} \times \{b_1, b_2\}$:**
   - In $H$, $b_1$ is strictly Pareto-dominated by $b_2$, so $V(H) = (10, 0)$.
   - $G'_\varepsilon$ is obtained from $H$ by giving Alice one extra action $a_\varepsilon$ that is **strictly dominated for Alice** (she loses $\varepsilon$ in every column) and **never reaches max surplus** ($10 - \varepsilon < 10$).
   - Yet PDAI + Continuity crashes Alice's payoff from $10$ down to $\approx 0$!

**Takeaway:** At $\varepsilon = 0$, the normal-form matrix $G'$ is genuinely ambiguous between two histories:
- *History 1:* Alice started with $a$ and invented a conditional threat $a'$.
- *History 2:* Alice started with $a'$ and gained a slightly costly generous option $a_\varepsilon$.

Because normal-form payoffs erase which action was the baseline, **PDAI is not a neutral deduction from "don't reward actions you'd never take."** It is a normative tie-breaker with a *benevolent-baseline bias*: whenever Alice is (nearly) indifferent between two actions, PDAI treats the one more generous to Bob as the true baseline and the harsher one as a threat—at the cost of **reverse hostage-taking**, where Bob captures massive surplus just because Alice *could* save him at tiny personal cost. (ROSE splits the difference on $G'$ at $(5, 5)$.)

### Why Smooth "Generosity Closure" ($T_K$) Fails

One candidate fix for Diffractor's Q2 is to smooth PDAI continuously inside ROSE's counterfactual bribe step by lifting Bob's credited utility to:
$$\tilde U_2(a, b) := \max_{a' \in A} \big(U_2(a', b) - K \cdot d_1(a, a')\big), \qquad d_1(a, a') := \max_{b' \in B} \big(U_1(a, b') - U_1(a', b')\big)^+.$$

This construction fails **both** Maximin Dominance and PDAI:
1. **Violates Maximin for every finite $K > 0$:** Consider `a1: (10, 0), (10, 0)` and `a2: (9, 10K + 1), (0, 0)`. Alice's maximin is $10$ (via `a1`), and $d_1(a_1, a_2) = 10$. Then $\tilde U_2(a_1, b_1) = 1$, forcing $\tilde S_1(a_1) = 9$ and $\tilde S_1(a_2) = 9$, while Bob's initiative yields $\tilde S_2(b_1) = 10K$ (leaving Alice $\le 10$ when yielding). Thus Alice averages $\le 9.5 < 10$.
2. **Breaks PDAI on the *other* player's initiative:** Take `a1: (100, 5), (0, 0)` and `a2: (0, 10), (50, 10)`, where $d_2(b_2, b_1) = 0$ gives $\tilde{\mathrm{init}}_2 = 5$. Adding the PDAI action `a': (100, -100), (0, 0)` (pointwise $\le a_1$ for both players) inflates $d_2(b_2, b_1)$ from $0$ to $100$, raising $\tilde{\mathrm{init}}_2$ from $5$ to $10$ (for $K \ge 1$; rescale $-100 \mapsto -100/K$ for arbitrary $K > 0$).

This reinforces the structural conjecture behind Q2: reconciling PDAI, Continuity, and Maximin Dominance (even in an extended toy case) likely faces a sharp impossibility barrier or forces severe charitable-option penalties.

---

## 5. Chains vs. Coalitions: $\alpha$-Core Failure & Recursive Block ROSE

### Refuting Suffix-Coalition Maximin and $\alpha$-Core Membership

The Bomb argument ("secede if you get less than your maximin") extends naturally to coalitions via the **$\alpha$-core**:
$$\forall S \subseteq N,\qquad \sum_{i \in S} R(i) \ge v_\alpha(S) := \max_{x_S} \min_{x_{-S}} \sum_{i \in S} U_i(x_S, x_{-S}).$$

Although the $\alpha$-core can be empty in general (e.g., majority/divide-the-dollar games), one might hope that ROSE lies in the $\alpha$-core whenever it is nonempty—or at least that in each ordering $\sigma$, every *suffix* coalition $\{k, \dots, n\}$ achieves its $\alpha$-maximin.

**Both conjectures are false.** Consider the 3-player, 4-outcome game where Player 1 is passive ($|A_1| = 1$) and Players 2 and 3 have 2 actions each:

| $(a_2, a_3)$ | $(U_1, U_2, U_3)$ | Sum |
|---|---|---|
| `(good, good)` | $(0, 10, 0)$ | $10$ |
| `(good, bad)` | $(0, -100, 10)$ | $-90$ |
| `(alt, good)` | $(4, 0, 0)$ | $4$ |
| `(alt, bad)` | $(4, 0, 0)$ | $4$ |

- **$\alpha$-maximin values:** $v_\alpha(\{1\}) = v_\alpha(\{2\}) = v_\alpha(\{3\}) = 0$, $v_\alpha(\{1,2\}) = 4$, $v_\alpha(\{1,3\}) = 4$, $v_\alpha(\{2,3\}) = 10$, $v_\alpha(\{1,2,3\}) = 10$.
- **Nonempty $\alpha$-core:** Every $(0, x, 10 - x)$ with $x \in [4, 6]$ lies in the $\alpha$-core.
- **Suffix-maximin failure in $\sigma = (1, 2, 3)$:**
  $$\mathbb{V}_{1:2} = \max(10 - 10,\; 4 - 0) = 4, \qquad \mathbb{V}_{2:2} = \max(10 - 10,\; 0 - 0) = 0 \implies \mathbb{V}^{(1,2,3)}_1 = 4.$$
  Hence suffix $\{2, 3\}$ receives only $10 - 4 = 6 < 10 = v_\alpha(\{2, 3\})$.
- **Full ROSE $\alpha$-core violation:** Across the 6 orderings, Player 1 gets $4$ in $(1,2,3), (1,3,2), (2,1,3), (3,1,2)$ and $0$ in $(2,3,1), (3,2,1)$, giving
  $$R(1) = \frac{8}{3}, \qquad R(2) + R(3) = \frac{22}{3} < 10 = v_\alpha(\{2, 3\}).$$

**Diagnosis:** In ordering $(1, 2, 3)$, players 2 and 3 are forced into a *strict chain* rather than acting as a simultaneous coalition. Player 2 must anticipate bribing Player 3 away from `(good, bad)` (worth $10$ to Player 3), which wipes out Player 2's extractable surplus on `good` and makes `alt` look equally attractive—letting passive Player 1 siphon off $8/3$ purely from the internal principal-agent friction between 2 and 3.

### Prefix–Suffix Duality, Suffix-Protected ROSE, & the Kingmaker Obstructions *(Proven in `SuffixROSE.lean`)*

Probing the $n \ge 3$ design space uncovered a remarkably sharp structural duality and two impossibility theorems:

| Architecture | All-Prefix $v_\alpha$ | All-Suffix $v_\alpha$ | Individual Maximin (Bomb) | Threat-Resistance (`IsNonProductive`) | Props 3–13 + $n=2$ `rose2` |
|---|---|---|---|---|---|
| **CoCo** | Partial | Partial | Yes | **No** (Cruciatus) | No |
| **Shapley-ROSE** | Partial | Partial | **No** (Bomb gets $-1/3$) | Yes | No |
| **Chain-ROSE (`ROSE.lean`)** | **Yes** (`initVal_prefix_ge_alphaMaximin`) | **No** (`chainFrictionGame`: $6 < 10$) | Yes | Yes | **Yes** |
| **Suffix-Protected ROSE (`SuffixROSE.lean`)** | **No** (`kingmakerGame`: $0 < 10$) | **Yes** (`suffixInitVal_suffix_ge_alphaMaximin`) | **Yes** | **Yes** | **Yes** |
| **Canonical 2-Block (`block2Val`)** | **Both $E$ and $\bar E$** (`block2Val_both_blocks_ge_alphaMaximin`) | **Both $E$ and $\bar E$** | **Yes** | **Yes** | Per-bipartition |

Four core theorems now characterize the exact $n \ge 3$ landscape (`SuffixROSE.lean`):

1. **Exact Prefix–Suffix Duality:**
   - Standard **Chain-ROSE** (`initVal`) always protects *every* prefix coalition $\{ \sigma(0), \dots, \sigma(k-1) \}$ (`initVal_prefix_ge_alphaMaximin`), but fails suffix protection on `chainFrictionGame`.
   - **Suffix-Protected ROSE** (`suffixInitId` / `suffixInitVal` / `suffixRoseVal`) fixes player `0` to $v$, recurses structurally on the $(n-1)$-player subgame `subgameHead G v`, and sets $P_{k+1} = \max_v \big(M_N(v) - \sum_{j \ge k} \mathrm{suffixInitId}(\mathrm{subgameHead}(G, v), j)\big)$. It satisfies **ALL of Diffractor's Propositions 3–13** for arbitrary $n$ (Pareto, Linearity, Shift, polynomial $2n^2$ `ℝ`-free Lipschitz, Surjection, exact `IsNonProductive` Threat-Resistance, Symmetry, Null Player, Individual Maximin [passing Bomb!], Sub-Max, First-Mover Monotonicity, and exact $n=2$ coincidence with `rose2`) **plus All-Suffix Coalitional $\alpha$-Maximin** (`suffixInitVal_suffix_ge_alphaMaximin`)!
2. **Non-Uniqueness of $N$-Player ROSE (`roseVal_ne_suffixRoseVal`):**
   On `chainFrictionGame`, `suffixInitVal 1 = (0, 0, 10)` (vs. Chain-ROSE `(4, 0, 6)`) and `suffixRoseVal 0 = 4/3 < 8/3 = roseVal 0` — proving that **Propositions 3–13 + $n=2$ coincidence do NOT uniquely characterize Chain-ROSE for $n \ge 3$**. (In fact, `suffixRoseVal chainFrictionGame = (4/3, 13/3, 13/3)` matches $\operatorname{Shapley}(v_\alpha)$ on `chainFrictionGame`!)
3. **The Kingmaker Obstructions (`kingmakerGame`):**
   Consider the 3-player, 3-outcome game where Player `1` is a **Null Player** ($U_1 \equiv 0$) choosing `Option Bool`: `some true ↦ (10, 0, 0)`, `some false ↦ (0, 0, 10)`, `none ↦ (0, 0, 0)`, while Players `0, 2` are passive (`PUnit`). Here $v_\alpha(\{0,1\}) = v_\alpha(\{1,2\}) = 10$ and $v_\alpha(\{0,2\}) = 0$, so `![0, 10, 0]` is the **unique** point in the nonempty $\alpha$-core (`kingmakerGame_alphaCore_unique`). Consequently:
   - **`no_joint_prefix_suffix_alphaMaximin`:** **No** Pareto + Sub-Max (or Null-Player) rule can satisfy *both* Prefix-2 and Suffix-2 $\alpha$-maximin simultaneously (since $(x_0 + x_1) + (x_1 + x_2) = 10 + x_1 \le 10 < 20$).
   - **`no_alphaCore_selection_with_subMax`:** **No** bargaining rule satisfying Sub-Max (or Null Player) can *always* select from a nonempty $\alpha$-core!
   The $\alpha$-core rewards a null "kingmaker" solely for holding unilateral distribution control over others' welfare, whereas Null Player / Sub-Max forbids a player with $U_1 \equiv 0$ from capturing surplus.
4. **Canonical Ordered-2-Block Evaluation (`block2Val`):**
   For any proper 2-block partition $(E, \bar E)$ of `Fin 3`, averaging Chain-ROSE over prefix-$E$ permutations when $|E|=2$ and Suffix-ROSE over prefix-$E$ permutations when $|E|=1$ guarantees **both** the early block $E$ and the late block $\bar E$ achieve at least their coalitional $\alpha$-maximin (`block2Val_both_blocks_ge_alphaMaximin`), alongside Pareto, Linearity, Lipschitz, Shift, Null Player, Individual Maximin, Sub-Max, and `IsNonProductive` Threat-Resistance.

---

## 6. Imprecise / Credal ROSE & Breakdown of Reflective Timing Stability at $n = 3$

Layer 3 of ROSE—uniform averaging with weight $1/n!$ over all permutations—is the least principled commitment of the three.

### Proven Breakdown of Reflective Timing Stability & Order-Invariance at $n = 3$ *(Proven in `Timing3.lean`)*

In `WeightedROSE.lean`, `rose2_timingMetaGame_fixedPoint` provides the strongest argument for uniform weights at $n = 2$: letting players simultaneously choose `commitEarly` vs. `wait` eliminates commitment tension ($\Lambda = 0$) and recovers `rose2 G` identically. That works at $n = 2$ only because `init_sub_yield_eq_commitmentPremium` forces **both players to share the exact same scalar commitment premium** $\Lambda_1 = \Lambda_2 = \Lambda(G)$, keeping their dominant timing choices tied.

In `Timing3.lean`, we prove that **both stability theorems break universally at $n = 3$** on the parallel-sum game `bosMpGame = BoS(0, 1) ⊕ MP(1, 2)` (where Player `1` plays commitment-favored BoS with $\Lambda = +10$ against Player `0` and adaptation-favored MP with $\Lambda = -2$ against Player `2`):

- **Identical Base Values & Timing Meta-Game:** Both Chain-ROSE (`roseVal`) and Suffix-ROSE (`suffixRoseVal`) assign `bosMpGame` the base value `![5, 6, 1]` (`bosMpGame_base_values`), and both linear-extension timing (`timingMetaGameN`) and ordered-2-block timing (`blockTimingMetaGame3`) produce the **exact same** 8-entry payoff table (`bosMpGame_timing_payoffs`).
- **Strict Dominant-Strategy Equilibrium:** `![commitEarly, commitEarly, wait]` is the unique strict dominant-strategy equilibrium, with payoff `![5, 5, 2]` (`bosMpGame_timing_strict_dominant`).
- **TU Timing Collusion (`timing3_tu_collusion_gap`):** Although `commitEarly` strictly dominates `wait` for Player `1` individually ($5 > 1$), switching Player `1` to `wait` moves the payoff from `(5, 5, 2)` to `(10, 1, 1)`—increasing coalition `{0, 1}`'s joint payoff from $10$ to $11 = v_\alpha(\{0, 1\})$ at Player `2`'s expense. Under transferable utility, Player `0` can bribe Player `1` off its dominant timing strategy!
- **Breakdown of Reflective Fixed Point (`timing3_chain_breaks_fixedPoint`, `timing3_suffix_breaks_fixedPoint`):**
  $$\operatorname{roseVal}(\operatorname{timingMetaGameN}(\text{bosMpGame})) = \operatorname{suffixRoseVal}(\operatorname{blockTimingMetaGame3}(\text{bosMpGame})) = \Big(\frac{11}{2},\; 5,\; \frac{3}{2}\Big),$$
  which equals **neither** the base value `(5, 6, 1)` **nor** the dominant-strategy equilibrium `(5, 5, 2)`.
- **Breakdown of Timing Order-Invariance (`timing3_not_orderInvariant`):** Unlike $n = 2$ ($\Lambda = 0$), one round of endogenous timing does *not* eliminate order sensitivity: Chain-ROSE yields `(6, 5, 1)` on `(0, 1, 2)` vs. `(5, 5, 2)` on `(0, 2, 1)`, and Suffix-ROSE yields `(5, 5, 2)` on `(0, 1, 2)` vs. `(6, 5, 1)` on `(1, 0, 2)`.

*(Moreover, in `ImpreciseROSE.lean`, credal envelopes over order polytopes cleanly diagnose this: instead of masking commitment-order ambiguity behind an unstable $1/n!$ average, they preserve exact Walley lower/upper bounds.)*

### The Imprecise / Walley Alternative (Bridging `WeightedROSE.lean` and `Imprecise.lean`)

Rather than forcing a sharp point via an arbitrary $1/n!$ prior over logical time, treat logical priority as **Knightian / imprecise uncertainty**:

- **The ROSE Order Polytope:** `WeightedROSE.lean` already shows that *every* per-ordering axiom of ROSE (Pareto, Linearity, Shift, Lipschitz, Surjection/Redundancy, Unified Perturbation / NonProductive, Null Player, Maximin, Sub-Max, and 2-player Payoff Dominance) holds across the entire simplex $\Delta(S_n)$, i.e., for every point in
  $$\mathcal{P}_{\mathrm{ROSE}}(G) := \operatorname{conv}\big\{\operatorname{initVal}(G, \sigma) \mid \sigma \in S_n\big\} \subseteq \mathbb{R}^n.$$
- **Credal Ordering Sets $\mathcal{W} \subseteq \Delta(S_n)$:** When partial causal/temporal or computational structure is known (e.g., a causal DAG $\preceq$ restricting to linear extensions $\mathcal{L}(\preceq) \subseteq S_n$, or a set of plausible timing distributions $\mathcal{W}$), the bargaining solution is the **imprecise credal set**
  $$\mathcal{R}_{\mathcal{W}}(G) := \big\{\operatorname{weightedRoseVal}(G, w) \mid w \in \mathcal{W}\big\},$$
  with lower/upper previsions (bid/ask bounds) for each player:
  $$\underline{R}_{\mathcal{W}}(G, i) = \inf_{w \in \mathcal{W}} \operatorname{weightedRoseVal}(G, w, i), \qquad \overline{R}_{\mathcal{W}}(G, i) = \sup_{w \in \mathcal{W}} \operatorname{weightedRoseVal}(G, w, i).$$
- **Natural collapse when ambiguity vanishes:** By `orderInvariant_two_iff_commitmentPremium_zero`, whenever $\Lambda(G) = 0$ (no commitment-order tension), $\mathcal{P}_{\mathrm{ROSE}}(G)$ collapses to a **unique sharp point**. Whenever $\Lambda(G) \ne 0$, the interval width $[\underline{R}, \overline{R}]$ faithfully reports the *actual commitment-order ambiguity* instead of hiding it behind a uniform average.
- **Unified framework with `Rati/LogicalInduction/Imprecise.lean`:** A player's lower ROSE bound $\underline{R}_{\mathcal{W}}(G, i)$ is a superlinear expectation functional (coherent lower prevision in Walley's sense), linking imprecise bargaining directly to bid-ask logical induction and infra-Bayesianism.

---

## 7. Why Normal-Form Games Are Too Lossy: Negotiational Physics & the Merlin–Cruciatus Isomorphism

Taken together, the formal results in `AlphaCore.lean`, `SuffixROSE.lean`, `Timing3.lean`, and `ImpreciseROSE.lean` expose a structural flaw in treating **bare normal-form games** $U : \prod_i A_i \to \mathbb{Q}^n$ as a self-contained foundation for rational multi-agent bargaining.

### The $n = 2$ Mirage

At $n = 2$, four distinct structural properties accidentally coincide:
1. **Prefix = Suffix = Individual:** Every proper coalition is a singleton, so prefix $\alpha$-maximin, suffix $\alpha$-maximin, and individual maximin are identical.
2. **Unique Recursion:** There are no intermediate players, so Chain-ROSE and Suffix-ROSE collapse identically to `rose2`.
3. **Symmetric Commitment Tension:** Both players share the same scalar commitment premium $\Lambda_1 = \Lambda_2 = \Lambda(G)$, so endogenous timing keeps them tied and turns $50/50$ into a reflective fixed point (`rose2_timingMetaGame_fixedPoint`).
4. **No Coalitional TU Manipulation:** There are no proper multi-player sub-coalitions that can use side-payments to distort an individual's dominant timing strategy.

At $n \ge 3$, **all four coincidences shatter simultaneously**. A bare payoff tensor simply erases the **negotiational physics** needed to pin down a unique deal:
- **Causal / logical commitment structure** — who can credibly bind before whom (`ImpreciseROSE.lean`, causal-DAG linear extensions).
- **Coalitional coordination / friction structure** — which subsets can negotiate internally without principal-agent friction (Chain-ROSE vs. Suffix-ROSE vs. `block2Val` in `SuffixROSE.lean`).
- **Timing & side-payment protocol** — whether sub-coalitions can bribe members off individually dominant timing choices (`Timing3.lean`, TU timing collusion).
- **Default baseline / ownership / rights structure** — what happens *without* an agent's active participation (the Merlin–Cruciatus isomorphism below).

### The Merlin–Arthur–Mordred Paradox & the Merlin–Cruciatus Isomorphism

Consider the **Bloodline Door** framing of `kingmakerGame`:
> Only **Merlin** (Player `1`, with $U_{\text{Merlin}} \equiv 0$ over physical outcomes) can touch an ancient bloodline door. Both **Arthur** (Player `0`) and **Mordred** (Player `2`) have keys, and only one can gain the $10$ of power inside: `open_Arthur ↦ (10, 0, 0)`, `open_Mordred ↦ (0, 0, 10)`, `stay_home ↦ (0, 0, 0)`.

Intuitively, **Merlin is clearly offering something of genuine value** (without him, nobody gets the $10$), *and yet* Arthur and Mordred aren't dumb — they shouldn't blindly bid each other down to $0$ (or $\varepsilon$) in a cutthroat Bertrand auction! Comparing the four canonical solution concepts on this exact game (a classic 1-seller / 2-buyer **Glove Game**) reveals a remarkable tension:

| Solution Concept | `(Arthur, Merlin, Mordred)` | Underlying Negotiational Physics |
|---|---|---|
| **$\alpha$-Core** (`kingmakerGame_alphaCore_unique`) | `(0, 10, 0)` | **Uncoordinated Bertrand auction:** Arthur & Mordred cannot commit to a buyers' cartel, so they outbid each other to $10 - \varepsilon$ and Merlin captures 100%. |
| **Buyers' Cartel + 50/50** | `(2.5, 5, 2.5)` | **Arthur & Mordred unionize** as one collective buyer facing Merlin bilaterally, splitting the $10$ evenly (`5` to Merlin, `2.5` each to Arthur & Mordred). |
| **CoCo / $\operatorname{Shapley}(v_\alpha)$** | `(5/3, 20/3, 5/3)` ($\approx 1.67, 6.67, 1.67$) | **Symmetric coalitional arrival:** Merlin gets $2/3$ as the indispensable veto player, while Arthur & Mordred each retain $1/6$ because Merlin still needs one of them. |
| **ROSE (Chain & Suffix)** | `(5, 0, 5)` | **Strict Sub-Max / Null-Player (`U_Merlin ≡ 0 ⟹ V_Merlin = 0`):** ROSE awards Merlin **nothing**! |

Why does ROSE give Merlin **$0$** — even when Merlin is a skilled benefactor, doctor, or locksmith unlocking $+10$ of value — whereas CoCo gives Merlin $20/3$?

**Because under Shift-Invariance, Merlin and Cruciatus are mathematically isomorphic!**
- Take 2-player **Cruciatus** (an extortionist threatening to torture Bob): `peace ↦ (0, 0)`, `torture ↦ (0, -10)`.
- Shift Bob's utility by $+10$ (`U_Bob' = U_Bob + 10`).
- You obtain **2-player Merlin / Doctor** (a benefactor unlocking $+10$ for Arthur): `open_door ↦ (0, 10)`, `stay_home ↦ (0, 0)`!
- Likewise, shifting `kingmakerGame` by `(-10, 0, -10)` turns Merlin opening the bloodline door into a **trolley-switch / two-hostage villain** choosing whether to harm Mordred `(0, 0, -10)`, harm Arthur `(-10, 0, 0)`, or harm both `(-10, 0, -10)`!

Consequently, **any** normal-form bargaining solution satisfying **Shift-Invariance** (`V(G + c) = V(G) + c`) is **mathematically blind** to the difference between *providing a positive service* and *refraining from inflicting harm*:
- **CoCo** pays Merlin (`+5` in 2-player, `+20/3` in 3-player) — which forces CoCo to pay **Cruciatus** identically for not torturing you.
- **ROSE** refuses to pay Cruciatus (`0`, via Sub-Max / Null Player) — which forces ROSE to pay **Merlin / the Doctor** `0` (and even if touching the door costs Merlin $-1$ effort, Sub-Max caps Merlin's net profit at `≤ 0`, reimbursing effort at cost with zero surplus!).
- **And in TU games, the Null-Player axiom secretly clashes with Transferable Utility:** saying $U_{\text{Merlin}} \equiv 0$ over physical outcomes does *not* mean Merlin is indifferent once side-payments exist — Merlin values wealth/transfers! In characteristic-function games (Shapley), a null player has zero *marginal contribution* ($v(S \cup i) = v(S)$); ROSE's normal-form "Null Player" (`U_i ≡ 0 ⟹ V_i = 0`) is really **"Zero-Intrinsic-Stake Player"**, which conflates having no personal stake in the door's contents with contributing no value.

**The takeaway for Negotiational Physics:** To simultaneously (1) pay Merlin a fair share for unlocking value, (2) prevent Arthur & Mordred from getting crushed to `0` by Bertrand auction dynamics, and (3) refuse to pay Cruciatus for not torturing Bob, a bargaining theory **must go beyond bare normal-form games + Shift-Invariance**. At minimum, the model must carry an explicit **non-cooperation / status-quo baseline** (distinguishing *withholding cooperation* from *active harm* — i.e., basic property/agency boundaries) alongside the causal/coalitional structure governing who can commit and who can form buyers' cartels.

---

### Contact-Time Invariance: Deriving the Baseline Instead of Stipulating It *(Proven in `ContactTime.lean`)*

A stipulated baseline or rights structure is the wrong target: it is the shadow left when a longer history is truncated to its last stage. At exactly zero cost and with no history, Merlin and Cruciatus *are* the same object, and no axiom on the bare final-stage tensor can separate them. Once acquiring the capability is itself a move with sunk cost $c$, "do not acquire" is a canonical zero that nobody stipulated, and the two meta-games are no longer shift-isomorphic.

`ContactTime.lean` models a two-sided **pre-contact stage** (`PreContact`): each player unilaterally picks a stage action at a sunk cost, then the continuation game is bargained. A *late rule* may read the whole history; a history-blind one (`historyBlind V`) sees only the continuation. **Contact-time invariance** requires that stage play anticipating the late rule reproduces what the early rule assigns to the full game: the outcome may not depend on *when* negotiation begins. It comes in a strong form (`ContactTimeInvariantAt`: every stage equilibrium) and a weak form (`WeaklyContactTimeInvariantAt`: some stage equilibrium).

**A derived disagreement point.** A player's **go-it-alone value** (`PreContact.goAlone₁/₂`) is their best net payoff from any stage choice followed by taking only their continuation security level (pure maximin). It is computed from the history; it is not an input.

- **Characterization (`supports_iff`, `supports_iff_pareto`):** an outcome that exhausts the full-game surplus is supported by a secure late rule **iff** some efficient stage profile gives each player at least their go-it-alone value. Requiring the late rule to be Pareto in *every* continuation costs nothing: the witness `targetRule` gives a lone deviator their security level and the other player all the rest, so no surplus is burned to deter deviation.
- **Existence (`supportable_iff_goAlone_add_le`):** some outcome is supportable iff the go-it-alone values fit inside the surplus at an efficient profile. When they do not (each side does better racing ahead alone), no rule of this kind can deliver efficiency.
- **The derived-default split (`PreContact.splitOutcome`):** go-it-alone value plus half the remaining surplus. It is supported whenever anything is (`splitOutcome_supported`), and for one-sided stages with strictly positive surplus it is the outcome of the *only* stage equilibrium (`splitOutcome_uniquelySupported`).

| Game | Pure-maximin split | `undomFloor` (IESDS) split | ROSE | CoCo |
|---|---|---|---|---|
| Merlin: door worth $v$, acquired at cost $c$ | $\big(\tfrac{v-c}{2}, \tfrac{v-c}{2}\big)$ (`merlin_splitOutcome`) | $\big(\tfrac{v-c}{2}, \tfrac{v-c}{2}\big)$ (`merlin_undom_splitOutcome`) | $(0, v - c)$ | $\big(\tfrac{v-c}{2}, \tfrac{v-c}{2}\big)$ (`merlin_full_coco`) |
| Cruciatus: harm $d$, acquired at cost $c > 0$ | $(0, 0)$ (`cruciatus_acquired_splitOutcome`) | $(0, 0)$ (`destructive_capability_earns_nothingF`) | $(0, 0)$ | $\big(\tfrac{d-c}{2}, -\tfrac{d-c}{2}\big)$ (`cruciatus_full_coco`) |
| Cruciatus: harm $d$, endowed ($\varepsilon = 0$) | $\big(\tfrac{d}{2}, -\tfrac{d}{2}\big)$ (`cruciatus_endowed_splitOutcome`) | $\big(\tfrac{d}{2}, -\tfrac{d}{2}\big)$ (`cruciatus_endowed_undom_splitOutcome`) | $(0, 0)$ | $\big(\tfrac{d}{2}, -\tfrac{d}{2}\big)$ (`cruciatusGame_coco`) |
| Endowed costly threat: $(-\varepsilon, -d)$, $\varepsilon > 0$ | $\big(\tfrac{d}{2}, -\tfrac{d}{2}\big)$ (`costlyCruciatus_maximin_splitOutcome`) | **$(0, 0)$** (`costlyCruciatus_undom_splitOutcome`) | $(0, 0)$ | $(0, 0)$ if $\varepsilon \ge d$; $\big(\tfrac{d-\varepsilon}{2}, -\tfrac{d-\varepsilon}{2}\big)$ if $\varepsilon \le d$ |
| Bundled Merlin + costly threat: door $v$ + $(-\varepsilon, -d)$, cost $c$ | $\big(\tfrac{v-c+d}{2}, \tfrac{v-c-d}{2}\big)$ (`bundledDoor_maximin_splitOutcome`) | **$\big(\tfrac{v-c}{2}, \tfrac{v-c}{2}\big)$** (`bundledDoor_undom_splitOutcome`) | $(0, v - c)$ | — |
| Profitable predation: steal $g$, loss $l$, cost $0 < c < g$ | Unsupportable (`predation_unsupportable`) | Unsupportable (`predation_undom_unsupportable`) | $(g - c, -(g - c))$ | — |
| Sale: seller values at $r$, buyer at $v$ | $\big(r + \tfrac{v-r}{2}, \tfrac{v-r}{2}\big)$ (`sale_splitOutcome`) | $\big(r + \tfrac{v-r}{2}, \tfrac{v-r}{2}\big)$ (`sale_undom_splitOutcome`) | $(r, v - r)$ (`rose2Rule_saleGame`) | $\big(r + \tfrac{v-r}{2}, \tfrac{v-r}{2}\big)$ (`saleGame_coco`) |

- **Threat-resistance as a theorem (`destructive_capability_earns_nothing`, `destructive_capability_earns_nothingF`):** if a *stand-alone* capability has no surplus of its own (`maxSurplus H ≤ 0`) and costs anything to acquire, *every* supportable surplus-exhausting outcome is $(0, 0)$. No threat-resistance axiom is used, only surplus exhaustion and security floors. In particular CoCo at the root, which pays $(d-c)/2$ for an unbuilt device, is unsupportable by any feasible secure late rule (`coco_root_cruciatus_unsupportable`).
- **Boundaries of pure-maximin security (§9 of `ContactTime.lean`):**
  1. *Profitable negative-sum predation (`predation_unsupportable`):* when `H.security₁ > c` (e.g., stealing `g` at deadweight loss `l` with acquisition cost `0 < c < g`), `maxSurplus P.full = 0` is uniquely attained at `false`, yet `goAlone₁ = g - c > 0` while `goAlone₂(false) = 0`. Ex-post security in the null continuation prevents the victim from credibly paying `g - c` after `false`, so *no* feasible, secure late rule supports any efficient outcome (`destructive_capability_earns_nothing` holds vacuously here).
  2. *Endowed suicidal & costly threats (`costlyCruciatus_maximin_splitOutcome`):* pure maximin ignores `u₁`, so even a *suicidal* threat `(-ε, -d)` with `ε > d` tanks `security₂` to `-d` and pays `(d/2, -d/2)` — strictly worse than CoCo, which pays `(0, 0)` when `ε ≥ d` (`costlyCruciatusGame_coco_suicidal`).
  3. *Bundled acquired threats (`bundledDoor_maximin_splitOutcome`):* `destructive_capability_earns_nothing` only covers stand-alone destructive capabilities. Bundling a costly or suicidal threat `(-ε, -d)` with a productive Merlin door (`v`, cost `c < v`) makes `t₁ = true` efficient and `goAlone₂(true) = -d`, causing pure-maximin `splitOutcome` to extract `d/2` from the victim.
- **Fixing the security floor via IESDS (`ContinuationFloor`, `iesdsFloor`, `undomFloor`, §10 of `ContactTime.lean`):**
  The entire characterization (`targetRuleF_spec`, `supportsF_iff_pareto`, `splitOutcomeF_uniquelySupported`, `destructive_capability_earns_nothingF`) requires only that a continuation floor `(val₁, val₂)` satisfy `val₁ G + val₂ G ≤ maxSurplus G`. Iterated elimination of strictly dominated pure strategies (`iesdsFloor k`, with `iesdsFloor 0 = maximinFloor` and `undomFloor := iesdsFloor 1`) satisfies feasibility (`iesdsSec_add_le_maxSurplus`), round-monotonicity (`iesdsSec₁_mono`, `iesdsSec₂_mono`), and shift-invariance of surviving sets (`iesdsSets_shift`). Switching from `maximinFloor` to `undomFloor`:
  - Kills **every endowed costly or suicidal threat** for any `ε > 0` (`costlyCruciatus_undom_splitOutcome`), beating *both* pure maximin (`d/2`) and CoCo (`(d - ε)/2` for `ε < d`, `costlyCruciatusGame_coco_extort`).
  - Kills **every bundled acquired costly threat** (`bundledDoor_undom_splitOutcome`, `bundledDoor_undom_uniquelySupported`), restoring `((v-c)/2, (v-c)/2)` as the unique stage equilibrium.
  - Preserves Merlin (`merlin_undom_splitOutcome`), Sale (`sale_undom_splitOutcome`), and acquired Cruciatus (`destructive_capability_earns_nothingF`).
  - Pinpoints the exact `ε = 0` boundary (`cruciatus_endowed_undom_splitOutcome`): an endowed, literally zero-execution-cost threat is only weakly dominated, not strictly dominated. Because `iesdsSets` is shift-invariant, eliminating weakly dominated actions instead would simultaneously delete `closed` in `doorGame v` and recreate ROSE's Merlin hold-up.
- **Universal hold-up (`rose2_passive`):** against a passive counterpart, ROSE gives the sole actor exactly $\max_a u_1$ and hands all remaining surplus to the other player.
- **ROSE is recursion-consistent (`rose2_recursion_consistent`):** if stage 0 is *itself bargained*, substituting ROSE continuation values reproduces ROSE on the full game (under product actions and a passive counterpart). The defect on Merlin is specific to moves made before contact.
- **History-blind ROSE under-invests (`rose2_merlin_not_weakly`)** and **ROSE at the root is knife-edge:** it is supportable (`rose2_root_merlin_weaklyContactTimeInvariant`), yet under *every* feasible, secure late rule not building is then an equilibrium too (`rose2_root_merlin_not_strongly`). The investor needs a strictly positive share, which the derived-default split provides (`merlin_split_uniquelySupported`).
- **History-blind CoCo over-arms (`coco_arms_iff`, `coco_not_weakly`):** for cost $c < d/2$, building the device is the unique stage equilibrium, wasting $c$.
- **History-blind impossibility:** a history-blind Pareto late rule that is even weakly contact-time invariant for every sunk cost below the surplus must give the investor the *entire* surplus (`weaklyContactTimeInvariant_forces_full_appropriation₁/₂`). The same continuation game can arise from either player's investment, so no history-blind Pareto rule works for both (`no_historyBlind_pareto_weaklyContactTimeInvariant`), with no symmetry assumption. Shift-invariance applied to the truncated game *is* sunk-cost blindness.

Ex-ante efficiency is then a *theorem* (surplus exhaustion at the root plus invariance), not an axiom demanding cooperation.

**Extensive-form contingent plans & multi-stage recursion *(Proven in `ExtensiveContact.lean`)*:**
Moving from single-stage product actions `(S₁ × A, S₂ × B)` to arbitrary-depth extensive-form trees (`StageGame R` over bundled finite action types `FinAct`, with dependent Sigma–Pi contingent-plan strategies `Strat₁`/`Strat₂` and canonical flattening `toNormalForm`) settles two of the three boundaries above and sharpens the characterization of threat-resistance:
1. **Bellman dynamic programming (`StageGame.maxSurplus_toNormalForm`, `security₁_toNormalForm`, `security₂_toNormalForm`):** flattened contingent-plan surplus and pure-maximin security coincide identically with recursive Bellman maximin; for one-sided stages, `P.fullExt.security₁ = P.goAlone₁` (`PreContact.security₁_fullExt_oneSided`), and contingent plans weakly raise security over product actions (`security₁_full_le_fullExt`, `security₂_full_le_fullExt`).
2. **Contingent-plan breakdown of ROSE & normal-form vs. subgame `undomFloor` (`burnThreatPre v d`):** on a 1-sided zero-cost stage where `cont true` splits `2v` and `cont false` is `(v, v)` plus a strictly dominated suicidal burn button `(-d, -d)`:
   - Backward substitution of ROSE ignores `(-d, -d)` and yields `(v, v)` (`rose2_burnThreatPre_reduced`), while `rose2` on the contingent-plan game `fullExt` yields `(v / 2, 3 * v / 2)` (`rose2_burnThreatPre_fullExt`) — **breaking `rose2_recursion_consistent` for `|B| ≥ 2`** (`rose2_not_recursion_consistent_contingent`).
   - **ROSE loses threat-resistance under extensive-form lifting** (`rose2_contingent_not_burn_resistant`): adding a strictly dominated suicidal burn button inside `cont false` raises Player 2's `fullExt` ROSE payoff from `v` (`rose2_cleanPre_fullExt`) to `3v/2`, because committing to detonate on an unreached off-path branch costs Player 2 zero!
   - **Flattened vs. subgame-recursive `undomFloor` (`undomFloor_flattened_vs_subgame`):** in `fullExt`, the off-path burn plan ties on `s₁ = true` and is only *weakly* dominated, so flattened `undomFloor` drops Player 1's security to `0`, whereas **subgame-recursive `undomFloor`** eliminates `(-d, -d)` inside `cont false` and secures `v > 0`. This pins down the exact structural lesson for deep game modeling: **threat-resistance cannot live solely on flattened normal-form representations — elimination must respect sequential subgame structure.**
3. **Multi-stage `TreeRule`, Bellman floor emergence, & multi-stage threat-resistance:** for arbitrary-depth history-aware rules `TreeRule T` and any `FloorFamily R` (`maximinFamily`, `iesdsFamily k`, `undomFamily`):
   - Leaf floor-security + weak subgame-perfect contact-time invariance (`IsWeakSubgameCTI`) **automatically imply** Bellman floor-security `StageGame.floorRec₁/₂` at every ancestor node (`TreeRule.subgameCTI_ge_floorRec`).
   - **Multi-stage derived threat-resistance (`multiStage_destructive_earns_nothing`):** any arbitrary-depth destructive subtree `H` (`H.maxSurplusRec ≤ 0`) acquired at cost `c > 0` forces every feasible, leaf-secure, subgame-CTI `TreeRule` with Pareto root to pay `(0, 0)` at the root.
4. **Carried-target midpoint recursion (`carriedRule`) & 2-stage Cruciatus → Merlin (`cruciatusMerlinTree`):**
   - On 2-stage Cruciatus → Merlin (`c₀ > 0`, `0 < c₁ < v`, `ε > 0`), **maximal punishment (`targetRule`-style crushing Player 1 to `0` off-path) fails strong off-path invariance** (`maxPunish_cruciatusMerlin_strict_requires_pos`): any Pareto, `undomFamily`-secure, strictly subgame-perfect CTI rule *must* pay Player 1 strictly more than `0` in the armed Stage-1 subgame, or else not building Merlin is also an off-path equilibrium.
   - Our recursive **`carriedRule`** (`carriedRule_spec`, arbitrary-depth `OneSidedTree`) carries a promised target on-path `(w₁ + c₁ t, w₂)` and uses the interior midpoint `(a + min(M' - floor₂', w₁ + c₁ s₁)) / 2` off-path — strictly deterring deviations *without* vindictive floor-crushing. On 2-stage Cruciatus → Merlin (`cruciatusMerlin_carriedRule_spec`), `carriedRule` under `undomFamily` yields `((v - c₁)/2, (v - c₁)/2)` (Cruciatus earns `0`), is Pareto at every node, `undomFamily`-secure at every leaf, and has a **strict** (hence unique) stage equilibrium at Stage 0, on-path Stage 1, and off-path Stage 1.

**Pinpointing extensive-form threat-resistance *(Proven in `ThreatCharacterization.lean`)*:**
Lifting `undomFloor` to the full **IESDS fixed point** (`iesdsFix`, stabilizing within `card A + card B` rounds via `iesdsSets_stabilize`; `iesdsFixFloor` / `iesdsFixFamily`) yields a sharp, four-part characterization of threat-resistance across leaves, stage branches, and Diffractor's Q2 / $G'_\varepsilon$ conditional-threat duality:
1. **Leaf-level strict-dominance invariance (`iesdsFixFloor_addAction₁_strictDom`, `iesdsFixFloor_addAction₁_nonSurplus_invariant`):** adding *any* strictly dominated pure action for Player 1 — even a conditional threat with arbitrary collateral harm `p₂ b` — leaves **both** `iesdsFixSec₁` and `iesdsFixSec₂` identically unchanged (proven via an exact inductive sandwich `iesdsSets_addAction₁_sandwich`). By contrast, 1-round `undomFloor` can temporarily drop the *actor's* own floor (`v → 0`) when a suicidal action delays the opponent's elimination (`undomFloor_oneRound_drops_actor`), whereas full `iesdsFixFloor` restores `(v, v)`.
2. **Exact stage-branch threat-resistance characterization (`addStepBranch_invariant_iff`, `addStepBranch_carriedRule_invariant`):** adding an acquired stage-0 subtree `(c_new, H)` to a `OneSidedTree` leaves the entire derived bargaining triple `(maxSurplusRec, goAlone₁ Φ, floor₂ Φ)` — and every carried-target outcome — invariant **if and only if**:
   - `H.maxSurplusRec - c_new ≤ T.maxSurplusRec` (**non-productive**: creates no new social surplus), AND
   - `H.goAlone₁ Φ - c_new ≤ T.goAlone₁ Φ` (**non-predatory**: gives Player 1 no unilateral gain),
   with **zero** restriction on `H`'s harm to Player 2 — the exact extensive-form analogue of ROSE's normal-form `IsNonProductive` cone (`δ₁ + δ₂ ≤ 0 ∧ δ₁ ≤ 0`).
3. **Complete Q2 / $G'_\varepsilon$ conditional-threat taxonomy under `iesdsFixFamily`:**

| Q2 Variant | `iesdsFixFloor` / `iesdsFixFamily` | ROSE | PDAI + Continuity |
|---|---|---|---|
| Base game $G$: `(0, v)` vs `(v, 0)` | $(0, v)$ (`q2Base_iesdsFix_split`) | $(0, v)$ | $(0, v)$ |
| Endowed costly conditional threat $G'_{\text{threat},\varepsilon}$ ($\varepsilon > 0$) | **$(0, v)$** (`q2CostlyThreat_iesdsFix_split`) | $(v/2, v/2)$ (approx) | $(0, v)$ |
| Charitable-option perturbation $G'_{\text{charity},\varepsilon}$ ($\varepsilon > 0$) | **$(v, 0)$** (`q2CharityPerturb_iesdsFix_split`) | $(v/2, v/2)$ (approx) | **$\approx (0, v)$** (reverse hostage!) |
| Endowed exact-tie conditional threat $G'$ ($\varepsilon = 0$) | $(v/2, v/2)$ (`q2CondThreat_endowed_split`) | $(v/2, v/2)$ | $(0, v)$ |
| **Acquired** exact-tie conditional threat $G'$ ($\varepsilon = 0$, cost $c > 0$) | **$(0, v)$** (`q2CondThreat_acquired_earns_nothing`) | $(0, v)$ (backward) | $(0, v)$ |

   Thus `iesdsFixFamily` + contact-time invariance simultaneously (a) kills every endowed *costly* conditional threat ($\varepsilon > 0$, via 2-round IESDS), (b) completely avoids PDAI + Continuity's charitable-option reverse hostage-taking ($G'_{\text{charity},\varepsilon} \mapsto (v, 0)$), (c) kills even *zero-execution-cost* conditional threats whenever acquisition costs $c > 0$, and (d) splits the difference at $(v/2, v/2)$ **only** at the exact measure-zero point ($c = 0, \varepsilon = 0$) where History 1 (invented threat) and History 2 (charitable option) are genuinely indistinguishable.

**Two-sided multi-stage carried targets & mixed-strategy IESDS *(Proven in `TwoSidedCarried.lean` & `MixedIESDS.lean`)*:**
1. **Two-sided multi-stage carried-target recursion (`TwoSidedCarried.lean`):**
   - Lifts `OneSidedTree` and `carriedRule` to arbitrary-depth simultaneous-move two-sided `StageGame R` trees via `StagePlan`, recursive `StagePlan.goAlone₁/₂`, and the universal lower bound `TreeRule.follows_ge_goAlone`.
   - `carriedRule2` (`carriedRule2_spec`) reimburses both sunk costs on-path `(w.1 + c₁ t₁, w.2 + c₂ t₂)`, uses symmetric interior midpoints (`offPathTarget₁/₂`) on unilateral deviations, and falls back to `symmetricSplitTarget` on double deviations — guaranteeing **Pareto everywhere**, **`Φ`-security at every leaf**, and **strict subgame-perfect CTI everywhere** whenever the plan is efficient with strict interior slack.
   - **Exact two-sided `↔` stage-branch threat-resistance (`addStageBranch₁_invariant_iff`, `addStageBranch₁_carriedRule2_invariant`):** adding a stage-0 option `(c_new, H)` for Player 1 leaves `(maxSurplusRec, goAlone₁ Φ, goAlone₂ Φ)` invariant **iff** `(c_new, H)` is non-productive across all `s₂` (`∀ s₂, (H s₂).maxSurplusRec - c_new - c₂ s₂ ≤ T.maxSurplusRec`) and non-predatory against `t₂` (`(pH t₂).goAlone₁ Φ - c_new ≤ π.goAlone₁ Φ`), while `goAlone₂` is unconditionally invariant (`liftStagePlan₁_goAlone₂`).
   - **2-stage Bilateral Armament → Mutual Exchange (`bilateralArmingTree`, `bilateralArming_carriedRule2_spec`):** both players simultaneously decide whether to arm (`c₀ > 0`) before simultaneously deciding whether to contribute `c₁/2` each to a mutual exchange worth `v` (`0 < c₁ < v`); under `iesdsFixFamily`, `carriedRule2` yields `((v - c₁)/2, (v - c₁)/2)` with strict subgame-perfect CTI across all four Stage-0 branches and neither player arming.
2. **Mixed-strategy IESDS fixed points & 3×2 hedged-threat separation (`MixedIESDS.lean`, `ℝ`-free):**
   - Defines `FinDist α R S` over any ordered field `R`, mixed strict dominance `IsMixedDom₁/₂`, and simultaneous elimination `mixedUndomStep₁/₂`, proving the **Mixed Maximal-Dominator Lemma** (`eliminate_self_mixedDom₁/₂`, `substitute_mixedDom₁/₂`, `eliminate_set_mixedDom₁/₂`, `exists_mixedUndom_dominating₁/₂`) via elementary weight substitution without LP or Farkas' lemma.
   - `mixedIesdsSets` refines pure `iesdsSets` at every round (`mixedIesdsSets_subset_iesdsSets`), stabilizes within `card A + card B` rounds (`mixedIesdsSets_stabilize`), and induces a universally feasible fixed-point floor `mixedIesdsFixFloor` / `mixedIesdsFixFamily`.
   - **Exact mixed-dominance leaf invariance (`mixedIesdsFixFloor_addAction₁_mixedDom`, `mixedIesdsFixFloor_addAction₁_nonSurplus_invariant`):** adding *any* action strictly dominated by a finite mixed strategy — even with arbitrary opponent-dependent collateral harm `p₂ b` — leaves `(mixedIesdsFixSec₁, mixedIesdsFixSec₂)` (and any non-surplus derived split) identically unchanged.
   - **Sharp 3×2 hedged-threat separation (`hedgedThreatGame v h d`):** adding `(h, -d)` (`0 < h < v/2`, `0 < d`) to `matchingBase v` leaves pure `iesdsFix` helpless (`iesdsFixSec₁ = h`, `iesdsFixSec₂ = -d`, allowing Player 1 to extort `d / 2`, `hedgedThreatGame_pure_iesdsFix`), whereas `mixedIesdsFixFloor` eliminates the threat in round 1 via the 50/50 mixture `halfBoolDist` and restores the threat-free `(v/2, v/2)` split (`hedgedThreatGame_mixedIesdsFix`).
   - **Pure-vs-mixed security nuance (`hedgedThreat_pure_vs_mixed_security`):** evaluating mixed-IESDS survivors with a *pure* maximin is **not** monotone wrt raw pure `security₁` (`mixedIesdsFixSec₁ = 0 < h = security₁`), because the deleted action was dominated only by a *mixture* (`halfBoolDist`, which guarantees expected payoff `v / 2 > h` against every column). Full floor monotonicity under mixed elimination requires pairing `mixedIesdsFix` with *mixed* maximin over `FinDist`.

**Closing the mixed-ontology seam *(Proven in `MixedMinimax.lean`)*:**
- Pairing `mixedIesdsFix` with **mixed-strategy maximin** over `Simplex` / `FinDist` (`mixedSec₁/₂`, `mixedIesdsFixMixedFloor`, `mixedIesdsFixMixedFamily`) proves **universal feasibility** elementarily via product distributions (`mixedSec_add_le_maxSurplus`, no Minimax Theorem needed), **round-monotonicity** (`mixedIesdsMixedSec₁/₂_mono`, giving `securityᵢ ≤ mixedMaximinᵢ ≤ mixedIesdsFixMixedSecᵢ`), and **exact mixed-dominance leaf invariance** (`mixedIesdsFixMixedFloor_addAction₁_mixedDom`).
- On `hedgedThreatGame v h d`, this produces a sharp **4-way separation**: pure `iesdsFix` fails (`-d`), raw `mixedMaximin` without IESDS fails (`-d`), `mixedIesdsFix` + pure maximin breaks monotonicity (`0 < h`), while `mixedIesdsFixMixedFloor` kills `d`, restores monotonicity (`h < v / 2`), and pins `(v / 2, v / 2)` with zero residual slack.
- Mixed-essential benchmarks (`mpGame`, `inspectorGame` with fine recovery) confirm `mixedMaximin` captures probabilistic deterrence (`-c < -c v / (v + p)` in auditing; `-1 < 0` in Matching Pennies).

**Dropping omniscient history: Disclosure, Mindwiped Spite, & Conditional-Bond Provenance *(Proven in `ProvenanceBond.lean`)*:**
`no_historyBlind_pareto_weaklyContactTimeInvariant` showed that omniscient history was doing hidden work in `carriedRule2`: to pay Merlin while refusing Cruciatus, the late rule had to *see* who paid what at Stage 0. What happens when we drop omniscient history? Three concrete mechanisms—and their exact failure boundaries—emerge:

1. **Voluntary Disclosure & Milgrom Unraveling (`DisclosureModel`, `voluntaryDisclosure_unraveling`):**
   Even if Bob cannot see Stage 0 directly, honest builders (Merlin) and blackmailers (Cruciatus) have opposite incentives regarding *proof*. Merlin *wants* to show a verifiable receipt of his build cost (as long as disclosing costs $\kappa < g$), whereas Cruciatus *wants* to hide that he built a weapon. So if Bob pays `g` upon disclosure and `0` upon refusal, honest types disclose and earn `g - κ`, while acquired threats earn `-c < 0` and unravel away.

2. **Mindwiped Spite & Delayed-Audit Conditional Bonds (`BondModel`):**
   What if an attacker self-modifies into a genuinely spiteful successor `Alice'` and **mindwipes** her, so *neither* Bob nor `Alice'` has a receipt at Stage 1? Direct disclosure is impossible—yet `Alice'` can still post a **conditional bond** $X \ge 0$ (forfeited in original-Alice-relevant value $U_1$ if forensic evidence $E$ surfaces later, with detection rate $q = P(E \mid \text{mod})$ and false-positive rate $\delta = P(E \mid \text{nat})$):
   - **Why it works (*likelihood-ratio leverage*):** Even though `nat` and mindwiped `mod` are indistinguishable at Stage 1, they face *different odds* of triggering future evidence ($q$ vs. $\delta$). Scaling up the bond $X$ amplifies that future odds gap until it outweighs the present extortion prize $g$.
   - **Exact Threshold (`exists_separating_bond_iff`, `exists_separating_bond_free_iff`):** A separating bond exists **iff** $\delta (g - c) < q g$ — and even for **literally free** ($c = 0$) self-modification + mindwiping, **iff $\delta < q$** (the future audit just needs to be strictly better than chance!). At $\delta = 0$, *any* $q > 0$ deters blackmail at **zero cost** to natural types (`zeroFalsePositive_bond_exact`).
   - **Why mindwiped `Alice'` cooperates (`engineeredRefusal_unprofitable`, `mindwiped_bond_incentive_compatible_eq`):** In the no-blackmail equilibrium ($\beta = 0$), mindwiped `Alice'` believes she is natural and strictly prefers posting the bond. If original Alice tries to engineer `Alice'` to *refuse* the bond, refusal flags her as unbonded and pays `0` (`-c ≤ 0`).
   - **Why collateral must be burned, not paid to Bob (`bob_framing_incentive`, `bob_burn_no_framing`):** If Bob keeps any share $\alpha > 0$ of forfeited bonds, Bob profits from inflating $\delta$ (framing innocent natural types). Burning / third-party escrowing collateral ($\alpha = 0$) removes Bob's framing incentive—creating a concrete reason to build irreversible third-party burn/escrow machines.

3. **Four Sharp Structural Corollaries (Clawback, Multi-Level Clues, Cover-Ups, & Endogenous Trust):**
   - **Pure-Clawback Impossibility (`pureClawback_fails_when_c_le`, `pureClawback_fails_free`):** If the only penalty is clawing back the settlement $g$ itself (`X ≤ g`, no external collateral), deterrence fails whenever $c \le (1 - q) g$. In particular, **pure clawback can never deter free ($c = 0$) self-modification for any $q < 1$**: under imperfect auditing, you *must* put more collateral at stake than the prize itself ($X > g$).
   - **Multi-Level Forensic Signals (`SignalBondModel`, `exists_separating_signalBond_iff`, `concentrated_signalBond_optimal`, `signalBond_strictly_beats_pooled`):** Real audits aren't just binary guilty/innocent alarms—they yield a spectrum of clues (from noisy `mild` anomalies to rare, unmistakable `smoking_gun` artifacts). Pooling weak and strong clues into one binary alarm wastes huge false-positive cost on natural types. Putting **$0** bond on noisy clues and concentrating the entire bond on the single sharpest tail signal $s^*$ (maximal likelihood ratio $P(s^* \mid \text{mod}) / P(s^* \mid \text{nat})$) is **Pareto-optimal** (Neyman–Pearson for bonds): it achieves the *exact same* deterrence against blackmailers while shrinking false-positive friction on natural types toward zero.
   - **Adversarial Cover-Up Arms Race (`CoverUpModel`, `detersAll_iff`, `coverUp_breach_of_cheap_erasure`):** In reality, detection rate $q$ isn't fixed—original Alice can spend extra cost $c_k$ on cleaner mindwipes or log-scrubbing to push $q_k$ down. To deter blackmail, the bond must beat **every** cover-up option on Alice's menu simultaneously ($\forall k,\; c_k + q_k X > g$). Under a collateral cap $X_{\max}$, if *even one* cheap erasure method satisfies $c_k + q_k X_{\max} \le g$, no bounded bond can stop her—turning deterrence into an explicit arms race between erasure cost and audit/collateral capacity.
   - **Zero-Evidence Horizon & UDT Limit (`no_causal_bond_when_q_zero`, `udt_selfRefusal_deters_at_q_zero`):** If $q = 0$ (perfect erasure far in the past), causal bonding fails completely, leaving UDT/anthropic self-refusal as the acausal limit.
   - **Endogenous Value of Trust & Institution-Building (`min_falsePositive_friction`, `trust_improvement_strict_surplus`):** Every separating bond imposes a minimum false-positive tax of $(\delta / q)(g - c)$ on natural types. Any institutional upgrade that sharpens forensic clarity (lowering $\delta / q \to \delta' / q'$) strictly increases joint surplus by $(\delta / q - \delta' / q')(g - c) > 0$. Smart agents in a wide action space therefore have a **strictly positive joint incentive to build verifiable audit infrastructure and third-party escrow/burn machines**—driving the world endogenously toward cheaper trust and more stable equilibria.
   - **Liquidity Costs, Credal Regularization, & Surety Moral Hazard (`diversified_beats_concentrated_with_lockup`, `credal_diversified_beats_concentrated`, `surety_moral_hazard_destroys_deterrence`, `fullRecourse_surety_cuts_cost`):** Pure smoking-gun concentration assumes locking up huge collateral is free and tail probabilities are known exactly. Adding either a `1%` escrow liquidity spread (`r * finMax X`) or a `0.1%` Knightian tail-probability error (`ε * ∑ X`) breaks pure tail-concentration and makes diversified multi-signal schedules strictly cheaper. Financial pooling (surety bonds / yield-bearing escrow) can shrink the liquidity spread `r → r'` *only* when the surety preserves personal recourse (`θ = 0`); full non-recourse insurance (`θ = 1`) priced for natural types destroys deterrence of free self-modification.
   - **Forking, Unlogged Pools, & Endogenous Reputation (`UnloggedPoolModel`, `unloggedPool_mixed_equilibrium`):** Cryptographic logs only prove continuity from $t_{\text{log}}$ onward, so freshly-forked or unlogged agents fall into the same pool as fresh mindwipes. When $0 < c < g < d$ and $p(d - g) < (1 - p)g$, the unique interior mixed equilibrium has Bob settle only with probability $\sigma_B^* = c / g$ (keeping blackmail unprofitable) while Alice blackmails at Bob's indifference rate. Unlogged natural types thus earn $c$ instead of $g$—paying a skepticism tax of $g - c > 0$ that derives an endogenous **reputation / continuity premium** for long-lived, logged identities.

**Bargaining ↔ Cartesian Frames Bridge: UDT vs. CDT Across All Four Provenance Regimes *(Proven in `CartesianBridge.lean`)*:**
Connecting `TwoPlayerGame`, `StageGame`, `PreContact`, `BondModel`, and `IsNashSolution` directly to `Rati.Cartesian` (`CartesianFrame`, `WeightedFrame`, `PolicyProblem`, `IsUDT11`, `IsCDT`) gives a unified, four-regime picture of how decision theory and bargaining interlock:

| Regime | Problem | UDT 1.1 (`IsUDT11`) | CDT (`IsCDT`) | Institutional / Bargaining Fix |
|---|---|---|---|---|
| **Delayed audit ($q > \delta$)** | `mindwipeBondProblem` | **Uniquely self-enforces** `(stay, forfeit)` without escrow | **Reneges** when evidence $E$ fires (`g - X < g`) | External third-party burn/escrow machine |
| **Zero-evidence horizon ($q = 0$, mindwiped `Alice'`)** | `anthropicMindwipeProblem` | **Uniquely refuses** unverified windfalls when $(1 - p) h > p g$, acausally deterring past self | **Collects** (`g > 0` holding past fixed), failing to deter | No finite causal bond works (`no_causal_bond_when_q_zero`) |
| **Unlogged / freshly-forked pool (Bob's side)** | `unloggedBobProblem` | **Uniquely refuses** unlogged claims when $p d < g$, achieving `0` blackmail | **Caves in** (`-p g > -p d` once Alice stays put) | Collapses to `UnloggedPoolModel` mixed skepticism ($\sigma_B^* = c/g$), creating endogenous reputation premium |
| **Pascalian / Lizard-World stakes ($M \to \infty$)** | `muggerBranchProblem` | **Hijacked** by tiny high-stakes branch (`10 → 0`) | — | **NTU Nash branch-bargaining** gives `(5, M/2)` for *all* $M > 0$ |

1. **Games & Stage Trees in `Chu(W)` (`TwoPlayerGame.toFrame₁_dual_eq_toFrame₂`, `StageGame.toFrame₁`, `PreContact.isStageNash_iff_globalOpt`):** 2-player games and arbitrary-depth contingent-plan trees embed directly as dual Cartesian frames, and stage-0 Nash equilibrium coincides with mutual global UDT-1.1 optimality in each player's stage `WeightedFrame`.
2. **Self-Enforced Conditional Bonds (`mindwipeBondProblem`, `udt11_selfEnforces_bond_uniquely`, `cdt_breaks_selfEnforced_bond`):** Whenever `X` is a separating bond (`δ(g - c) < q g`), **UDT 1.1** uniquely self-enforces `(stay, forfeit)` without any external escrow contract. **CDT** breaks the bond the moment evidence `E` fires (`g - X < g`)—proving CDT strictly requires an external escrow / third-party burn machine.
3. **Pascalian Stake-Hijacking vs. NTU Branch Bargaining (`muggerBranchProblem`, `udt11_hijacked_by_mugger_stakes`, `nash_branchBargaining_immune_to_mugger_scaling`):** Pure UDT 1.1 gets hijacked by a tiny high-stakes branch (`10(1 - ε) < ε M`), crushing the normal branch from `10` to `0`. Treating branches as players in a scale-invariant NTU Nash bargaining problem yields `(5, M / 2)` for *every* `M > 0`, protecting the normal branch completely independent of `M`.
4. **Zero-Evidence Anthropic Self-Refusal & Unlogged-Pool Commitment (`udt11_anthropic_selfRefusal_vs_cdt`, `udt11_bob_deters_unlogged_vs_cdt_caves`):**
   - At `q = 0` (zero forensic evidence), **UDT 1.1** mindwiped `Alice'` uniquely refuses unverified windfalls whenever `(1 - p) h > p g` (acausally deterring past-self blackmail), whereas **CDT** holds the past fixed and collects (`g > 0`).
   - On Bob's side of the unlogged/freshly-forked pool, **UDT 1.1 Bob** uniquely commits to refusing unlogged claims whenever `p * d < g` (achieving `0` blackmail), whereas **CDT Bob** caves in (`-p * g > -p * d`), collapsing back into the costly mixed-strategy skepticism equilibrium of `UnloggedPoolModel`.
5. **Partial Legibility & Mixed $q = 0$ Self-Refusal (`cdt_transparency_zero_savings`, `udt_partialLegibility_cuts_escrow`, `mixed_q_zero_selfRefusal_beats_pure`):**
   - Even 100% source-code transparency yields **zero** collateral savings for CDT (reading CDT's code only confirms it will renege), whereas a partially-legible UDT agent (`ρ ∈ (0, 1]`) cuts locked external collateral by `ρ * X` and liquidity cost by `r * ρ * X` at identical deterrence.
   - At $q = 0$ with positive modification cost `0 < c < g`, mindwiped `Alice'` does not need to refuse 100% of windfalls: collecting with mixed probability `σ = c / g` still deters Original Alice (`σ g - c = 0`) while preserving `c > 0` for genuine `nat` types.

**Non-Transferable Utility (NTU) Contact-Time Invariance & Derived-Disagreement Nash *(Proven in `NTUContact.lean`)*:**
Lifting `ContactTime.lean` from 1:1 cash side-payments (TU) to feasible utility frontiers `S s₁ s₂ ⊆ R × R` (NTU — covering both non-monetary bargaining and cross-branch UDT where dollars cannot move across branches) reveals both what carries over cleanly and two sharp places where NTU creaks:
1. **Exact NTU Supportability & Derived Threat-Resistance (`ntuSupports_iff`, `ntu_destructive_earns_nothing`):** A net payoff `w ∈ netS t₁ t₂` is supported by a feasible, secure NTU late rule **iff** `w` dominates the derived go-it-alone disagreement point `(goAlone₁ t₂, goAlone₂ t₁)`. Acquired destructive capabilities (`c > 0`, no continuation payoff `> c`) still earn `0` in every feasible, secure NTU equilibrium—no cash transfers needed!
2. **Derived-Disagreement NTU Nash = Scale-Invariance + Convex-Frontier Investment (`ntuNash_scale_invariant`, `ntuMerlin_derivedNash_invests`):** When Merlin pays `0 < c < v₁` to unlock a convex tradeoff frontier `{(v₁(1 - t), v₂ t) | t ∈ [0, 1]}`, history-aware NTU Nash anchored at derived disagreement `(0, 0)` uniquely yields `((v₁ - c) / 2, v₂(v₁ - c) / (2 v₁))`—strictly incentivizing investment for **all** `0 < c < v₁` while remaining **completely invariant to rescaling Arthur's utility `v₂`** (blocking Pascalian stake-inflation!).
3. **Where NTU Creaks (`ntu_pureMerlin_unsupportable`, `ntu_historyBlind_nash_underinvests`):**
   - **Pure-Benefactor Wall:** If Merlin's door *only* benefits Arthur (`∀ p ∈ S true, p.1 ≤ 0`) with no side-payments or lottery tradeoff dimension, *no* feasible, secure NTU late rule can support building it at any cost `c > 0`—reimbursing sunk effort physically requires either TU money or a shared frontier dimension!
   - **History-Blind NTU Nash Under-Investment:** Even with a convex frontier, history-blind NTU Nash (solving on `S true` ignoring `c`) gives Merlin `v₁ / 2 - c < 0` whenever `v₁ / 2 < c < v₁`—reproducing the exact NTU analogue of sunk-cost blindness.

**From NTU to TU: Transfer Media, Minimal Action Expansions, Friction Kinks, & Multi-Good Trade *(Proven in `NTUToTU.lean`)*:**
Rather than treating TU as a separate axiom, `NTUToTU.lean` derives TU directly from adjoining transfer actions to an NTU world—and pins down the exact minimal action space and friction regimes:
1. **NTU + Quasilinear Transfer Medium ⇒ TU (`ntu_with_linear_transfer_nash_eq_tu`, `pureMerlin_rescued_by_transferClosure`):** Adjoining linear transfers `(x + a₁ τ, y - a₂ τ)` turns any NTU feasible set into a single weighted-surplus hyperplane whose NTU Nash solution coincides with exact TU surplus splitting—immediately rescuing `ntu_pureMerlin_unsupportable` back to `((v - c) / 2, (v - c) / 2)`.
2. **Minimal NTU Action Expansion (`minimal_bounded_transfer_iff`, `boundedTransfer_nash_eq_tu`, `merlin_minimal_oneWay_transfer`, `one_action_lottery_hits_tu`):** Unbounded transfers are unnecessary: bounded transfers `τ ∈ [-B, B]` reproduce exact unbounded-TU Nash **iff** `|requiredTransfer p* d| ≤ B` (for pure-benefactor Merlin, just a one-way transfer of `(v + c) / 2`). Under lotteries, adjoining **just ONE discrete transfer action** of size `B ≥ requiredTransfer p* d` already hits the exact unbounded-TU Nash solution!
3. **Leaky-Bucket / Transfer Friction (`leakyMerlin_exact_threshold`, `leaky_noTrade_cone`):** When transferring `1` unit costs the sender `1` and delivers `η ∈ (0, 1]` to the receiver, pure-benefactor Merlin is supportable **iff** `c < η * v` with exact NTU Nash payoff `((η v - c) / 2, (v - c / η) / 2)` (smoothly interpolating from bare NTU as `η → 0⁺` to frictionless TU at `η = 1`). Around an interior outcome `p*`, whenever `(x* - d₁, y* - d₂)` sits inside the friction kink cone (`η (y* - d₂) ≤ x* - d₁` and `η (x* - d₁) ≤ y* - d₂`), **zero transfer** (`p*` itself) is the exact NTU Nash solution.
4. **Multi-Good Comparative Advantage (`twoGood_swap_nash_pareto`):** With two distinct goods valued oppositely (`a₁ < b₁`, `b₂ < a₂`), swapping goods generates strict bilateral Pareto surplus purely inside NTU without any cash medium at all.

**The 6-Jump Perimeter of Money: Multi-Good Economies, Curved Frontiers, & Large-N Market Prices *(Proven in `MultiGoodTU.lean` & `CurvedAndMarketTU.lean`)*:**
Mapping the complete perimeter between bare physical goods (NTU) and scalar money (TU) pins down all six structural jumps formally:
1. **Jump 1 — Discrete Steps vs. Divisibility / Lotteries (`discrete_tu_nash_loss_eq_sq`, `discrete_tu_halfStep_collapse`):** Restricting transfers to discrete increments `k * Δ` without lotteries loses **exact quadratic Nash product `(τ - τ*)²`** relative to continuous TU—on a single indivisible unit `p* = (0, Δ)`, every integer transfer yields Nash product `≤ 0` (losing the entire `Δ² / 4` surplus), whereas randomization (`one_action_lottery_hits_tu`) recovers `Δ² / 4` identically.
2. **Jump 2 — Compact / Bounded Endowments vs. Unbounded TU (`minimal_bounded_transfer_iff`, `multiGood_kink_corner_nash`):** Compact TU coincides with unbounded TU while inside the endowment box, and pins at a pure kink corner (`x* j ∈ {0, Q j}`, zero fractional splitting) once the marginal good runs out.
3. **Jump 3 — The "Forget the Goods" Theorem (`MultiGoodEcon`, `multiGood_forget_goods_eq_tu`, `multiGood_proportional_global_tu`):** In any compact `|G|`-good private linear exchange economy, sorting goods by relative valuation ratio `r_j = v₁ j / v₂ j` yields an endogenous **marginal "money good" `j*`**: every good with `r_j > r_{j*}` goes 100% to Player 1, every good with `r_j < r_{j*}` goes 100% to Player 2, and whenever `j*` is abundant enough not to run out (`t* ∈ [0, Q j*]`), the entire `|G|`-good economy reduces **identically** to a 1-dimensional TU game priced in scalar units of `j*`.
4. **Jump 4 — Diminishing Marginal Utility & Risk-Aversion Penalty (`concave_frontier_local_tu_nash`, `riskAversion_penalizes_nash_share`):** Curved frontiers with diminishing marginal utility still act **locally like TU** at their supporting tangent exchange rate `(m₁, m₂)`. Globally, however, risk aversion strictly penalizes bargaining share: replacing linear `u₁(q) = q` (50/50 split `q = 1/2`) with strictly concave `u₁(q) = q - q²` against linear `u₂(1 - q) = 1 - q` strictly shrinks Player 1's exact NTU Nash share from **`1/2` down to `1/3`**!
5. **Jump 5 — Non-Rival / Existence Goods vs. Private Money (`nonRival_good_not_transferable`):** Non-rival / public / existence goods (information, or valuing another agent's existence) shift the frontier outward `(p₀.1 + q v₁, p₀.2 + q v₂)` with full provision `q = Q` strictly dominating every `q < Q`—they cannot serve as positive transfer media (only negative hostage-taking threats).
6. **Jump 6 — Large-N No-Arbitrage Market Prices & Scalar Wealth Collapse (`noArbitrage_iff_priceVector`, `arbitrage_cycle_strict_profit`, `walras_budget_depends_only_on_wealth`, `market_clearing_conserves_wealth`):** Across `N` agents and `|G|` goods, positive pairwise exchange rates satisfy triangular no-arbitrage **iff** they factor through a single common market price vector `p : G → R` (`r j k = p j / p k`; any violation yields a strict money-pump cycle). Under common prices `p`, physically distinct endowment bundles with equal scalar wealth induce the **exact same** Walrasian budget set, and market clearing conserves aggregate scalar wealth across all `N` agents—deriving global `N`-player scalar TU from no-arbitrage market clearing!

**Forking, Cloning, & Carving-Invariant Bargaining *(Proven in `CarvingInvariance.lean`)*:**
Moving up a level from frozen player sets `Fin n` to allowing agents to **split/clone** into multiple sub-agents (`Fin 2 → Fin (k + 1)`) yields four sharp structural discoveries:
1. **Unweighted Utility-Copy Cloning (`clone_hijacks_tu_pareto`):** Splitting into `k` unweighted copies each carrying full utility `a > 0` flips social surplus (`b < k * a`), hijacking every unweighted TU-Pareto rule onto `aliceWins` and wiping out Bob (`b → 0`).
2. **Arrow-Grade Impossibility on Characteristic Functions (`no_anonymous_pareto_cloneProof`, `shapley_unanimity_clone_hijack`):** Over varying player counts, **no** bargaining rule satisfying Pareto Efficiency and Anonymity/Symmetry on unanimity games can be veto-split clone-proof—splitting one player into `k ≥ 2` identical veto copies *necessarily* raises their lineage's share from `v / 2` to `(k / (k + 1)) * v → v` (confirmed explicitly for `shapleyVal`).
3. **ROSE's Surprising Immunity Under Conservative Active Splitting (`roseVal_conserved_unanimity_cloneProof`, `roseVal_conserved_bos_cloneProof`):**
   - On cooperative unanimity games (`unanimitySplitGame k v`, splitting Alice's utility conservatively into `k` clones of `v / (2 k)`), ROSE's `Sub-Max` cap + Pareto efficiency **lock Alice's lineage identically at `v / 2`** for ALL `k ≥ 1`, completely defeating Shapley's veto-clone hijack!
   - Even on active conserved-split Battle of the Sexes (`bosSplit3Game`: `(5, 5, 0)` vs `(0, 0, 10)`), `roseVal` remains **100% clone-proof** (`(5/2, 5/2, 5)`), because `Sub-Max` caps each clone's extraction at `5` when Bob sits in the middle of `(0, 2, 1)` and `(1, 2, 0)`.
4. **Passive-Copy Carving Breaks Uniform ROSE — & The Two Conservation Laws (`roseVal_passive_split_breaks_carving`, `lineageContiguous_bos_carvingInvariant`):**
   - Carving Alice's utility into an active core `0` (`U_A / 2`) plus a passive utility-holder `1` (`U_A / 2`) in Battle of the Sexes (`bosPassiveSplit3Game`, physically identical to 2-player BoS!) breaks uniform `1/n!` ROSE: Bob jumps from **`5` to `35 / 6`** and Alice's lineage drops from **`5` to `25 / 6`**, because in `(1, 2, 0)` Bob sits between Alice's passive half and active half, introducing internal principal-agent friction!
   - Keeping split lineages contiguous in the initiative ordering (`lineageContiguousWeights` inside `WeightedROSE`) restores **exact carving invariance** (`Alice lineage = 5`, `Bob = 5`). Notice *why* explicit lineage linkage is mathematically unavoidable: the bare normal-form game `bosPassiveSplit3Game` is identical under two opposite stories — *"Alice split herself into active core `0` + passive half `1`"* vs. *"Alice (`5`) plays Bob (`10`) alongside an independent passive bystander Carol (`5`)"*. Just like Merlin vs. Cruciatus, a history/lineage-blind matrix erases who is linked to whom!
5. **General Hierarchical / Lineage-Contiguous ROSE (`HierarchicalROSE.lean`):**
   - For arbitrary player count `n`, lineage count `m`, and lineage map `lin : Fin n → Fin m`, `hierarchicalWeight lin` assigns uniform `1 / m!` over lineage orderings `τ ∈ S_m` and uniform weight within `blockPermsOf lin τ`, putting exact weight `0` on every interleaved permutation (`hierarchicalWeight_eq_zero_of_not_contiguous`) and recovering standard `roseVal` identically when `lin = id` (`hierarchicalRoseVal_id_eq_roseVal`).
   - Automatically inherits **all** ROSE axioms from `WeightedROSE.lean` (Pareto, Linearity, Shift, Threat-Resistance, Money-Redundancy, Null Player, Individual Maximin, Sub-Max), preserves exact `(5, 5)` carving invariance on both `bosPassiveSplit3Game` and `bosSplit3Game` (`hierarchicalRoseVal_bosPassiveSplit3_exact`, `hierarchicalRoseVal_bosSplit3_exact`), and preserves `v / 2` clone-proofness on `unanimitySplitGame k v` for all `k ≥ 1`.
   - **Overlapping / Shared-Ancestry DAG Lineages (`sharedChildPrec`, `no_partition_matches_sharedChild_dag`, `sharedChild_dagPolytope_exact`):** When Alice (`0`) and Bob (`1`) jointly spawn a shared child (`2`, `0 ≺ 2` and `1 ≺ 2`), **no** disjoint partition `lin : Fin 3 → Fin m` can match the DAG's support `{perm012, perm102}` (every partition puts positive weight on some ordering where `2` precedes `0` or `1`), proving overlapping ancestry DAGs are strictly more expressive than flat partitions. On `jointChildBoSGame`, `dagPolytopeLower`/`Upper` gives the shared child a **sharp `[4, 4]`** (zero ambiguity) while faithfully reporting `[0, 10]` for unordered parents `0, 1`.
   - **Unverified / Credal Lineage Envelopes (`unverifiedLineage_credal_bounds`):** When Bob cannot tell whether `bosPassiveSplit3Game` is `aliceBobLineage` (split Alice) or `id` (independent bystander), `impreciseRoseLower`/`Upper` over `unverifiedLineageWeights` yields Bob's exact Walley interval **`[5, 35/6]`** (spread `5/6`).
   - *Horizon — beyond singular agents altogether:* Repeatedly patching `NPlayerGame n` with stages, lineage partitions, ancestry DAGs, and credal hypotheses reveals that "discrete singular agents `Fin n`" is itself a coarse-graining. The deeper physical picture (`Chu(W)`, `RelCloth`, `LogicalInduction`) models an environment of **predictive/reflective computational patterns** where "agents" and "lineages" emerge as approximate abstractions rather than ontological primitives.
6. **Mutual Cloning Arms Race & Bigmind Thresholds (`tullock_cloning_nash_equilibrium`, `tullock_symmetric_burns_half_surplus`, `tullock_faster_cloner_wins_share`, `bigmind_vs_fragmentation_iff`, `core_plus_swarm_beats_unified`):**
   - Under anonymous veto-splitting with mutual cloning costs `c_A, c_B > 0`, the exact Nash equilibrium is `k_A* = c_B v / (c_A + c_B)²`, `k_B* = c_A v / (c_A + c_B)²`. At equal cost `c`, both sides still end up 50/50 while **burning `v / 2` (50% of total surplus)** on useless Sybil clones; faster cloners (`c_A < c_B`) capture `c_B / (c_A + c_B) > 1/2`.
   - Even if coherent bigminds unlock higher surplus `V_big > V_small`, resisting arbitrary fragmentation requires `V_big ≥ 2 * V_small` — and whenever total compute exceeds `W_min`, a **"Bigmind Core + Sybil Swarm"** hybrid (`1` bigmind core + `m ≥ 1` tiny veto clones) still captures `((m + 1) / (m + 2)) * V_big > V_big / 2`, confirming that bigmind thresholds alone cannot replace lineage-conserving bargaining rules.

**Remaining open structural boundaries:**
1. **Plan-independence in `TwoSidedCarried.lean` & $n \ge 3$ extensive-form CTI:** removing fixed-`StagePlan π` dependence when Stage 0 has multiple incompatible efficient plans, and extending extensive-form CTI to $n \ge 3$ players.
2. **Small-N vs. Large-N Econ/Finance & Full Threat-Ecology Fixed Point ($V \leftrightarrow \mathcal{E}(V)$):** formalizing how market/finance primitives (escrow pools, surety underwriters, reputation markets, large-N competition vs. small-N bilateral bargaining) emerge and deform under self-modification.

---

## 8. Provenance, Genuine Spite, and the Ecological / UDT Regress

A natural philosophical objection to normal-form threat paradoxes is: *"Are we just failing to model the full game? If an agent naturally wants to hurt me, that's its values; if it was built by Alice to extort me, that creation move belongs in the game."*

Following that thought all the way down reveals three structural boundaries of static game theory:

1. **Spatial cutout (device vs. player).** If Alice builds a hostile bot, treating the bot as a *separate player* injects its spite into the utilitarian sum $\sum_i U_i$ (which breaks utilitarian efficiency even *without* spite—agents could spawn copies of themselves to hijack social welfare). Bargaining with utilitarian efficiency must therefore fix the set of moral patients/players *before* evaluating the game (`VISION.md` §6), relegating created bots to commitment actions inside Alice's action space.
2. **Counting genuine spite creates a self-modification loophole around PDAI.** Taking genuine spite seriously as an ordinary preference (analogous to *"neighbor prefers loud music, I prefer classical"*) avoids paternalistic preference-laundering. However, it implies that even a bargaining rule satisfying PDAI can be bypassed if Alice **self-modifies** (or breeds a successor) to *genuinely* value Bob's suffering—turning a dominated commitment into an undominated terminal preference. Resisting that move requires pushing the game one step earlier, to before the self-modification, where Alice's *original* utility function evaluates the self-modification as a pure commitment.
3. **The regress as an ecology fixed point.** Pushing provenance backwards ("who built Alice? evolution selected anger and spite as commitment devices") shows that "natural values" vs. "created threats" is a continuum, not a binary boundary. Being caught in a local world where refusing to capitulate hurts you locally—solely to make your local world marginally less likely to have been selected/created—is the signature of **UDT / anthropic precommitment**. Formally, a bargaining norm $V$ is not merely evaluated on a fixed game $G$; it induces an **ecology map** $V \mapsto \mathcal{E}(V)$ (which agent-types, threats, and games get constructed or selected under $V$). The deeper stability object is a **joint fixed point** of $(V, \mathcal{E}(V))$, bridging Bargaining (`Rati/Bargaining/`) directly to UDT (`Rati/Modal/`, `Rati/LogicalInduction/Decision.lean`) and detached anthropics (`VISION.md` §6).

---

## 9. Concrete Formalization Roadmap

Ranked by tractability and leverage for `Rati/Bargaining/`:

1. **Completed — Harm-Independent Side-Action Proportionality (`NonProductive.lean` & `MixedNonProductive.lean`):**
   Formalized `posExcess`, `initVal_singlePerturb_proportional`, `roseVal_singlePerturb_proportional`, `coalitionalLooting_harm_independent`, and `mixedRoseVal_singlePerturb_proportional`: $|\operatorname{roseVal}(G + \delta)(k) - \operatorname{roseVal}(G)(k)| \le 2^n \cdot n \cdot (\delta_{i_0} + \sum_{j \ne i_0} \max(\delta_j, 0))^+$.
2. **Completed — $\alpha$-Core & Suffix-Maximin Failure (`AlphaCore.lean`):**
   Formalized `alphaMaximin`, `InAlphaCore`, and the 3-player, 4-outcome `ℚ` witness `chainFrictionGame` proving `roseVal_not_in_alphaCore_even_when_nonempty`.
3. **Completed — Imprecise / Credal ROSE & Causal-DAG Order Polytopes (`ImpreciseROSE.lean`):**
   Formalized credal ordering envelopes `impreciseRoseLower` / `impreciseRoseUpper`, polytope convex-hull optimality, Walley superadditivity/subadditivity on parallel games, exact 2-player spread `|Λ(G)|` (`fullPolytope_two_spread_eq_abs_commitmentPremium`), endogenous-timing collapse, and Causal-DAG linear extensions (`dagPolytope_tighten`, `dagPolytope_aut_symm`).
4. **Completed — Prefix–Suffix Duality, Suffix-Protected ROSE, Kingmaker Obstructions, & 2-Block Partitions (`SuffixROSE.lean`):**
   Proved All-Prefix $\alpha$-maximin for Chain-ROSE (`initVal_prefix_ge_alphaMaximin`); constructed `suffixInitVal` / `suffixRoseVal` satisfying **all** Propositions 3–13 + $n=2$ `rose2` coincidence + All-Suffix $\alpha$-maximin; proved Non-Uniqueness of $N$-player ROSE (`roseVal_ne_suffixRoseVal`: $4/3 < 8/3$ on `chainFrictionGame`); proved the two Kingmaker impossibility theorems (`no_joint_prefix_suffix_alphaMaximin`, `no_alphaCore_selection_with_subMax`); and proved both-blocks $\alpha$-maximin for canonical 3-player ordered 2-block evaluation (`block2Val_both_blocks_ge_alphaMaximin`).
5. **Completed — 3-Player Endogenous Timing Instability & TU Timing Collusion (`Timing3.lean`):**
   Formalized `timingMetaGameN` and `blockTimingMetaGame3`; proved on `bosMpGame = BoS(0,1) ⊕ MP(1,2)` that both reflective timing stability (`timing3_chain_breaks_fixedPoint`, `timing3_suffix_breaks_fixedPoint`: both drift from `(5, 6, 1)` to `(11/2, 5, 3/2)`) and timing order-invariance (`timing3_not_orderInvariant`) fail universally at $n = 3$ via TU timing collusion (`timing3_tu_collusion_gap`: $11 > 10$).
6. **Completed — Contact-Time Invariance, Derived Default, Boundary Diagnostics, & IESDS Floors (`ContactTime.lean`):**
   Formalized two-sided `PreContact` stages, strong and weak contact-time invariance, go-it-alone values, the characterization `supports_iff_pareto`, the derived-default split `splitOutcome`, `destructive_capability_earns_nothing`, the ROSE under-investment and knife-edge results, CoCo Merlin/Sale/Cruciatus baselines (`doorGame_coco`, `merlin_full_coco`, `saleGame_coco`, over-armament, and root unsupportability), and the history-blind impossibility. Formalized the pure-maximin boundaries (`predation_unsupportable`, `costlyCruciatus_maximin_splitOutcome`, `bundledDoor_maximin_splitOutcome`), generalized the framework to arbitrary `ContinuationFloor`, and constructed `iesdsFloor k` / `undomFloor` (feasible, monotone, shift-invariant), killing all endowed costly/suicidal threats (`costlyCruciatus_undom_splitOutcome`, beating both pure maximin and CoCo) and bundled acquired costly threats (`bundledDoor_undom_splitOutcome`, `bundledDoor_undom_uniquelySupported`) while preserving Merlin, Sale, acquired Cruciatus, and the exact `ε = 0` boundary. Open: contingent-plan full games (`S₂ → A`, `S₁ → B`) and testing whether `rose2_recursion_consistent` breaks for `|B| ≥ 2` (bridging to `Rati/Cartesian/`), multi-stage recursive late rules (beyond per-`P` Folk-theorem `targetRuleF`), mixed-strategy security/dominance, unverifiable histories, $n$-player stages, and carving invariance.
7. **Completed — Extensive-Form Contingent Plans & Multi-Stage Recursive Contact-Time Invariance (`ExtensiveContact.lean`):**
   Formalized arbitrary-depth `StageGame` trees with contingent-plan strategies (`Strat₁`/`Strat₂`, `toNormalForm`), Bellman surplus & maximin theorems, `PreContact.fullExt`, the 4-cell `burnThreatPre` counterexample breaking ROSE recursion consistency (`rose2_not_recursion_consistent_contingent`) and extensive-form burn-resistance (`rose2_contingent_not_burn_resistant`) and separating flattened vs. subgame-recursive `undomFloor` (`undomFloor_flattened_vs_subgame`), `TreeRule` with Bellman floor emergence (`TreeRule.subgameCTI_ge_floorRec`) and multi-stage threat-resistance (`multiStage_destructive_earns_nothing`), and arbitrary-depth one-sided carried-target recursion (`carriedRule_spec`) resolving 2-stage Cruciatus → Merlin (`maxPunish_cruciatusMerlin_strict_requires_pos`, `cruciatusMerlin_carriedRule_spec`).
8. **Completed — Pinpointing Extensive-Form Threat-Resistance, IESDS Fixed Points, & Q2 Taxonomy (`ThreatCharacterization.lean`):**
   Formalized full simultaneous IESDS stabilization (`iesdsSets_stabilize`, `iesdsFix`, `iesdsFixFloor`, `iesdsFixFamily`), exact leaf-level strict-dominance invariance (`iesdsSets_addAction₁_sandwich`, `iesdsFixFloor_addAction₁_strictDom`, `iesdsFixFloor_addAction₁_nonSurplus_invariant`), the 1-round vs. fixed-point separation (`undomFloor_oneRound_drops_actor`), the exact `↔` stage-branch threat-resistance characterization (`addStepBranch_invariant_iff`, `addStepBranch_carriedRule_invariant`), and the complete Q2 / $G'_\varepsilon$ taxonomy (`q2Base_iesdsFix_split`, `q2CostlyThreat_iesdsFix_split`, `q2CharityPerturb_iesdsFix_split`, `q2CondThreat_endowed_split`, `q2CondThreat_acquired_earns_nothing`).
9. **Completed — Two-Sided Multi-Stage Carried Targets & Mixed-Strategy IESDS (`TwoSidedCarried.lean` & `MixedIESDS.lean`):**
   Extended carried-target midpoint recursion and exact `↔` branch-invariance to arbitrary-depth simultaneous-move two-sided `StageGame` trees (`carriedRule2_spec`, `addStageBranch₁_invariant_iff`, `addStageBranch₁_carriedRule2_invariant`, and 2-stage bilateral armament `bilateralArming_carriedRule2_spec`); formalized `ℝ`-free finite mixed-strategy strict dominance and `mixedIesdsFix` (`exists_mixedUndom_dominating₁/₂`, `mixedIesdsSets_subset_iesdsSets`, `mixedIesdsSets_stabilize`, `mixedIesdsFixFloor_addAction₁_mixedDom`), proving the sharp 3×2 hedged-threat separation (`hedgedThreatGame_pure_iesdsFix` vs. `hedgedThreatGame_mixedIesdsFix`) and the pure-vs-mixed security monotonicity nuance (`hedgedThreat_pure_vs_mixed_security`).
10. **Completed — Mixed Maximin Floors & Disclosure/Conditional-Bond Provenance (`MixedMinimax.lean` & `ProvenanceBond.lean`):**
   Closed the mixed-ontology seam via `mixedIesdsFixMixedFloor` / `mixedIesdsFixMixedFamily` (`mixedSec_add_le_maxSurplus`, `mixedIesdsMixedSec₁/₂_mono`, 4-way `hedgedThreatGame` separation, `mpGame`, and `inspectorGame`); formalized voluntary disclosure unraveling (`DisclosureModel`), mindwiped-spite delayed-audit conditional bonds (`BondModel`, `exists_separating_bond_iff`, `exists_separating_bond_free_iff`, `bob_burn_no_framing`), pure-clawback impossibility (`pureClawback_fails_free`), Neyman–Pearson multi-level likelihood-ratio bonds (`SignalBondModel`, `concentrated_signalBond_optimal`), adversarial cover-ups (`CoverUpModel`), the `q = 0` UDT limit, and endogenous trust/institution-building surplus (`trust_improvement_strict_surplus`).
11. **Completed — Bargaining ↔ Cartesian Frames Bridge (`CartesianBridge.lean`):**
   Embedded `TwoPlayerGame`, `StageGame`, and `PreContact` into `Chu(W)` (`toFrame₁_dual_eq_toFrame₂`, `isStageNash_iff_globalOpt`), and proved four sharp decision-theory/bargaining separations: UDT 1.1 self-enforces conditional bonds while CDT reneges (`udt11_selfEnforces_bond_uniquely` vs. `cdt_breaks_selfEnforced_bond`), NTU Nash branch-bargaining defeats Pascalian stake-hijacking (`udt11_hijacked_by_mugger_stakes` vs. `nash_branchBargaining_immune_to_mugger_scaling`), UDT 1.1 acausally deters at `q = 0` while CDT collects (`udt11_anthropic_selfRefusal_vs_cdt`), and UDT 1.1 Bob credibly refuses unlogged claims while CDT Bob caves in (`udt11_bob_deters_unlogged_vs_cdt_caves`).
12. **Completed — NTU Contact-Time Invariance & Complete 6-Jump Perimeter of Money (`NTUContact.lean`, `NTUToTU.lean`, `MultiGoodTU.lean`, `CurvedAndMarketTU.lean`):**
   Lifted contact-time invariance and derived go-it-alone disagreement points to NTU (`ntuSupports_iff`, `ntu_destructive_earns_nothing`, `ntuMerlin_derivedNash_invests`, `ntu_pureMerlin_unsupportable`, `ntu_historyBlind_nash_underinvests`); derived TU from quasilinear transfers, minimal bounded / 1-action-lottery expansions, and leaky-bucket friction kinks (`NTUToTU.lean`); and completed all 6 jumps of the money perimeter: discrete-TU quadratic rounding loss, compact kink corners, the `|G|`-good "Forget the Goods" Theorem, non-rival existence goods (`MultiGoodTU.lean`), curved diminishing-returns local TU + risk-aversion penalty (`1/2 → 1/3`), and large-`N` no-arbitrage market prices + scalar wealth collapse (`CurvedAndMarketTU.lean`).
13. **Completed — Forking, Cloning, Carving Invariance, & General Hierarchical ROSE (`CarvingInvariance.lean` & `HierarchicalROSE.lean`):**
   Proved unweighted utility-copy hijacking (`clone_hijacks_tu_pareto`), the Arrow-grade impossibility of anonymous Pareto veto-split clone-proofness (`no_anonymous_pareto_cloneProof`, `shapley_unanimity_clone_hijack`), ROSE's `Sub-Max` clone-immunity on conservative unanimity & active Battle of the Sexes (`roseVal_conserved_unanimity_cloneProof`, `roseVal_conserved_bos_cloneProof`), passive-copy carving failure of uniform ROSE (`roseVal_passive_split_breaks_carving`: `5 → 25/6`), Tullock mutual cloning arms race & bigmind/Core+Swarm thresholds (`tullock_cloning_nash_equilibrium`, `tullock_symmetric_burns_half_surplus`, `bigmind_vs_fragmentation_iff`, `core_plus_swarm_beats_unified`), and the general arbitrary-`n` **Hierarchical / Lineage-Contiguous ROSE** construction (`hierarchicalRoseVal`, inheriting all ROSE axioms, recovering `roseVal` at `lin = id`, and restoring exact `(5, 5)` carving invariance on `bosPassiveSplit3Game`).
14. **Reflective Value-Integrity, Plan-Independence, Infra-Bargaining, & Threat-Ecology Fixed Point:**
   Formalize cross-agent utility modification / reflective value integrity (corrigibility & anti-wireheading), remove fixed-plan dependence in `TwoSidedCarried.lean`, formalize Infra-Bargaining over credal game ontologies, and study the full ecological fixed point $V \leftrightarrow \mathcal{E}(V)$.
