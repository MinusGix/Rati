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

### Toward Simultaneous Blocks & Recursive Internal ROSE

In CoCo, coalitions naturally act simultaneously because the cooperative-competitive split treats each bipartition $(S, \bar S)$ as two simultaneous super-players in a zero-sum competitive game. Comparing the three architectures for $n \ge 3$ exposes the exact design space:

| Architecture | External coalition agency | Internal split | Individual Maximin (Bomb) | Coalition Maximin ($\alpha$-core) | Threat-Resistance |
|---|---|---|---|---|---|
| **CoCo** | Simultaneous teams $(S, \bar S)$ | Shapley over zero-sum values | Yes | Often (matches zero-sum saddle) | **No** (Cruciatus) |
| **Shapley-ROSE** | Simultaneous teams $(S, \bar S)$ | Shapley marginal $v(S \cup i) - v(S)$ | **No** (Bomb gets $-1/3$) | Partial (no chain friction in $v(S)$) | Yes |
| **Chain-ROSE** | Strict chain $(1, \dots, n)$ | Marginal prefix increments | Yes | **No** (4-outcome game above) | Yes |
| **Block-Recursive ROSE** *(proposed)* | Ordered partition $(B_1, \dots, B_m)$ | Recursive ROSE *inside* each block $B_r$ | *Open—promising!* | *Open—eliminates internal chain friction!* | Yes (inherited) |

**Key idea of Block-Recursive ROSE:** Rather than forcing a coalition $B$ into a strict internal chain (Chain-ROSE) *or* scoring its members by Shapley marginal contribution to an external team (Shapley-ROSE, which breaks Bomb because joining $S$ shifts the duty to pay the Bomb onto $S$), let each block $B_r$ in an ordered partition $(B_1, \dots, B_m)$:
1. **Act jointly externally** as a single super-player with action space $\prod_{i \in B_r} A_i$ and team utility $\sum_{i \in B_r} U_i$ in the block-level initiative game, obtaining total block value $V(B_r)$ (eliminating the bystander-exploitable friction in our 4-outcome game when $\{2, 3\}$ is a block).
2. **Divide $V(B_r)$ internally via recursive ROSE** (or a chosen base solution) on the induced subgame over $B_r$—rather than via Shapley marginal contributions—so an internal member like the Bomb still retains its maximin inside its own block's reduced game.

Two natural special cases and tests for this architecture:
- **Ordered-partition weak orders** also provide the exact semantics needed for an **$n$-player `timingMetaGame`**, where players who simultaneously choose `commitEarly` (or `wait`) form a tied block rather than an arbitrary tie-break.
- **Critical sanity check:** When a block $B_r$ moves *after* an earlier block $B_1$, the reduced game inside $B_r$ depends on the context (and bribe) induced by $B_1$. Checking whether individual maximin (Bomb) and continuity survive in the induced internal subgame is the key mathematical test for Block-Recursive ROSE.

---

## 6. Imprecise / Credal ROSE: Dropping the Uniform $S_n$ Averaging Convention

Layer 3 of ROSE—uniform averaging with weight $1/n!$ over all permutations—is the least principled commitment of the three.

### Why Uniform $1/n!$ Probably Fails Reflective Timing Stability for $n \ge 3$

In `WeightedROSE.lean`, `rose2_timingMetaGame_fixedPoint` provides the strongest argument for uniform weights at $n = 2$: letting players simultaneously choose `commitEarly` vs. `wait` eliminates commitment tension ($\Lambda = 0$) and recovers `rose2 G` identically.

However, look closely at *why* that works for $n = 2$: `init_sub_yield_eq_commitmentPremium` forces **both players to share the exact same scalar commitment premium** $\Lambda_1 = \Lambda_2 = \Lambda(G)$. Thus both players want `commitEarly` (when $\Lambda > 0$) or both want `wait` (when $\Lambda < 0$), keeping them tied and falling back to $50/50$.

For $n \ge 3$, that symmetry shatters: Player 0 can strictly prefer going early (commitment-favored subgame) while Player 1 strictly prefers going late (adaptation-favored subgame). In an $n$-player timing meta-game (`early` vs. `wait`), asymmetric dominant timing strategies will lock Player 0 *before* Player 1 rather than staying tied—meaning the uniform average over $S_n$ is **conjectured not to be a fixed point** of endogenous timing for $n \ge 3$.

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

## 7. Provenance, Genuine Spite, and the Ecological / UDT Regress

A natural philosophical objection to normal-form threat paradoxes is: *"Are we just failing to model the full game? If an agent naturally wants to hurt me, that's its values; if it was built by Alice to extort me, that creation move belongs in the game."*

Following that thought all the way down reveals three structural boundaries of static game theory:

1. **Spatial cutout (device vs. player).** If Alice builds a hostile bot, treating the bot as a *separate player* injects its spite into the utilitarian sum $\sum_i U_i$ (which breaks utilitarian efficiency even *without* spite—agents could spawn copies of themselves to hijack social welfare). Bargaining with utilitarian efficiency must therefore fix the set of moral patients/players *before* evaluating the game (`VISION.md` §6), relegating created bots to commitment actions inside Alice's action space.
2. **Counting genuine spite creates a self-modification loophole around PDAI.** Taking genuine spite seriously as an ordinary preference (analogous to *"neighbor prefers loud music, I prefer classical"*) avoids paternalistic preference-laundering. However, it implies that even a bargaining rule satisfying PDAI can be bypassed if Alice **self-modifies** (or breeds a successor) to *genuinely* value Bob's suffering—turning a dominated commitment into an undominated terminal preference. Resisting that move requires pushing the game one step earlier, to before the self-modification, where Alice's *original* utility function evaluates the self-modification as a pure commitment.
3. **The regress as an ecology fixed point.** Pushing provenance backwards ("who built Alice? evolution selected anger and spite as commitment devices") shows that "natural values" vs. "created threats" is a continuum, not a binary boundary. Being caught in a local world where refusing to capitulate hurts you locally—solely to make your local world marginally less likely to have been selected/created—is the signature of **UDT / anthropic precommitment**. Formally, a bargaining norm $V$ is not merely evaluated on a fixed game $G$; it induces an **ecology map** $V \mapsto \mathcal{E}(V)$ (which agent-types, threats, and games get constructed or selected under $V$). The deeper stability object is a **joint fixed point** of $(V, \mathcal{E}(V))$, bridging Bargaining (`Rati/Bargaining/`) directly to UDT (`Rati/Modal/`, `Rati/LogicalInduction/Decision.lean`) and detached anthropics (`VISION.md` §6).

---

## 8. Concrete Formalization Roadmap

Ranked by tractability and leverage for `Rati/Bargaining/`:

1. **Completed — Harm-Independent Side-Action Proportionality (`NonProductive.lean` & `MixedNonProductive.lean`):**
   Formalized `posExcess`, `initVal_singlePerturb_proportional`, `roseVal_singlePerturb_proportional`, `coalitionalLooting_harm_independent`, and `mixedRoseVal_singlePerturb_proportional`: $|\operatorname{roseVal}(G + \delta)(k) - \operatorname{roseVal}(G)(k)| \le 2^n \cdot n \cdot (\delta_{i_0} + \sum_{j \ne i_0} \max(\delta_j, 0))^+$.
2. **Completed — $\alpha$-Core & Suffix-Maximin Failure (`AlphaCore.lean`):**
   Formalized `alphaMaximin`, `InAlphaCore`, and the 3-player, 4-outcome `ℚ` witness `chainFrictionGame` proving `roseVal_not_in_alphaCore_even_when_nonempty`.
3. **Completed — Imprecise / Credal ROSE & Causal-DAG Order Polytopes (`ImpreciseROSE.lean`):**
   Formalized credal ordering envelopes `impreciseRoseLower` / `impreciseRoseUpper`, polytope convex-hull optimality, Walley superadditivity/subadditivity on parallel games, exact 2-player spread `|Λ(G)|` (`fullPolytope_two_spread_eq_abs_commitmentPremium`), endogenous-timing collapse, and Causal-DAG linear extensions (`dagPolytope_tighten`, `dagPolytope_aut_symm`).
4. **Endogenous Timing Meta-Game for $n = 3$ & Ordered-Partition (Block) ROSE:**
   Define weak-order / ordered-partition ROSE and the $n = 3$ `timingMetaGame` (`commitEarly` vs. `wait` with tied blocks) to formally test whether uniform $S_3$ averaging fails reflective timing stability, and explore Block-Recursive ROSE (joint external extraction + recursive internal ROSE) against both the 3-player Bomb and the 4-outcome $\alpha$-core witness.
5. **Conditional-Threat Extended Toy Test (Diffractor's Q2):**
   Formalize the $G'_\varepsilon$ duality and test whether Pareto + Continuity + Maximin + Redundancy + PDAI are jointly consistent or inconsistent when Alice has conditional threats in an extended toy case.
6. **Threat Meta-Game & Ecology Fixed Point:**
   Formalize the 2-player threat-kit meta-game (choosing whether to add conditional threats before evaluating $V$), testing whether ROSE turns symmetric threat-building into a Prisoner's Dilemma and connecting to the broader ecology fixed-point question.
