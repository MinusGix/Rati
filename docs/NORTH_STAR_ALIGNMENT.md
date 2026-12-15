# Supporting better decisions under uncertain preferences

The research goal is to help someone make a decision they would endorse while limiting the harm of a mistaken model. Three different standards matter here. Average regret can be small even when one plausible person loses. A policy that protects every plausible person can leave everyone exactly where they started. A cap on how often we select a bad action says little about how often we select a good one.

[The index](IRRATIONALITY_MASTER_INDEX.md) maps the Lean modules. [Soft edges](SOFT_EDGES_HIERARCHY_AND_BARGAINING.md) deals with the related problem of small residual objectives.

## 1. What evidence can establish

We model a reward hypothesis $\theta$ and a planner or bias hypothesis $\psi$ separately. Different pairs can give the same observation law. [ActiveProbing.lean](../Rati/Learning/ActiveProbing.lean) shows how to add the expected information gain from a second, adaptive probe and gives a finite example where adaptation helps. The gain is measured in information units. Its decision value depends on the available actions and who acts on the reply.

[Information.lean](../Rati/Learning/Information.lean) requires `ModelCovers` to form finite expected log loss and expected posterior KL. Whenever the true joint gives $(\theta,y)$ positive probability, the assumed channel must give $y$ positive probability at that $\theta$. Merely predicting every possible observation somewhere is insufficient. The reversed Boolean model predicts both outputs but fails this test. The regret and posterior TV APIs use the same joint coverage guard. Marginal coverage alone could suffice to define those two quantities. `disjoint_observations_not_covered` rules out silently dropping all observations. With joint coverage,

$$
\mathbb E[-\log \widehat P(\theta\mid Y)]
= H(\Theta\mid Y) + \mathbb E_Y D_{\rm KL}(P(\cdot\mid Y)\Vert\widehat P(\cdot\mid Y)).
$$

For a correctly specified mixture, the average log loss is at most prior entropy. For a fixed true component with positive prior weight $\nu(\psi^*)$, excess log loss over the oracle is at most $\log(1/\nu(\psi^*))$. A wrong learner can do worse than ignoring the data. [NonRealizable.lean](../Rati/Learning/NonRealizable.lean) allows comparison to a supported, covering component with an additional channel KL penalty. The IID upper bound can grow with sample count. This does not imply that actual loss diverges.

## 2. What the decision bound measures

Fix a state, true posterior $p$, proxy posterior $q$, their optimal policies $\pi_p,\pi_q$, and any deployed policy $\pi$. Write $V_p$ for posterior-averaged policy value. [ClosedLoop.lean](../Rati/Irrationality/ClosedLoop.lean) proves the following identity in `bayesRegret_four_term_eq`.

$$
\begin{aligned}
V_p(\pi_p)-V_p(\pi)
={}&[V_p(\pi_p)-V_q(\pi_p)]\\
 &+[V_q(\pi_p)-V_q(\pi_q)]\\
 &+[V_q(\pi_q)-V_q(\pi)]\\
 &+[V_q(\pi)-V_p(\pi)].
\end{aligned}
$$

The second term is nonpositive by proxy optimality. The third is proxy regret, which can include the cost of mild optimization. The two evaluation gaps can have either sign. This is a telescoping identity. It does not identify separate causal contributions from confounding, estimation and optimization.

With bounded rewards, the regret of deploying $\pi_q$ is at most $4R_{\max}\operatorname{TV}(p,q)/(1-\gamma)$. For the supported true component above, `bma_iid_closedLoopRegret_le` gives the expected regret bound

$$
\frac{4R_{\max}}{1-\gamma}\sqrt{\frac{\log(1/\nu(\psi^*))}{2}}.
$$

This bound is uniform in observation horizon. It need never approach zero. A separate result for common transitions and discount and reward error at most $\epsilon$ bounds true regret by proxy regret plus $2\epsilon/(1-\gamma)$. The shaping and scaling variant compares against an appropriately transformed reward.

## 3. Who is protected?

[SafeDampening.lean](../Rati/Irrationality/SafeDampening.lean) defines `SafelyImproves` relative to a baseline $b_0$ and plausible reward set $C$ by

$$
\forall\theta\in C,\ \forall s,\quad V_\theta^\pi(s)\ge V_\theta^{b_0}(s).
$$

The baseline passes. `StrictlySafelyImproves` additionally requires a strict gain for some plausible reward and state. The guarantee only protects the true reward if it remains in $C$.

* **Support can be uninformative.** If one supported planner assigns positive likelihood to every observation under every reward, `consistentTheta_of_full_support` leaves the entire reward prior support intact. A rare finite history can change posterior weights without ruling anything out. A confidence-set substitute would need a coverage guarantee and a failure budget.
* **Belief correction assumes optimal response.** `belief_correction_safely_improves` compares planning under false transitions with optimizing the same reward under true transitions. [Advice to a present-biased recipient](SOFT_EDGES_HIERARCHY_AND_BARGAINING.md) can hurt even with zero posterior distortion.
* **Opt-in needs an outside option.** `optIn_commitment_safely_improves` assumes a sophisticated quasi-hyperbolic agent, common discount, an unchanged status quo including continuation value, and no immediate reward advantage for opting in. Under those assumptions exponential welfare weakly improves, strictly if the agent strictly prefers opting in.

## 4. Does search amplify what we want?

For base law $b$ and any scoring rule, [BestOfN.lean](../Rati/Irrationality/BestOfN.lean) bounds the selected mass of every event $E$ by $Nb(E)$ and KL to the base by $\log N$. In Lean the input `n` means $N=n+1$ draws. [QuantilizerBounds.lean](../Rati/Irrationality/QuantilizerBounds.lean) gives the corresponding caps $b(E)/q$ and $\log(1/q)$. These bounds can be loose. A rare event can still become more likely.

For a good set $G$ **strictly ranked above its complement**, Best-of-$N$ selects it with probability $1-(1-b(G))^N$, and a quantilizer selects it surely if $q\le b(G)$. For a proxy that strictly separates some other set $T$, `bestOfNDist_goodSet_lower_bound` gives

$$
P(\text{selected}\in G)\ge 1-(1-b(T))^N-Nb(T\setminus G).
$$

Each false positive in the proxy's top region can cost more as search grows. With two equiprobable options and four draws, reversing the ranking drops success from $15/16$ to $1/16$. The half-quantilizer then succeeds with probability zero (`reversed_score_harms_selection`). All the caps still hold. The separate selection-bias result `maximizer_selection_bias_nonneg` allows equality.

The [bootstrap calculation](FRONTIERS_OF_ALIGNMENT_STRUCTURE.md) asks whether an integer sample budget satisfies a reliability target and a bad-event cap alongside a separate oversight condition. Its two example masses are stipulated inputs. No empirical comparison of training methods follows.

### Can a policy implement the selected law?

`exists_arPolicy2_realizing` realizes every two-step joint action law on a **single state** by sampling the second action conditionally on the first. A particular Boolean $q=3/4$ target defeats even time-dependent Markov policies in that environment.

A target on whole trajectories can also reweight events outside the policy's control. In `trajQuantilize_changes_initial_law` the initial Boolean state is uniform and there is only one action. The half-quantilizer puts mass one on the preferred state while every one-step policy leaves its probability at $1/2$. History cannot repair that discrepancy. A general construction would need compatibility with the initial and environmental transition laws.

## 5. Open experiments

1. Compare fast choices, reflective answers and observed consequences across contexts. Measure whether a second answer carries independent evidence and whether decisions improve under the recipient's response rule.
2. Estimate both good-set mass and proxy false-positive mass before increasing search. Track bad-event mass separately when changing the base. Check whether distillation preserves trajectory-level caps.
3. Couple the selection rule and the oversight game so that the chosen action changes available oversight and future payoffs. Test whether the [offer correction rule](SOFT_EDGES_HIERARCHY_AND_BARGAINING.md) survives delayed, strategically biased feedback.

These are proposals for evaluating language-model assistants. The results above concern specified finite models.
