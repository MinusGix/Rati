# What can several readers learn in common?

Two scientists watch different demonstrators. The rewards have the same sign. Their magnitudes may differ, each being either $1/2$ or $1$. Each scientist can only see their own demonstrator's actions.

* At every finite time every action history is possible in all eight worlds. **No nonconstant fact is certain.**
* With probes of strength $(n+1)^{-\alpha_i}$ at step $n$, $\alpha_i\ge 0$, each scientist eventually learns their own sign and magnitude if $\alpha_i\le 1/2$. If both exponents meet that condition, the **sign** is the most informative fact each can learn separately.
* If even one exponent exceeds $1/2$, every jointly learnable finite answer is constant. The other scientist might still learn both of their own bits.

This is [SharedSign](../RatiSLTExamples/SharedSign.lean). Learning means **vanishing worst-case probability of error**, with a decoder chosen for each reader and horizon. It gives no stopping rule that declares certainty. See [when a decision can be made irrevocable](LEARNING_STOPPING.md).

When each state may admit **several** acceptable answers, pairs no longer suffice. A [three-state example](CONDENSATION_RECORDS.md) has no nonconstant learnable fact, yet a reader can reliably exclude one state and settle permanently on the exclusion.

## One graph in three settings

Let $\Theta$ be the finite set of candidate worlds. Give each selected reader $i$ an observation. Join $x,y$ if **any** selected reader has the indicated difficulty. Take connected components, allowing the reader to change at each step.

| Setting | When does reader $i$ give a link? | What does the component describe? |
|---|---|---|
| Deterministic report $o_i$ | $o_i(x)=o_i(y)$ | The most informative fact each reader can recover. |
| Random observation $K_i$ | The two conditional laws have overlapping supports. | The most informative fact each reader can recover without error. |
| Sequence $K_{i,n}$ | Total variation between the two laws fails to tend to one. | The most informative fact each reader can learn with error tending to zero. |

A fact here is a function of the world. Saying that a fact factors through a component means it has the same answer throughout that component. In each row this is necessary and sufficient. The outputs may have different finite alphabets for different readers and horizons. No independence between readers is required. The result concerns what each can do **separately**. Pooling observations or allowing a conversation changes the problem.

The original [common part](../Rati/Condensation/CommonPart.lean) handles deterministic views. [CommonOverlap](../Rati/Condensation/CommonOverlap.lean) constructs the second row with the **same** component names for deterministic reports. [LearnablePart](../Rati/Condensation/LearnablePart.lean) combines the graph with the [finite-state label theorem](../Rati/Learning/LabelRecovery.lean) for the last row. This row does not require accumulating evidence.

## Why a positive cutoff matters

The overlap between two finite laws is
$$
d_i(x,y)=1-\operatorname{TV}(K_i(x),K_i(y))=
\sum_z \min\{K_i(z\mid x),K_i(z\mid y)\}.
$$
Keep links with $d_i(x,y)>t$ and let $C_t$ be the component map. For any $t\ge0$,

* Every question each reader can answer with worst-case error at most $t/2$ factors through $C_t$. On differently labelled states the sum of the two error probabilities is at least the overlap. This works with randomized decoders.
* Each reader can answer **any** question factoring through $C_t$ with error at most $(|\Theta|-1)t$. Choose a most likely world and give its answer. Under the true world $x$, selecting a particular wrong answer via $y$ costs at most $d_i(x,y)$. Sum over competitors. The sharper sum over differently labelled worlds is often much smaller.

At $t=0$ the two bounds coincide. At positive $t$ these are sufficient and necessary bounds at different tolerances. They leave room between them.

Suppose every later observation can simulate every earlier one for that reader. The pairwise overlaps can only decrease. For a finite set of readers and worlds, [`stabilizes`](../Rati/Condensation/LearnablePart.lean) gives
$$
\exists t_0>0\ \forall t\in(0,t_0)\ \exists N(t)\ \forall n\ge N(t),
\qquad C_{n,t}=C_{\rm learnable}.
$$
Indeed, there are finitely many limiting overlaps. A sufficiently small positive cutoff lies below every positive one. Every overlap tending to zero eventually falls below that cutoff. For action histories, setting $t=0$ first always yields the constant partition. There is no general finite horizon in this theorem at which one knows all links have settled.

## Does the common fact capture all the evidence?

For accumulating experiments, it does for reader $i$ **exactly when** all worlds in each component give identical laws for that reader at every horizon. If a distinction was ever observable, one can reproduce that earlier observation from all later ones. Losing the distinction therefore leaves a fixed obstacle to simulation back from the fact. When each reader has a deterministic limit experiment $o_i$, [`of_limits`](../Rati/Condensation/LearnablePart.lean) gives the ordinary common part of those reports.

For the [action streams](../RatiSLTExamples/SharedLabels.lean), a reader links two worlds when their infinite stream laws are **not mutually singular**. The [single-reader theory](SLT_INFORMATION.md) tests singularity using cumulative Hellinger distance. In the example above, the left reader eventually knows $(s,a)$ and the right reader $(s,b)$. The path
$$
(s,a,b)\longleftrightarrow(s,a,b')\longleftrightarrow(s,a',b')
$$
can change both magnitudes. It cannot change the sign. Recovering the sign leaves each scientist's private magnitude out of reach of someone who sees only the common bit.

The distinction also arises in [noisy parity](CONDENSATION_SYNTHESIS.md). A finite family can lack a nonconstant exact common answer and still have highly useful forecasts. The graph classifies deterministic answers. To compare arbitrary records, including noisy evidence that never becomes certain, use [decision values and simulation](LEARNING_DECISION_TESTS.md).
