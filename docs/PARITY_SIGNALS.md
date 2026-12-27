# What can replace a private mask?

Two people send separate messages about fair bits that disagree with probability $0<p<1/2$. Each person can also use a private random variable, or **mask**. Suppose Alice can replace her die with a weighted coin. Will this still work if the noise changes? If the two people have very different budgets? If someone who sees only the messages wants to make a decision?

For this [separate message model](PARITY_PARALLEL.md#what-each-sender-knows), the answer depends on which **event probabilities** the coin can realize. A uniform six-sided die can replace a fair coin or a uniform three-sided die, at every noise. A uniform seven-sided die cannot do either across all noises. For a different example, eight weighted outcomes can replace a uniform 255-sided die in both directions. The same replacement works for every noise and every decision about the two bits.

The key fact is that **silence, zero and one suffice** for each local message. Three labels can also be necessary. At $p=1/4$, give each person a coin with a rare face of probability $1/64$. An optimum sends the bit on that face and stays silent otherwise. Even one binary sender forces a strictly worse price.

## The order on masks

Write $E(\mu)=\{\mu(A):A\subseteq U\}$ for the event probabilities of a finite law on $U$. Let $h$ be binary entropy in nats and let
$$
s_p(q)=\tfrac12\big[h((1-p)q)+h(pq)\big].
$$
This is the price of marking one value of the bit on a mask event of probability $q$. Sending a whole bit costs $h(p)$.

Let $(\sigma,\tau)$ replace $(\mu,\nu)$ when **every** affordable triple of upper bounds on the two singleton excesses and the joint excess is still affordable. A different code may witness each triple. This is [`Reproduces`](../Rati/Condensation/ParityParallelSpectrum.lean), written with the original laws first.

* **At a given noise**, require $q\in E(\sigma)$ for every $q\in E(\mu)$ with $s_p(q)<h(p)$, and the corresponding condition from $\nu$ to $\tau$. [This test is necessary and sufficient](../Rati/Condensation/ParityParallelVisible.lean). Equality of the two prices is harmless since sending the bit is then affordable.
* **At every noise**, require $E(\mu)\subseteq E(\sigma)$ and $E(\nu)\subseteq E(\tau)$. It suffices to test all budgets [at $p=1/4$ alone](../Rati/Condensation/ParityParallelReproduce.lean). At this noise every mark up to size $1/2$ costs less than a bit. Complements supply the rest.
* **On grids**, replacing denominators $(d,e)$ by $(k,l)$ at all noises amounts to $d\mid k$ and $e\mid l$. At one noise each divisibility test is waived if the smallest positive mark on the original grid costs at least $h(p)$. See [`grid_order`](../Rati/Condensation/ParityParallelDivisibility.lean).

For necessity, ask for the exact costs of a single mark while the other sender is silent. The [equality case for fixed laws](../Rati/Condensation/ParityParallelLaws.lean) forces an event of just that probability at the relevant end. For sufficiency use the three-label reduction below.

## When does a difference become visible?

If either inclusion fails, take the **least** event probability missing on its own side, say $a$. There are finitely many and taking complements gives $0<a\le 1/2$. Solve
$$
s_u(a)=h(u),\qquad 0<u<1/2.
$$
There is [one solution](../Rati/Condensation/ParityParallelExposure.lean), increasing strictly in $a$. Replacement works [exactly for $p\le u$](../Rati/Condensation/ParityParallelMissing.lean). This includes the endpoint. For example, a coin with bias $1/6$ can match the smallest positive event of a uniform six-sided die. The least probability it misses is $1/3$.

Which single noise levels could stand in for $1/4$? Take $a=1/2$ in the equation and call the solution $u_{\rm last}$. Lean [bounds it and proves the sharp test](../Rati/Condensation/ParityParallelUniversal.lean)
$$
0.198560673145404992 < u_{\rm last} < 0.198560673145404995 .
$$
Testing every budget at $p$ settles all comparisons at all noises **iff $p>u_{\rm last}$**. The counterexample below and at the endpoint uses a fair coin on each side versus no randomness.

This distinguishes two objectives. Fair coins never lower the minimum of the **largest** excess for separate senders. Above $u_{\rm last}$ they **do** enlarge the set of feasible budget triples. One sender can afford a useful half mark while the other has to stay silent. The [interval for beating the unmasked minimum](PARITY_PARALLEL.md#holding-the-laws-fixed) answers a different question.

## Four probabilities suffice

With bit zero, announce zero on a mask event of mass $q$. With bit one, announce one on an event of mass $r$. Otherwise stay silent. The two events may overlap since the bit selects which test runs. In a reduced message
$$
q,r\in E(\mu),\qquad q+r\le 1.
$$
Use $s,t$ and $\nu$ at the other end. Write $\phi(x)=-x\log x$ with $\phi(0)=0$ and set
$$
\begin{aligned}
f_p(a,b)&=\tfrac12\big[\phi((1-p)a+pb)+\phi(pa+(1-p)b)\big],\\
A_p(q,r)&=f_p(1-q,1-r)+f_p(q,0)+f_p(0,r).
\end{aligned}
$$
Let $D$ be the event of double silence. For the two bits $B,C$ the three costs are
$$
\left(A_p(s,t),\quad A_p(q,r),\quad
  \Pr(D)\,I(B;C\mid D)\right)
$$
where a null event contributes zero. In the last entry weight the bit table by the row factors $(1-q,1-r)$ and the column factors $(1-s,1-t)$ before normalizing. Every other cell determines at least one bit and contributes zero. The [cost calculation](../Rati/Condensation/ParityParallelRealize.lean) and [converse](../Rati/Condensation/ParityParallelSpectrum.lean) make enumeration of these four probabilities exact for **all** budgets. The converse includes arbitrary finite extensions and decodable private records. It assumes neither small label sets nor a bound on the number of mask atoms.

### Why the reduction works

For a local message, list each label by its masses conditional on bits zero and one.

1. If the message always costs at least a bit, send the bit. Otherwise there is a [default label](../Rati/Condensation/ParityParallelMessage.lean) of unconditional probability at least $1/2$. Its two entries $(x,y)$ therefore satisfy $x+y\ge1$.
2. Consider another label with entries $(a,b)$. If $ay\le bx$, move the zero part into the default and keep the one part as a pure announcement. Otherwise do the reverse. This [choice](../Rati/Condensation/ParityParallelSlice.lean) lowers or preserves the conditional price at **every** noise. The entropy inequality uses $x\ge b$ and $y\ge a$.
3. The same move works for any coordinatewise increasing, degree-one homogeneous function $F$ on nonnegative pairs. In the first case split $(x+a,y)$ in the proportions $x:a$. The pieces are bounded by $(x,y)$ and $(a,b)$ respectively, so $F(x+a,y)\le F(x,y)+F(a,b)$. The zero-total case is included. In particular the [weighted conditional information](../Rati/Condensation/ParityParallelRevealCosts.lean) from any opposite label obeys this inequality.
4. Merge all announcements of the same bit. The [selection proof](../Rati/Condensation/ParityParallelSelect.lean) only takes unions of original label events within each bit. No atom has to be split.

## Why later decisions are preserved

For each state $i$, consider a channel that stays silent with probability $z_i$ and otherwise reveals $i$. A [general result about finite channels](../Rati/Learning/Disclosure.lean) characterizes when this can simulate a channel $K$ by random processing of its output. There must be a single probability vector $m$ with $z_i m(y)\le K_i(y)$ for all states and labels. Use $m$ after silence and the remaining mass after disclosure. For binary states the condition reduces to one inequality
$$
z_0 z_1\le \sum_y \min\{z_1 K_0(y),z_0 K_1(y)\}.
$$
The right side is a weighted classification risk. The minimum inside the sum is another increasing homogeneous function. Step 3 therefore gives exactly the [Blackwell comparison](../Rati/Condensation/ParityParallelBlackwell.lean) needed for the two messages. Independent simulations combine by taking their product.

There is a stronger quantifier here. Pick **any set of noises**. Suppose the proposed laws can match each budget at each noise in that set. For each pair of original messages there is then [one pair of three-label replacements](../Rati/Condensation/ParityParallelSimulate.lean) that meets the costs simultaneously over the entire set. For each sender, if its reduced price ever falls below the bit price, both events can be transferred using that noise. Otherwise send the bit throughout.

The simulation concerns decisions about the **bits**. It works for every prior and can use randomized postprocessing. The cost guarantees are for the specified noisy-parity sources, with the local private reports reconstructed under their own laws. There is no assertion that the new messages recover the old private random variables. A [different Blackwell comparison](../Rati/Condensation/ParityVary.lean) treats the noise itself as the unknown state.

If exact simulation fails, [the decision loss](LEARNING_COMPARISON.md#one-binary-question) has a closed form for the same three-label source and any finite target. A single prior makes the bit fair on silence and attains the worst loss against every target. The [public reply problem](PARITY_REPLIES.md) applies this formula to one branch of a conversation.

## A sharp three-label example

Choose one atom of mass $a$ on the left and one of mass $b$ on the right. Put
$$
L_p(a)=h(a)+(1-a)h(p),\qquad T=ab\,[\log 2-h(p)].
$$
Suppose
$$
\max\{L_p(a),L_p(b)\}\le T < \min\{h(p),s_p(a),s_p(b)\}.
$$
The [minimum is $T$](../Rati/Condensation/ParityParallelErasure.lean). Stay silent on the chosen atom and reveal the bit elsewhere. Each singleton is affordable and the two silences leave exactly the original dependence on mass $ab$. Conversely, a message cheap enough to meet these budgets [has to hide the bit on that atom](../Rati/Condensation/ParityParallelHeavyLabel.lean). Double silence alone forces $T$.

[Equality](../Rati/Condensation/ParityParallelErasureRecords.lean) requires the two silent labels to occur exactly on the designated atoms. Away from them, each label determines its bit. Further refinement is allowed within the singleton budgets. The private records must be functions of the shared record and the respective local report. With nontrivial masks this takes at least three labels **on each side**.

For $p=1/4$ and $a=b=63/64$ the [Lean example](../Rati/Condensation/ParityParallelErasureExample.lean) verifies the hypotheses and proves strict loss from imposing a binary alphabet at either end. The [independent enumeration](../examples/parity_erasure.py) checks all $15^2$ pairs of local partitions, including the cost and simulation inequalities of the reduction. Its rounded minima in nats are

| Allowed messages | Minimum |
| --- | ---: |
| Both binary | 0.128759443543 |
| One binary, one unrestricted | 0.127754527775 |
| Both unrestricted | 0.126756096350 |

The exact unrestricted value is $(63/64)^2(\log 2-h(1/4))$. The two restricted numerical minima are computations. The strict separations from the unrestricted value are theorems.

```sh
lake build examples.CondensationAudit
python3 -B examples/parity_erasure.py
```
