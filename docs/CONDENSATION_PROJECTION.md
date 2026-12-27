# What does it cost to reveal a hidden feature?

Give two readers any finite reports. Add an independent fair coin to the world, leaving both reports unchanged. A third reader wants to see that coin at a randomly chosen position. How much extra must the public record cost?

At worst-row simulation tolerance $a\ge 0$, the answer in nats per position is exactly
$$
\log 2-h\big(\min\{a,1/2\}\big),
\qquad h(q)=-q\log q-(1-q)\log(1-q).
$$
At zero error the coin costs one bit. At $a=1/2$ it costs nothing. In between, flipping it with probability $a$ works. No asymmetric rule or use of the other coordinates makes the limiting price lower. [`hidden_coin`](../Rati/Condensation/HiddenUniform.lean) gives the formula, instantiated in [`CondensationExamples.Words`](../examples/Condensation.lean).

A private mask and a hidden coordinate play different roles. When adding a private mask, one reader sees and must recover it, while the public target still concerns the old state. [Independent masks leave the limiting region unchanged](CONDENSATION_GENERAL.md#a-whole-region-including-its-boundary). In this example neither reader sees the coin and the public target asks specifically about it.

## The chain rule

Write $\mathcal P_Z(K,a)$ for the least [limiting price](CONDENSATION_GENERAL.md#the-test-uses-just-one-draw) at tolerance $a$ for a finite channel $K$ from state $Z$ to label $T$. Write $\mathcal P_Z(K)$ when $a=0$. Merge any states you like, provided both reports remain functions of the merged state $R=r(Z)$. Average the rows within each group using the original conditional law,
$$
\bar K_s=\sum_{z:r(z)=s}\Pr[Z=z\mid R=s] K_z .
$$

[`projection_cost` and `projection_balance`](../Rati/Condensation/ChannelProjection.lean) give two forms of the answer.
$$
\boxed{\mathcal P_Z(K)=\mathcal P_R(\bar K)+I(Z;T\mid R)}
$$
$$
\mathcal P_Z(K)-I(Z;T)=\mathcal P_R(\bar K)-I(R;T).
$$

In particular, take $R=(X,Y)$, the pair of reports. The entire optimization can be done on their joint support. Anything the label reveals beyond those reports is charged at exactly one nat per nat. The information term uses [the same mutual information as Rati's learning library](../Rati/Condensation/ObservationInformation.lean).

The charge [has the following formula and bound](../Rati/Condensation/ProjectionInformation.lean), including when channel entries vanish.
$$
I(Z;T\mid R)=\mathbb E_z D(K_z\Vert\bar K_{r(z)})
\ \ge\ 2\mathbb E_z\operatorname{TV}(K_z,\bar K_{r(z)})^2 .
$$
It vanishes exactly when all rows in each group agree. Consequently a target is attainable at the unrestricted price exactly when its rows are constant within groups **and** its averaged channel is attainable at that price on the smaller source.

## Why there is equality

We may assume the forecast $Q$ determines $T$ by including the randomness of the readout. Changing the state from $Z$ to $R$ preserves the reports and their conditional entropies given $Q$. [The price of this particular forecast](../Rati/Condensation/SourceProjection.lean) splits as
$$
P_Z(Q)=P_R(Q)+I(Z;T\mid R)+I(Z;Q\mid R,T).
$$

The first term must at least pay for $\bar K$. To attain equality, take an optimal forecast on the smaller source. Draw the desired label from $K_z$, then [replay the forecast](../Rati/Condensation/Replay.lean) from its conditional distribution given $(r(z),T)$. This keeps the coarse joint law exactly and eliminates the last charge.

This proof also describes **all** optimal forecasts that determine the label. Their coarse versions must be optimal, and knowing $Z$ in addition to $(R,T)$ leaves the conditional distribution of $Q$ unchanged. [`projection_loss` and `projection_tight`](../Rati/Condensation/ExactProjection.lean) bound the last charge by the entire price gap even before taking equality.

With an allowed tolerance, choose the nearby channel first. [`projection_tolerance`](../Rati/Condensation/ChannelProjection.lean) proves that the following minimum is attained, where $T_L$ is drawn from $L$.
$$
\mathcal P_Z(K,a)
=\min_{L:\ \max_z\operatorname{TV}(K_z,L_z)\le a}
\left(\mathcal P_R(\bar L)+I(Z;T_L\mid R)\right).
$$

## A hidden alphabet

Take $Z=(R,U)$ with $U$ independent of $R$ and law $\rho$. Both reports use only $R$. For a target $G$ depending only on $U$, [`hidden_tolerance`](../Rati/Condensation/HiddenState.lean) reduces the price to
$$
\text{unrestricted price on }R
+\min_{L:\ \max_u\operatorname{TV}(G_u,L_u)\le a} I_\rho(U;T_L).
$$
For the lower bound, consider any proposed channel on $(R,U)$ and fix one value of $R$. Its rows still meet the tolerance, so it pays at least the displayed minimum in conditional information on that slice. Averaging gives the same lower bound. Using a single optimal rule on $U$ everywhere attains it.

Suppose $U$ is uniform on $d\ge2$ symbols. Request a channel that copies $U$ with probability $1-p$ and otherwise picks uniformly among the other $d-1$ symbols. Set
$$
q=\max\{p-a,\min\{p+a,1-1/d\}\}.
$$
The extra price is
$$
\log d-h(q)-q\log(d-1).
$$
In words, move the error probability as close to chance as the tolerance permits. This works even for a target with error above chance. It also covers exact copying by setting $p=0$.

[`Qary.least_information`](../Rati/Learning/QaryFano.lean) uses Fano's inequality on the probability that the output itself differs from the symbol. Total variation limits the change in this probability to $a$. The [symmetric channel](../Rati/Learning/QaryChannel.lean) with error $q$ attains the bound. [`hidden_symmetric` and `hidden_uniform`](../Rati/Condensation/HiddenUniform.lean) turn this learning result into an exact condensation price.

The tolerance is for one position. For the channel attaining the minimum, [one message implements that channel exactly on all small tuples](CONDENSATION_GENERAL.md), with a vanishing allowance in price. These are entropy guarantees and allow finite randomized encoders.
